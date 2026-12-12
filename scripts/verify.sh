#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

run_rust=0
run_aeneas=0
run_ct=0
run_ctgrind=0
skip_ctgrind=0
require_extraction=0
explicit_stage=0

usage() {
    cat <<EOF
Usage: $0 [--rust] [--aeneas] [--ct] [--ctgrind] [--skip-ctgrind] [--require-extraction]

With no stage flags, runs all four verification gates (Rust/math, Aeneas proofs,
x86-64 constant-time disassembly, and Valgrind Memcheck taint analysis).

Options:
  --rust                Run rustdoc, Clippy, standalone Solidus416Math Lean 4 proofs, and Rust tests.
  --aeneas              Verify Rust MIR extraction, Aeneas Lean 4 proofs, and SoundnessContracts.
  --ct                  Run x86-64 release disassembly and AVX-512 IFMA opcode audits.
  --ctgrind             Run Valgrind Memcheck constant-time taint audit.
  --skip-ctgrind        Omit the Valgrind Memcheck gate when running the default full suite.
  --require-extraction  Fail if charon/aeneas are unavailable to re-extract Rust MIR.
EOF
}

for arg in "$@"; do
    case "$arg" in
        --rust) run_rust=1; explicit_stage=1 ;;
        --aeneas) run_aeneas=1; explicit_stage=1 ;;
        --ct) run_ct=1; explicit_stage=1 ;;
        --ctgrind) run_ctgrind=1; explicit_stage=1 ;;
        --skip-ctgrind) skip_ctgrind=1 ;;
        --require-extraction) require_extraction=1 ;;
        -h|--help) usage; exit 0 ;;
        *)
            echo "Unknown option: $arg" >&2
            usage >&2
            exit 2
            ;;
    esac
done

if [[ "$explicit_stage" -eq 0 ]]; then
    run_rust=1
    run_aeneas=1
    run_ct=1
    if [[ "$skip_ctgrind" -eq 0 ]]; then
        run_ctgrind=1
    fi
fi

if [[ -d "$HOME/.elan/bin" ]]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi
if [[ -n "${AENEAS_BIN:-}" ]]; then
    export PATH="$AENEAS_BIN:$PATH"
fi

check_lean_shortcuts() {
    if grep -rnE '\b(sorry|admit|native_decide|run_cmd|mkPrivateNameCore)\b' "$@"; then
        echo "ERROR: found forbidden proof shortcut in Lean proofs" >&2
        exit 1
    fi
}

run_rust_and_math() {
    echo "==> Checking rustdoc (warnings as errors)"
    RUSTDOCFLAGS="-D warnings" cargo doc --workspace --locked --no-deps

    echo "==> Running clippy (warnings as errors)"
    cargo clippy --workspace --locked --all-targets -- -D warnings
    cargo clippy --workspace --locked --all-targets --all-features -- -D warnings

    echo "==> Building standalone Lean 4 mathematical proofs"
    (cd verification/math && lake --wfail build)

    echo "==> Checking standalone Lean 4 proofs for forbidden shortcuts"
    check_lean_shortcuts verification/math/Solidus416Math/ verification/math/Solidus416Math.lean

    (cd verification/math && lake env lean --stdin <<'LEAN'
import Lean
import Solidus416Math
import Solidus416Math.PrimeP
import Solidus416Math.PrimeN
import Solidus416Math.Edwards
import Solidus416Math.Montgomery
import Solidus416Math.Decaf
import Solidus416Math.Liquidus416
import Solidus416Math.Shake256

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot == `Solidus416Math then
      let modData := env.header.moduleData[i]!
      for c in modData.constNames do
        if let some (.axiomInfo _) := env.find? c then
          throwError "unexpected axiom declaration {c}"
        if !Lean.isPrivateName c then
          if let some (.thmInfo _) := env.find? c then
            let axioms ← Lean.collectAxioms c
            for ax in axioms do
              if !allowed.contains ax then
                throwError "non-standard axiom {ax} in {c}"
            checked := checked + 1
  if checked < 500 then
    throwError "unexpectedly low public theorem count: {checked}"
  Lean.logInfo m!"Verified all {checked} public theorems in Solidus416Math use only standard Lean axioms."
LEAN
    )

    echo "==> Running Rust workspace tests and specification vectors"
    cargo test --workspace --locked
    cargo test --workspace --locked --all-features
}

audit_contract() {
    local root_name="$1"
    local min_theorems="$2"
    echo "==> Auditing axiom declarations and public theorem dependencies in Solidus416Math and ${root_name}"
    (cd verification/proofs && lake env lean --stdin <<LEAN
import Lean
import ${root_name}.SoundnessContract

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let allowed : List Lean.Name := [\`propext, \`Classical.choice, \`Quot.sound]
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut checkedInRoot : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let root := m.getRoot
    if root == \`Solidus416Math || root == \`${root_name} then
      let modData := env.header.moduleData[i]!
      for c in modData.constNames do
        if let some (.axiomInfo _) := env.find? c then
          throwError "unexpected axiom declaration {c}"
        if !Lean.isPrivateName c then
          if let some (.thmInfo _) := env.find? c then
            let axioms ← Lean.collectAxioms c
            for ax in axioms do
              if !allowed.contains ax then
                throwError "non-standard axiom {ax} in {c}"
            checked := checked + 1
            if root == \`${root_name} then
              checkedInRoot := checkedInRoot + 1
  if checked < ${min_theorems} then
    throwError "unexpectedly low public theorem count: {checked}"
  Lean.logInfo m!"Verified all {checked} public theorems across Solidus416Math and ${root_name} use only standard Lean axioms."
  Lean.logInfo m!"Public theorems in ${root_name}: {checkedInRoot}."
LEAN
    )
}

run_aeneas_proofs() {
    if [[ -n "${AENEAS_LEAN_DIR:-}" ]]; then
        if [[ ! -d "$AENEAS_LEAN_DIR" ]]; then
            echo "ERROR: AENEAS_LEAN_DIR not found: $AENEAS_LEAN_DIR" >&2
            exit 1
        fi
        export AENEAS_LEAN_DIR
    elif command -v aeneas >/dev/null 2>&1; then
        local aeneas_bin aeneas_dir
        aeneas_bin="$(command -v aeneas)"
        aeneas_dir="$(dirname -- "$(readlink -f "$aeneas_bin" 2>/dev/null || printf '%s' "$aeneas_bin")")"
        if [[ -f "$aeneas_dir/backends/lean/lakefile.lean" ]]; then
            export AENEAS_LEAN_DIR="$aeneas_dir/backends/lean"
        fi
    fi

    if [[ -n "${AENEAS_LEAN_DIR:-}" && ! -e verification/proofs/.lake/packages && -d "$AENEAS_LEAN_DIR/.lake/packages" ]]; then
        mkdir -p verification/proofs/.lake
        ln -s "$AENEAS_LEAN_DIR/.lake/packages" verification/proofs/.lake/packages
    fi

    if command -v charon >/dev/null 2>&1 && command -v aeneas >/dev/null 2>&1; then
        echo "==> Verifying committed Lean MIR matches fresh Rust extraction"
        ./scripts/extract-aeneas.sh --check
    elif [[ "$require_extraction" -eq 1 ]]; then
        echo "ERROR: --require-extraction set, but charon/aeneas were not found on PATH (or AENEAS_BIN)" >&2
        exit 1
    else
        echo "==> WARNING: charon/aeneas not installed; skipping fresh Rust-to-Lean MIR drift check (committed Types.lean and Funs.lean were NOT re-extracted)"
    fi

    echo "==> Checking Aeneas Lean proofs for forbidden shortcuts"
    check_lean_shortcuts \
        verification/proofs/Solidus416Core/ \
        verification/proofs/Liquidus416Core/ \
        verification/proofs/Solidus416IfmaCore/ \
        verification/math/Solidus416Math/ \
        verification/math/Solidus416Math.lean

    echo "==> Building all Aeneas Rust MIR refinement proofs and SoundnessContracts"
    (
        cd verification/proofs
        if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
            lake exe cache get
        fi
        lake --wfail build Solidus416Core.SoundnessContract Liquidus416Core.SoundnessContract \
            Solidus416IfmaCore.SoundnessContract
    )

    audit_contract Solidus416Core 1500
    audit_contract Liquidus416Core 1500
    audit_contract Solidus416IfmaCore 1500
}

if [[ "$run_rust" -eq 1 ]]; then
    run_rust_and_math
fi
if [[ "$run_aeneas" -eq 1 ]]; then
    run_aeneas_proofs
fi
if [[ "$run_ct" -eq 1 ]]; then
    ./scripts/audit-ct.sh
fi
if [[ "$run_ctgrind" -eq 1 ]]; then
    ./scripts/audit-ctgrind.sh
fi

echo "==> All selected verification checks passed."
