#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
audit_dir=$(mktemp -d)
trap 'rm -rf -- "$audit_dir"' EXIT

for crate in solidus416 liquidus416 solidus416-ifma solidus416-asm; do
    codegen=()
    if [[ "$crate" == solidus416-ifma || "$crate" == solidus416-asm ]]; then
        # Keep standalone copies of public inline methods for complete coverage.
        codegen=(-C link-dead-code)
    fi
    cargo rustc --quiet --locked --release -p "$crate" --lib --target-dir "$audit_dir" -- \
        "${codegen[@]}" -C codegen-units=1 -C debuginfo=1 -C symbol-mangling-version=v0 \
        --emit=obj="$audit_dir/$crate.o"

    objdump -f "$audit_dir/$crate.o" > "$audit_dir/$crate.header"
    if ! awk '/^architecture: i386:x86-64,/ { found = 1 } END { exit !found }' "$audit_dir/$crate.header"; then
        echo "ERROR: the $crate release object must be x86-64" >&2
        exit 1
    fi

    objdump -d --demangle --reloc --no-show-raw-insn --wide --line-numbers --inlines \
        --disassemble-zeroes "$audit_dir/$crate.o" > "$audit_dir/$crate.disassembly"
done

python3 - "$audit_dir" <<'PY'
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys


IFMA_FIELD_FUNCTIONS = {
    f"avx512::field::{field}::{method}"
    for field in ("Fe4", "Fe8")
    for method in ("add", "sub", "mul", "square", "mul_small")
}
IFMA_EDWARDS_FUNCTIONS = {
    f"avx512::edwards::{point}::{method}"
    for point in ("EdwardsPoint", "EdwardsPoint8")
    for method in ("double", "add", "add_niels")
} | {"avx512::edwards::EdwardsPoint::add_affine_bytes"}
IFMA_SCALAR_MUL_FUNCTIONS = {
    "avx512::edwards::EdwardsPoint::mul_scalar_bytes",
    "avx512::edwards::EdwardsPoint::mul_with_odd",
    "avx512::edwards::EdwardsPoint::select_window",
    "avx512::edwards::EdwardsPoint::mul_base_bytes",
    "avx512::edwards::EdwardsPoint8::mul_scalar_batch8_bytes",
    "avx512::edwards::EdwardsPoint8::mul_base_batch8_bytes",
}
IFMA_PUBLIC_LOOP_FUNCTIONS = IFMA_SCALAR_MUL_FUNCTIONS | {
    "avx512::edwards::EdwardsPoint::odd_multiples::<16>",
    "avx512::edwards::AffineNiels8::select",
    "avx512::edwards::comb_multiple",
    "avx512::edwards::select_twisted::<32>",
    "avx512::field::Fe4::invert",
    "avx512::field::Fe8::invert",
    "avx512::field::Fe4::pow_p_minus_3_div_4",
    "avx512::field::Fe8::pow_p_minus_3_div_4",
    # Decoding compares all 52 bytes in each lane.
    "avx512::decaf::decompress",
    "avx512::decaf::decompress_batch8",
    # Both Elligator comparisons scan fixed-size canonical encodings.
    "avx512::elligator::decode",
    "avx512::elligator::encode_field",
    "avx512::montgomery::ladder",
    "avx512::montgomery::x416_batch8",
    "avx512::montgomery::x416_base_batch8",
    # 20 inversion rounds, each with 62 divsteps.
    "avx512::safegcd::invert_limbs_safegcd",
    "avx512::safegcd::divsteps_62",
}
IFMA_HELPER_FUNCTIONS = {
    "avx512::edwards::EdwardsPoint::select",
    "avx512::edwards::digit_mask",
    "avx512::edwards::div4_mod_n",
    "avx512::edwards::mul_base_batch8_bytes",
    "avx512::edwards::mul_scalar_batch8_bytes",
    "avx512::elligator::encode",
    "avx512::elligator::encode_stealth",
    "avx512::elligator::point_coordinates",
    "avx512::elligator::shift_coset",
    "avx512::field::Fe4::sqrt_ratio_m1",
    "avx512::field::Fe4::mul_last_lane",
    "avx512::field::Fe4::mul_small_lanes_add",
    "avx512::field::Fe8::mul_small_lanes_add",
    "avx512::field::invert_limbs",
    "avx512::montgomery::ladder_step",
}
IFMA_INSTRUCTIONS = {"vpmadd52luq", "vpmadd52huq"}

ASM_FUNCTIONS = {
    "field::mul_limbs_asm",
    "field::square_limbs_asm",
    "field::mul_small_limbs_asm",
    "field::invert_limbs_asm",
    "montgomery::ladder",
    "montgomery::x416",
    "montgomery::x416_base",
    "montgomery::ell2_decode_bytes",
    "montgomery::ell2_encode_bytes",
    "montgomery::ell2_encode_stealth_bytes",
    "edwards::mul_base_bytes",
    "edwards::mul_scalar_bytes",
    "edwards::solidus_mul_scalar_bytes",
    "decaf::compress",
    "decaf::decompress",
    "decaf::from_uniform",
    "AsmBackend::solidus_compress_bytes",
    "AsmBackend::solidus_decompress_bytes",
    "AsmBackend::solidus_from_uniform_bytes",
}
ASM_PUBLIC_LOOP_FUNCTIONS = {
    # Fixed inversion, exponentiation and ladder loops.
    "field::divsteps_62",
    "field::FeAsm::invert",
    "field::FeAsm::pow_p_minus_3_div_4",
    "field::FeAsm::square_n",
    "montgomery::ladder",
    "montgomery::ladder_bits::<0, 416>",
    "montgomery::ladder_bits::<2, 415>",
    "montgomery::x416",
    # Scalar multiplications scan public ranges and access scalars at public indices.
    "basepoint_table::TwistedAffineNiels::select",
    "edwards::Cached::select",
    "edwards::TwistedCached::select",
    "edwards::comb_digit",
    "edwards::comb_multiple",
    "edwards::signed_digit",
    "edwards::Projective::double_n_to_extended",
    "edwards::TwistedProjective::double_n_to_extended",
    "edwards::mul_base",
    "edwards::mul_base_bytes",
    "edwards::mul_base_twisted",
    "edwards::mul_scalar_bytes",
    "edwards::solidus_mul_scalar_bytes",
    "edwards::solidus_scalar_table",
    "edwards::solidus_mul_with_table",
    # Array construction checks the public index supplied to these closures.
    "decaf::decompress::{closure#0}",
    "decaf::map::{closure#0}",
}


def edwards_inline_helpers(crate, point):
    methods = {
        point: (
            "add_factors", "add_niels", "add_niels_factors", "add_to_projective",
            "add_niels_to_projective",
        ),
        "ProjectivePoint": (
            "double", "double_to_extended", "double_factors", "double_n_to_extended",
        ),
        "AffineNiels": ("select",),
    }
    return {
        f"edwards::{ty}::{method}": (
            f"<{crate}::edwards::{ty}>::{method}:",
            f"{len(ty)}{ty}{len(method)}{method})",
        )
        for ty, names in methods.items()
        for method in names
    } | {
        f"edwards::{point}::odd_multiples::<16>": (
            f"<{crate}::edwards::{point}>::odd_multiples::<16>:", None,
        ),
    }


CONFIGS = {
    "solidus416": {
        "required": {
            "field::FieldElement::add",
            "field::FieldElement::sub",
            "field::FieldElement::mul",
            "field::FieldElement::square",
            "field::FieldElement::mul_small",
            "field::FieldElement::invert",
            "field::FieldElement::batch_invert",
            "field::FieldElement::canonical",
            "field::FieldElement::sqrt_ratio_m1",
            "field::FieldElement::from_bytes_canonical",
            "field::FieldElement::to_bytes",
            "scalar::Scalar::add",
            "scalar::Scalar::sub",
            "scalar::Scalar::mul",
            "scalar::Scalar::invert",
            "scalar::Scalar::batch_invert",
            "scalar::Scalar::from_canonical_bytes",
            "scalar::Scalar::from_bytes_mod_order",
            "scalar::Scalar::from_bytes_mod_order_wide",
            "scalar::reduce_wide",
            "montgomery::x416",
            "montgomery::x416_base",
            "montgomery::diffie_hellman",
            "montgomery::ladder",
            "montgomery::ladder_step",
            "montgomery::ell2_decode",
            "montgomery::ell2_encode",
            "montgomery::ell2_encode_stealth",
            "edwards::EdwardsPoint::add",
            "edwards::EdwardsPoint::double",
            "edwards::EdwardsPoint::add_niels",
            "edwards::EdwardsPoint::mul_base",
            "edwards::EdwardsPoint::mul_scalar",
            "edwards::EdwardsPoint::is_torsion_free",
            "edwards::EdwardsPoint::odd_multiples::<8>",
            "edwards::EdwardsPoint::odd_multiples::<16>",
            "<solidus416::edwards::EdwardsPoint as subtle::ConstantTimeEq>::ct_eq",
            "<solidus416::edwards::EdwardsPoint as subtle::ConditionallySelectable>::conditional_select",
            "solidus::SolidusPoint::add",
            "solidus::SolidusPoint::double",
            "solidus::SolidusPoint::mul_base",
            "solidus::SolidusPoint::mul_scalar",
            "solidus::SolidusPoint::compress",
            "solidus::SolidusPoint::to_montgomery",
            "solidus::SolidusPoint::from_uniform_bytes",
            "solidus::SolidusPoint::hash_to_group",
            "solidus::SolidusPoint::map",
            "solidus::CompressedSolidus::decompress",
            "<solidus416::solidus::SolidusPoint as subtle::ConstantTimeEq>::ct_eq",
            "<solidus416::solidus::SolidusPoint as subtle::ConditionallySelectable>::conditional_select",
            "sig::SigningKey::from_bytes",
            "sig::SigningKey::sign",
            "sig::SigningKey::sign_with_context",
            "sig::SigningKey::sign_hedged",
            "sig::SigningKey::sign_hedged_with_context",
            "sig::SigningKey::sign_inner",
            "shake256::keccak_f1600",
            "shake256::Shake256::update",
            "shake256::Shake256::absorb_block",
            "shake256::Shake256::finalize_into::<64>",
            "shake256::Shake256::finalize_into::<104>",
            "shake256::Shake256::finalize_into::<156>",
            "<solidus416::shake256::Shake256 as zeroize::Zeroize>::zeroize",
            "core::ptr::drop_glue::<solidus416::shake256::Shake256>",
        },
        # Constant-time functions that legitimately contain fixed public loops or
        # public length/index checks. Branch secret-independence for these functions
        # is verified across compiler versions by scripts/audit-ctgrind.sh.
        "public_loop_functions": {
            "field::FieldElement::batch_invert",
            "scalar::Scalar::batch_invert",
            "field::FieldElement::pow_p_minus_3_div_4",
            "scalar::Scalar::bit",
            "scalar::Scalar::mul",
            "scalar::Scalar::invert",
            "montgomery::diffie_hellman",
            "montgomery::ladder",
            "edwards::EdwardsPoint::mul_scalar",
            "edwards::EdwardsPoint::mul_base",
            "edwards::EdwardsPoint::is_torsion_free",
            "edwards::EdwardsPoint::odd_multiples::<16>",
            "edwards::AffineNiels::select",
            "edwards::ProjectivePoint::double_n_to_extended",
            "solidus::SolidusPoint::hash_to_group",
            "sig::SigningKey::from_bytes",
            "sig::SigningKey::sign_with_context",
            "sig::SigningKey::sign_hedged_with_context",
            "sig::SigningKey::sign_inner",
            "shake256::keccak_f1600",
            "shake256::Shake256::update",
            "shake256::Shake256::absorb_block",
            "shake256::Shake256::finalize_into::<64>",
            "shake256::Shake256::finalize_into::<104>",
            "shake256::Shake256::finalize_into::<156>",
            "<solidus416::shake256::Shake256 as zeroize::Zeroize>::zeroize",
            "core::ptr::drop_glue::<solidus416::shake256::Shake256>",
        },
        "inline_helpers": {
            **edwards_inline_helpers("solidus416", "EdwardsPoint"),
            "field::FieldElement::add": (
                "<solidus416::field::FieldElement>::add:",
                "12FieldElement3add)",
            ),
            "field::FieldElement::sub": (
                "<solidus416::field::FieldElement>::sub:",
                "12FieldElement3sub)",
            ),
            "field::FieldElement::canonical": (
                "<solidus416::field::FieldElement>::canonical:",
                "9canonical)",
            ),
            "montgomery::ladder_step": (
                "solidus416::montgomery::ladder_step:",
                "11ladder_step)",
            ),
        },
        "audited_prefixes": ("field::FieldElement::", "scalar::", "montgomery::"),
        "subtle_types": ("field::FieldElement", "scalar::Scalar"),
    },
    "liquidus416": {
        "required": {
            "field::FieldElement::add",
            "field::FieldElement::sub",
            "field::FieldElement::mul",
            "field::FieldElement::square",
            "field::FieldElement::mul_small",
            "field::FieldElement::invert",
            "field::FieldElement::batch_invert",
            "field::FieldElement::pow_p_minus_5_div_8",
            "field::FieldElement::sqrt_ratio_i",
            "field::FieldElement::from_bytes_canonical",
            "field::FieldElement::from_bytes_mod_p",
            "field::FieldElement::from_bytes_mod_p_wide",
            "field::FieldElement::to_bytes",
            "arithmetic::encode",
            "arithmetic::mul",
            "scalar::Scalar::add",
            "scalar::Scalar::sub",
            "scalar::Scalar::mul",
            "scalar::Scalar::invert",
            "scalar::Scalar::batch_invert",
            "scalar::Scalar::from_canonical_bytes",
            "scalar::Scalar::from_bytes_mod_order",
            "scalar::Scalar::from_bytes_mod_order_wide",
            "edwards::ExtendedPoint::add",
            "edwards::ExtendedPoint::add_affine",
            "edwards::ExtendedPoint::add_niels",
            "edwards::ExtendedPoint::double",
            "edwards::ExtendedPoint::mul_by_cofactor",
            "edwards::ExtendedPoint::is_torsion_free",
            "edwards::ExtendedPoint::mul_scalar",
            "edwards::ExtendedPoint::mul_base",
            "edwards::ExtendedPoint::odd_multiples::<16>",
            "edwards::ExtendedPoint::compress",
            "edwards::ExtendedPoint::map_to_curve_elligator2",
            "edwards::CompressedPoint::decompress",
            "edwards::SubgroupPoint::from_bytes",
            "edwards::SubgroupPoint::from_uniform_bytes",
            "edwards::SubgroupPoint::hash_to_curve",
            "edwards::SubgroupPoint::mul_base",
            "edwards::SubgroupPoint::mul_scalar",
            "<liquidus416::edwards::ExtendedPoint as subtle::ConstantTimeEq>::ct_eq",
            "<liquidus416::edwards::ExtendedPoint as subtle::ConditionallySelectable>::conditional_select",
            "<liquidus416::edwards::SubgroupPoint as subtle::ConstantTimeEq>::ct_eq",
            "<liquidus416::edwards::SubgroupPoint as subtle::ConditionallySelectable>::conditional_select",
            "shake256::keccak_f1600",
            "shake256::Shake256::update",
            "shake256::Shake256::absorb_block",
            "shake256::Shake256::finalize_into::<64>",
            "shake256::Shake256::finalize_into::<104>",
            "<liquidus416::shake256::Shake256 as zeroize::Zeroize>::zeroize",
            "core::ptr::drop_glue::<liquidus416::shake256::Shake256>",
        },
        "public_loop_functions": {
            "arithmetic::mul",
            "field::FieldElement::batch_invert",
            "scalar::Scalar::batch_invert",
            "field::FieldElement::pow_p_minus_5_div_8",
            "scalar::Scalar::bit",
            "scalar::Scalar::invert",
            "edwards::ExtendedPoint::is_torsion_free",
            "edwards::ExtendedPoint::mul_scalar",
            "edwards::ExtendedPoint::mul_base",
            "edwards::ExtendedPoint::odd_multiples::<16>",
            "edwards::AffineNiels::select",
            "edwards::SubgroupPoint::hash_to_curve",
            "shake256::keccak_f1600",
            "shake256::Shake256::update",
            "shake256::Shake256::absorb_block",
            "shake256::Shake256::finalize_into::<64>",
            "shake256::Shake256::finalize_into::<104>",
            "<liquidus416::shake256::Shake256 as zeroize::Zeroize>::zeroize",
            "core::ptr::drop_glue::<liquidus416::shake256::Shake256>",
        },
        "inline_helpers": {
            **edwards_inline_helpers("liquidus416", "ExtendedPoint"),
            "field::FieldElement::add": (
                "<liquidus416::field::FieldElement>::add:",
                "12FieldElement3add)",
            ),
            "field::FieldElement::sub": (
                "<liquidus416::field::FieldElement>::sub:",
                "12FieldElement3sub)",
            ),
        },
        "audited_prefixes": ("field::FieldElement::", "scalar::", "arithmetic::"),
        "subtle_types": ("field::FieldElement", "scalar::Scalar"),
    },
    "solidus416-ifma": {
        "required": IFMA_FIELD_FUNCTIONS | IFMA_EDWARDS_FUNCTIONS | IFMA_PUBLIC_LOOP_FUNCTIONS | IFMA_HELPER_FUNCTIONS | {
            "avx512::decaf::compress",
            "avx512::decaf::compress_batch4",
            "avx512::decaf::from_uniform",
            "avx512::montgomery::x416_base",
        },
        "required_standalone": IFMA_FIELD_FUNCTIONS | IFMA_EDWARDS_FUNCTIONS | {
            "avx512::safegcd::invert_limbs_safegcd",
            "avx512::safegcd::divsteps_62",
        },
        "public_loop_functions": IFMA_PUBLIC_LOOP_FUNCTIONS,
        "inline_helpers": {},
        "audited_prefixes": ("avx512::safegcd::",),
        "subtle_types": (),
        "required_instructions": {
            name: IFMA_INSTRUCTIONS for name in IFMA_FIELD_FUNCTIONS
            if name.endswith(("::mul", "::square"))
        },
    },
    "solidus416-asm": {
        "required": ASM_FUNCTIONS,
        "required_standalone": ASM_FUNCTIONS,
        "public_loop_functions": ASM_PUBLIC_LOOP_FUNCTIONS,
        "inline_helpers": {},
        "audited_prefixes": (
            "field::", "montgomery::", "decaf::", "basepoint_table::TwistedAffineNiels::",
            "edwards::Cached::", "edwards::TwistedCached::", "edwards::Completed::",
            "edwards::Extended::", "edwards::TwistedExtended::",
            "edwards::Projective::", "edwards::TwistedProjective::",
            "edwards::comb_digit", "edwards::comb_multiple", "edwards::div4_mod_n",
            "edwards::signed_digit", "edwards::unsigned_window", "edwards::mul_base",
            "edwards::solidus_mul_scalar", "edwards::solidus_scalar_table",
            "edwards::solidus_mul_with_table",
        ),
        "subtle_types": (),
    },
}

symbol = re.compile(r"^([0-9a-f]+) <(.+)>:$")
instruction = re.compile(r"^\s*([0-9a-f]+):\s+([a-z].*)$")
prefix = re.compile(r"^(?:(?:rex(?:\.[A-Z]+)?|data16|addr32|bnd|notrack|lock|rep\w*|[cdefgs]s)\s+)+")
division = re.compile(r"i?div[bwlq]?")
division_helper = re.compile(r"\b__(?:u?div(?:mod)?|u?mod)(?:di|ti)[34]\b")
opmask = re.compile(r"\{%k[1-7]\}")


def audit_crate(crate, path):
    cfg = CONFIGS[crate]
    rust_crate = crate.replace("-", "_")
    required = cfg["required"]
    public_loop_functions = cfg["public_loop_functions"]
    inline_helpers = cfg["inline_helpers"]
    audited_prefixes = cfg["audited_prefixes"]
    required_instructions = cfg.get("required_instructions", {})
    subtle_re = re.compile(
        rf"^<{rust_crate}::(?:{'|'.join(cfg['subtle_types'])}) as subtle::"
    )
    unwrap_re = re.compile(rf"<({rust_crate}::(?:\w+::)*\w+)>(?=::)")

    def audited_symbol(name):
        name = unwrap_re.sub(r"\1", name).removeprefix(f"{rust_crate}::")
        name = name.replace("core::ptr::drop_in_place::<", "core::ptr::drop_glue::<", 1)
        if name.startswith(audited_prefixes):
            return name
        if name.split(".", 1)[0] in required or name in inline_helpers:
            return name
        if subtle_re.match(name):
            return name
        return None

    counts = defaultdict(Counter)
    standalone = set()
    opcodes = defaultdict(set)
    errors = []
    function = None
    start = 0
    leaf_inline = set()
    caller_inline = set()
    in_instructions = False

    with open(path, encoding="utf-8") as disassembly:
        for line in disassembly:
            line = line.rstrip()
            match = symbol.fullmatch(line)
            if match or line.startswith("Disassembly of section "):
                function = audited_symbol(match[2]) if match else None
                start = int(match[1], 16) if match else 0
                if function:
                    standalone.add(function)
                leaf_inline.clear()
                caller_inline.clear()
                in_instructions = False
                continue

            match = instruction.fullmatch(line)
            if not match:
                if in_instructions:
                    caller_inline.clear()
                    in_instructions = False
                if line.endswith(":"):
                    leaf_inline.clear()
                for name, (leaf, caller) in inline_helpers.items():
                    if line == leaf:
                        leaf_inline.add(name)
                    if caller and line.startswith("inlined by ") and line.endswith(caller):
                        caller_inline.add(name)
                continue

            in_instructions = True
            names = leaf_inline | caller_inline | ({function} if function else set())

            offset = int(match[1], 16) - start
            assembly = re.split(r"\s+[0-9a-f]+: R_X86_64_|\s+#", match[2], maxsplit=1)[0]
            assembly = " ".join(prefix.sub("", assembly).split())
            opcode, _, _ = assembly.partition(" ")
            is_division = bool(division.fullmatch(opcode))
            is_jump = (
                opcode.startswith("j") and not re.fullmatch(r"jmp[bwlq]?", opcode)
                or opcode.startswith("loop")
            )

            for name in sorted(names):
                count = counts[name]
                count["instructions"] += 1
                if name == function and name in required_instructions:
                    opcodes[name].add(opcode)
                if is_division or division_helper.search(line):
                    count["division"] += 1
                    errors.append(f"[{crate}] {name} at +{offset:#x}: integer division: {line.strip()}")
                if "(" in assembly and opmask.search(assembly):
                    errors.append(f"[{crate}] {name} at +{offset:#x}: masked memory operand: {assembly}")
                if is_jump:
                    count["jumps"] += 1
                    if name.split(".", 1)[0] not in public_loop_functions:
                        errors.append(
                            f"[{crate}] {name} at +{offset:#x}: unexpected conditional jump in branchless function: {assembly}"
                        )

    covered = {name.split(".", 1)[0] for name in counts}
    for name in sorted((required - covered) | (standalone - counts.keys())):
        errors.append(f"[{crate}] {name}: no compiled instructions found")
    for name in sorted(cfg.get("required_standalone", set()) - standalone):
        errors.append(f"[{crate}] {name}: expected a standalone function")
    for name, expected in sorted(required_instructions.items()):
        for opcode in sorted(expected - opcodes[name]):
            errors.append(f"[{crate}] {name}: expected {opcode} in the standalone function")

    print(f"=== {crate} ===")
    labels = {
        name: name.replace(f"<{rust_crate}::", "<", 1) + ("" if name in standalone else " (inlined)")
        for name in counts
    }
    width = max(map(len, labels.values()), default=len("Function"))
    print(f"{'Function':{width}}  {'Instructions':>12}  {'div/idiv':>8}  {'Cond. jumps':>12}")
    for name, count in sorted(counts.items()):
        print(f"{labels[name]:{width}}  {count['instructions']:12}  {count['division']:8}  {count['jumps']:12}")
    return errors


all_errors = []
for crate in CONFIGS:
    all_errors.extend(audit_crate(crate, Path(sys.argv[1]) / f"{crate}.disassembly"))

if all_errors:
    sys.stdout.flush()
    for error in all_errors:
        print(f"ERROR: {error}", file=sys.stderr)
    sys.exit(1)
print("PASS: zero integer divisions and zero conditional jumps in audited branchless functions.")
print("PASS: zero AVX-512 masked memory operands in audited functions.")
print("PASS: both IFMA52 opcodes are present in Fe4 and Fe8 multiplication and squaring in the default x86-64 build.")
PY

# Link through the solidus416 vector tests, which only call the public solidus416 API.
executable=$(cargo test --quiet --locked --release -p solidus416 --features ifma \
    --test vectors --no-run --target-dir "$audit_dir" --message-format=json | python3 -c '
import json
import sys
for line in sys.stdin:
    event = json.loads(line)
    if event.get("reason") == "compiler-artifact" and event.get("executable"):
        print(event["executable"])
')
objdump -d --demangle "$executable" > "$audit_dir/solidus416-ifma-linked.disassembly"
for pattern in 'solidus416_ifma::avx512::field::Fe4>?::mul' vpmadd52luq vpmadd52huq; do
    if ! grep -Eq "$pattern" "$audit_dir/solidus416-ifma-linked.disassembly"; then
        echo "ERROR: solidus416 --features ifma is missing $pattern" >&2
        exit 1
    fi
done
echo "PASS: solidus416 --features ifma links the AVX-512 backend and both IFMA52 opcodes."
