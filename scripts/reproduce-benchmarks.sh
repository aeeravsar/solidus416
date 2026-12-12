#!/usr/bin/env bash
set -euo pipefail

usage() {
    printf 'Usage: %s [--mode both|native|portable] [--core N] [--samples N] [--sample-ms M]\n' "$0"
    printf '       [--quick] [--skip-openssl] [--skip-libdecaf] [--out PATH]\n'
}

die() {
    printf '%s\n' "$*" >&2
    exit 1
}

mode=both
core=0
explicit_core=false
samples=31
sample_ms=15
warmup_ms=600
skip_openssl=false
skip_libdecaf=false
out=benchmarks_report.json
while (($#)); do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --quick) samples=7; sample_ms=5; shift ;;
        --skip-openssl) skip_openssl=true; shift ;;
        --skip-libdecaf) skip_libdecaf=true; shift ;;
        --mode|--core|--samples|--sample-ms|--out)
            (($# >= 2)) || die "Missing value for $1."
            case "$1" in
                --mode) mode=$2 ;;
                --core) core=$2; explicit_core=true ;;
                --samples) samples=$2 ;;
                --sample-ms) sample_ms=$2 ;;
                --out) out=$2 ;;
            esac
            shift 2
            ;;
        *) usage >&2; die "Unknown option $1." ;;
    esac
done

case "$mode" in
    both) modes=(portable native) ;;
    portable|native) modes=("$mode") ;;
    *) die '--mode must be both, native, or portable.' ;;
esac
[[ "$core" =~ ^(0|[1-9][0-9]*)$ ]] || die '--core must be a nonnegative integer.'
[[ "$samples" =~ ^[1-9][0-9]*$ ]] || die '--samples must be a positive integer.'
[[ "$sample_ms" =~ ^[1-9][0-9]*$ ]] || die '--sample-ms must be a positive integer.'
[[ -n "$out" ]] || die '--out needs a path.'
[[ "$out" = /* ]] || out="$PWD/$out"
[[ $(uname -s) == Linux && $(uname -m) == x86_64 ]] || die 'This build matrix requires x86-64 Linux.'

for tool in cargo rustc git python3; do
    command -v "$tool" >/dev/null || die "Required tool unavailable: $tool"
done
if ! "$skip_openssl" || ! "$skip_libdecaf"; then
    command -v gcc >/dev/null || die 'Required tool unavailable: gcc'
fi
if ! "$skip_openssl"; then
    for tool in curl tar sha256sum perl make; do
        command -v "$tool" >/dev/null || die "Required tool unavailable: $tool"
    done
fi
if ! "$skip_libdecaf"; then
    command -v cmake >/dev/null || die 'Required tool unavailable: cmake'
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LC_ALL=C
# Cargo gives this environment variable precedence over RUSTFLAGS.
unset CARGO_ENCODED_RUSTFLAGS

pin=()
pinned_core=
if command -v taskset >/dev/null; then
    if ! taskset -c "$core" true 2>/dev/null; then
        "$explicit_core" && die "Cannot pin to requested CPU $core."
        core=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
        taskset -c "$core" true || die "Cannot pin to available CPU $core."
        printf 'CPU 0 is unavailable in this affinity mask. Using CPU %s.\n' "$core" >&2
    fi
    pin=(taskset -c "$core")
    pinned_core=$core
else
    printf 'taskset is unavailable. Running without CPU affinity.\n' >&2
fi

cpu_has_flags() {
    awk -v cpu="$pinned_core" -v required="$*" '
        BEGIN { n = split(required, flags) }
        $1 == "processor" { selected = cpu == "" || $NF == cpu }
        $1 == "flags" && selected {
            found = 1
            for (i = 1; i <= n; i++) {
                if ($0 !~ ("[[:space:]]" flags[i] "([[:space:]]|$)")) missing = 1
            }
        }
        END { exit !(found && !missing) }
    ' /proc/cpuinfo
}

has_ifma=false
if cpu_has_flags avx512ifma avx512vl; then
    has_ifma=true
fi
has_asm=false
if cpu_has_flags bmi2 adx avx2; then
    has_asm=true
fi

cache="$PWD/.cache/benchmarks"
openssl_cache="$PWD/.cache/openssl"
openssl_version=3.5.10
openssl_url="https://github.com/openssl/openssl/releases/download/openssl-${openssl_version}/openssl-${openssl_version}.tar.gz"
openssl_sha256=809c73022dfbda5dc7c6c6908cb838d59cbbace61c02f4e6b5cbf0b3c456ca03
decaf="$PWD/.cache/libdecaf"
decaf_url=https://git.code.sf.net/p/ed448goldilocks/code
decaf_commit=41f5d283d3966800a76707399fcb98efbd75f136
mkdir -p -- "$cache"
if command -v flock >/dev/null; then
    # Serialize runs sharing cached build directories and their binaries.
    exec {bench_lock}>"$cache/runner.lock"
    flock "$bench_lock"
fi
scratch=$(mktemp -d "$cache/run.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

git_commit=$(git rev-parse HEAD)
git_dirty=false
if [[ -n $(git status --porcelain --untracked-files=normal) ]]; then
    git_dirty=true
fi
timestamp=$(date -u +'%Y-%m-%dT%H:%M:%SZ')

if ! "$skip_openssl"; then
    mkdir -p -- "$openssl_cache"
    openssl_tar="$openssl_cache/openssl-${openssl_version}.tar.gz"
    openssl_src="$openssl_cache/src-${openssl_version}"
    if [[ ! -f "$openssl_tar" ]]; then
        curl --fail --silent --show-error --location --retry 3 \
            --output "$openssl_tar.tmp" "$openssl_url"
        mv -f -- "$openssl_tar.tmp" "$openssl_tar"
    fi
    printf '%s  %s\n' "$openssl_sha256" "$openssl_tar" | sha256sum -c - >/dev/null ||
        die "SHA-256 verification failed for $openssl_tar."
    if [[ ! -f "$openssl_src/Configure" ]]; then
        rm -rf -- "$openssl_src" "$openssl_src.tmp"
        mkdir -p -- "$openssl_src.tmp"
        tar -xzf "$openssl_tar" --strip-components=1 -C "$openssl_src.tmp"
        mv -f -- "$openssl_src.tmp" "$openssl_src"
    fi
fi

if ! "$skip_libdecaf"; then
    mkdir -p -- "$decaf"
    if [[ ! -d "$decaf/src/.git" ]]; then
        git clone --no-checkout "$decaf_url" "$decaf/src"
    fi
    if ! git -C "$decaf/src" cat-file -e "$decaf_commit^{commit}" 2>/dev/null; then
        git -C "$decaf/src" fetch "$decaf_url" "$decaf_commit"
    fi
    if [[ $(git -C "$decaf/src" rev-parse HEAD) != "$decaf_commit" ]] ||
        git -C "$decaf/src" symbolic-ref -q HEAD >/dev/null; then
        git -C "$decaf/src" checkout --detach "$decaf_commit"
    fi
    [[ -z $(git -C "$decaf/src" status --porcelain --untracked-files=normal) ]] ||
        die "The cached libdecaf checkout at $decaf/src has local changes."
fi

build_rust() {
    local target_dir=$1 flags=$2 features=${3:-}
    local feature_args=()
    if [[ -n "$features" ]]; then
        feature_args=(--features "$features")
    fi
    RUSTFLAGS="$flags" cargo build --quiet --manifest-path benchmarks/Cargo.toml \
        --locked --release --target-dir "$target_dir" "${feature_args[@]}"
}

bench_args=(--samples "$samples" --sample-ms "$sample_ms" --warmup-ms "$warmup_ms")
serial_cfg='--cfg curve25519_dalek_backend="serial"'
for build in "${modes[@]}"; do
    cpu=x86-64
    if [[ "$build" == native ]]; then
        cpu=native
    fi
    rustflags="-C target-cpu=$cpu $serial_cfg"
    auto_flags="-C target-cpu=$cpu"
    cflags=(-std=gnu11 -O3 "-march=$cpu" -Wall -Wextra -Werror)
    library_flags="-O3 -march=$cpu -DNDEBUG"
    rust_id=$({
        rustc -vV
        rustc --print target-cpus -C "target-cpu=$cpu"
        rustc --print cfg -C "target-cpu=$cpu"
    } | git hash-object --stdin)
    serial_dir="$cache/target-$build-$rust_id"
    auto_dir="$cache/target-$build-auto-$rust_id"
    ifma_dir="$cache/target-$build-ifma-$rust_id"
    asm_dir="$cache/target-$build-asm-$rust_id"

    printf 'Building %s benchmarks.\n' "$build" >&2
    build_rust "$serial_dir" "$rustflags"
    if [[ "$build" == native ]]; then
        build_rust "$auto_dir" "$auto_flags"
        printf '%s\n' "$auto_flags" > "$scratch/$build.rustflags-auto"
    fi
    if "$has_ifma"; then
        build_rust "$ifma_dir" "$rustflags" solidus-ifma
        printf '%s\n' "$rustflags" > "$scratch/$build.rustflags-ifma"
    fi
    if "$has_asm"; then
        build_rust "$asm_dir" "$rustflags" solidus-asm
        printf '%s\n' "$rustflags" > "$scratch/$build.rustflags-asm"
    fi

    if ! "$skip_openssl"; then
        openssl_build="$openssl_cache/build-$build-${openssl_version}"
        openssl_id=$({
            printf '%s\n' "$openssl_sha256" "$library_flags"
            gcc --version
            gcc "-march=$cpu" -Q --help=target
            perl -v
        } | git hash-object --stdin)
        if [[ ! -r "$openssl_build/bench-build-id" || $(<"$openssl_build/bench-build-id") != "$openssl_id" || ! -f "$openssl_build/libcrypto.a" ]]; then
            rm -rf -- "$openssl_build"
            mkdir -p -- "$openssl_build"
            if ! (
                cd "$openssl_build"
                "$openssl_src/Configure" linux-x86_64 no-shared no-module no-apps no-docs no-tests \
                    CC=gcc "CFLAGS=$library_flags"
                make -j"$(nproc)" build_libs
            ) > "$scratch/$build-openssl.log" 2>&1; then
                cat "$scratch/$build-openssl.log" >&2
                die "OpenSSL ${openssl_version} failed to build in $build mode."
            fi
            printf '%s\n' "$openssl_id" > "$openssl_build/bench-build-id"
        fi
        gcc "${cflags[@]}" -I"$openssl_build/include" -I"$openssl_src/include" \
            benchmarks/c/bench_openssl.c "$openssl_build/libcrypto.a" -lpthread -ldl \
            -o "$scratch/$build-openssl"
        printf '%s\n' "$library_flags" > "$scratch/$build.openssl-flags"
    fi
    if ! "$skip_libdecaf"; then
        lib_build="$decaf/build-$build"
        lib_id=$({
            printf '%s\n' "$decaf_commit" "$library_flags"
            gcc --version
            gcc "-march=$cpu" -Q --help=target
            cmake --version
        } | git hash-object --stdin)
        clean_build=()
        if [[ ! -r "$lib_build/bench-build-id" || $(<"$lib_build/bench-build-id") != "$lib_id" ]]; then
            clean_build=(--clean-first)
        fi
        if ! (cmake -S "$decaf/src" -B "$lib_build" -DCMAKE_BUILD_TYPE=Release \
                  -DCMAKE_C_COMPILER=gcc -DCMAKE_C_FLAGS= -DCMAKE_CXX_FLAGS= \
                  "-DCMAKE_C_FLAGS_RELEASE=$library_flags" -DCMAKE_EXPORT_COMPILE_COMMANDS=ON \
                  -DENABLE_SHARED=OFF -DENABLE_STATIC=ON -DENABLE_TESTS=OFF \
                  -DENABLE_STRICT=ON -DENABLE_SANITIZER=OFF -DGENERATED_SOURCE_PATH=OFF &&
              cmake --build "$lib_build" --config Release --target decaf-static --parallel "${clean_build[@]}"
             ) > "$scratch/$build-cmake.log" 2>&1; then
            cat "$scratch/$build-cmake.log" >&2
            die "libdecaf failed to build in $build mode."
        fi
        printf '%s\n' "$lib_id" > "$lib_build/bench-build-id"
        gcc "${cflags[@]}" "-DLIBDECAF_COMMIT=\"$decaf_commit\"" \
            -I"$lib_build/src/GENERATED/include" benchmarks/c/bench_libdecaf.c \
            "$lib_build/src/libdecaf.a" -o "$scratch/$build-libdecaf"
        printf '%s\n' "$library_flags" > "$scratch/$build.libdecaf-flags"
        cp "$lib_build/compile_commands.json" "$scratch/$build.libdecaf-commands.json"
    fi
    printf '%s\n' "$rustflags" > "$scratch/$build.rustflags"
    printf '%s\n' "${cflags[*]}" > "$scratch/$build.cflags"

    printf 'Measuring %s benchmarks.\n' "$build" >&2
    "${pin[@]}" "$serial_dir/release/ecc-benchmarks" "${bench_args[@]}" \
        --json-out "$scratch/$build-rust.json"
    if [[ "$build" == native ]]; then
        "${pin[@]}" "$auto_dir/release/ecc-benchmarks" "${bench_args[@]}" \
            --suite dalek --backend-label auto_simd --json-out "$scratch/$build-auto.json"
    fi
    if "$has_ifma"; then
        "${pin[@]}" "$ifma_dir/release/ecc-benchmarks" "${bench_args[@]}" \
            --suite solidus416 --backend-label ifma_dispatch --json-out "$scratch/$build-ifma-dispatch.json"
        "${pin[@]}" "$ifma_dir/release/ecc-benchmarks" "${bench_args[@]}" \
            --suite solidus416-ifma --json-out "$scratch/$build-ifma.json"
    fi
    if "$has_asm"; then
        "${pin[@]}" "$asm_dir/release/ecc-benchmarks" "${bench_args[@]}" \
            --suite solidus416 --backend-label asm_dispatch --json-out "$scratch/$build-asm-dispatch.json"
        "${pin[@]}" "$asm_dir/release/ecc-benchmarks" "${bench_args[@]}" \
            --suite solidus416-asm --json-out "$scratch/$build-asm.json"
    fi
    for baseline in openssl libdecaf; do
        if [[ -x "$scratch/$build-$baseline" ]]; then
            "${pin[@]}" "$scratch/$build-$baseline" "${bench_args[@]}" --json-out "$scratch/$build-$baseline.json"
        fi
    done
done

python3 - "$scratch" "$out" "$timestamp" "$git_commit" "$git_dirty" "$pinned_core" \
    "$openssl_url" "$openssl_version" "$openssl_sha256" \
    "$decaf_url" "$decaf_commit" "$samples" "$sample_ms" "$warmup_ms" \
    "$skip_openssl" "$skip_libdecaf" "$has_ifma" "$has_asm" "${modes[@]}" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import sys
import tempfile

(work, out, timestamp, commit, dirty, pinned,
 openssl_url, openssl_version, openssl_sha256,
 decaf_url, decaf_commit,
 samples, sample_ms, warmup_ms, skip_openssl, skip_libdecaf, has_ifma, has_asm, *modes) = sys.argv[1:]
work, out = Path(work), Path(out)
pinned = int(pinned) if pinned else None
expected_options = dict(samples=int(samples), sample_ms=int(sample_ms), warmup_ms=int(warmup_ms))


def read(path):
    try:
        return Path(path).read_text().strip()
    except OSError:
        return None


def version(*command):
    try:
        return subprocess.check_output(command, text=True, stderr=subprocess.DEVNULL).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def decode_cpus(cpu_list):
    for interval in cpu_list.split(","):
        first, _, last = interval.partition("-")
        yield from range(int(first), int(last or first) + 1)


cpu_root = Path("/sys/devices/system/cpu")
cpuinfo = Path("/proc/cpuinfo").read_text().strip().split("\n\n")
cpus = [{k.strip(): v.strip() for k, v in
         (line.split(":", 1) for line in entry.splitlines() if ":" in line)} for entry in cpuinfo]
cpu = next((entry for entry in cpus if entry.get("processor") == str(pinned)), cpus[0])
online = list(decode_cpus(read(cpu_root / "online") or "0"))
topology = {read(cpu_root / f"cpu{n}/topology/core_cpus_list") for n in online}
governors = sorted({governor for n in online if
                    (governor := read(cpu_root / f"cpu{n}/cpufreq/scaling_governor"))})
boost = None
boost_control = None
for control, enabled_value in (("cpufreq/boost", "1"), ("intel_pstate/no_turbo", "0"),
                               ("amd_pstate/cpb_boost", "1")):
    if (state := read(cpu_root / control)) in {"0", "1"}:
        boost = state == enabled_value
        boost_control = str(cpu_root / control)
        break

direct_crates = {"solidus416", "solidus416-asm", "solidus416-ifma",
                 "liquidus416", "p384", "p521", "aws-lc-rs", "ed448-goldilocks",
                 "curve25519-dalek", "x25519-dalek", "ed25519-dalek", "libc"}
lockfile = Path("benchmarks/Cargo.lock")
locked = dict(re.findall(r'^\[\[package\]\]\nname = "([^"]+)"\nversion = "([^"]+)"',
                         lockfile.read_text(), re.M))
if not direct_crates <= locked.keys():
    raise SystemExit("Cannot read benchmark dependency versions from Cargo.lock.")

inputs = [lockfile, Path("benchmarks/Cargo.toml"), Path("benchmarks/src/main.rs"),
          *sorted(Path("benchmarks/c").glob("bench_*.c")), Path("benchmarks/c/bench_common.h"),
          Path("scripts/reproduce-benchmarks.sh")]
provenance = {
    "timestamp_utc": timestamp,
    "git_commit": commit,
    "git_dirty": dirty == "true",
    "hostname": platform.node(),
    "os": platform.platform(),
    "kernel": platform.release(),
    "architecture": platform.machine(),
    "cpu_model": cpu.get("model name"),
    "physical_cores": len(topology) if None not in topology else None,
    "logical_cores": os.sysconf("SC_NPROCESSORS_ONLN"),
    "isa_flags": {flag: flag in cpu.get("flags", "").split()
                  for flag in ("bmi2", "adx", "avx2", "avx512f", "avx512ifma")},
    "scaling_governor": (read(cpu_root / f"cpu{pinned}/cpufreq/scaling_governor")
                         if pinned is not None else governors or None),
    "turbo_boost_enabled": boost,
    "turbo_boost_control": boost_control,
    "perf_event_paranoid": (int(paranoid) if (paranoid := read("/proc/sys/kernel/perf_event_paranoid"))
                            is not None else None),
    "pinned_core": pinned,
    "versions": {"rustc": version("rustc", "-vV"), "gcc": version("gcc", "--version"),
                 "cmake": version("cmake", "--version")},
    "openssl_source": openssl_url,
    "openssl_version": openssl_version,
    "openssl_sha256": openssl_sha256,
    "libdecaf_source": decaf_url,
    "libdecaf_commit": decaf_commit,
    "crate_versions": {name: locked[name] for name in sorted(direct_crates)},
    "benchmark_input_sha256": {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs},
    "openssl_environment": {name: os.environ.get(name)
                            for name in ("OPENSSL_ia32cap", "OPENSSL_CONF", "OPENSSL_MODULES")},
    "build_flags": {},
}


def collect(mode, name, expected):
    path = work / f"{mode}-{name}.json"
    data = json.loads(path.read_text())
    rows = data.pop("rows")
    for option, value in expected_options.items():
        if data[option] != value:
            raise SystemExit(f"{path.name}: unexpected {option}")
    used = set()
    for row in rows:
        identity = row["suite"], row["op"]
        if (identity in used or row["self_test"] != "passed"
                or row["cycle_counter"] != data["cycle_counter"]):
            raise SystemExit(f"{path.name}: invalid result for {identity}")
        used.add(identity)
    grouped = {suite: dict(data, rows=[row for row in rows if row["suite"] == suite])
               for suite in expected}
    if (len(rows) != sum(expected.values())
            or any(len(grouped[suite]["rows"]) != count for suite, count in expected.items())):
        raise SystemExit(f"{path.name}: incomplete suite")
    return grouped


runs = {}
for mode in modes:
    flags = {
        "RUSTFLAGS": {"serial": read(work / f"{mode}.rustflags")},
        "CFLAGS": read(work / f"{mode}.cflags"),
    }
    if mode == "native":
        flags["RUSTFLAGS"]["auto_simd"] = read(work / f"{mode}.rustflags-auto")
    if has_ifma == "true":
        flags["RUSTFLAGS"]["ifma_dispatch"] = read(work / f"{mode}.rustflags-ifma")
        flags["features"] = {"ifma_dispatch": "solidus-ifma"}
    if has_asm == "true":
        flags["RUSTFLAGS"]["asm_dispatch"] = read(work / f"{mode}.rustflags-asm")
        flags.setdefault("features", {})["asm_dispatch"] = "solidus-asm"
    if skip_openssl == "false":
        flags["openssl_CFLAGS"] = read(work / f"{mode}.openssl-flags")
    if skip_libdecaf == "false":
        commands = json.loads((work / f"{mode}.libdecaf-commands.json").read_text())
        # These retain every actual compiler switch added by the upstream project.
        lib_flags = set()
        for entry in commands:
            tokens = shlex.split(entry["command"])
            args = tokens[1:tokens.index("-o")]
            lib_flags.add(shlex.join(args))
        flags["libdecaf_CMAKE_C_FLAGS_RELEASE"] = read(work / f"{mode}.libdecaf-flags")
        flags["libdecaf_compile_flags"] = sorted(lib_flags)
    provenance["build_flags"][mode] = flags

    suites = collect(mode, "rust", {"solidus416": 18, "liquidus416": 8,
                                    "p384": 8, "p521": 8, "aws-lc": 9,
                                    "ed448-goldilocks": 8, "dalek": 9})
    suites["solidus416"] = {"scalar": suites["solidus416"]}
    suites["dalek"] = {"serial": suites["dalek"]}
    if mode == "native":
        suites["dalek"]["auto_simd"] = collect(mode, "auto", {"dalek": 9})["dalek"]
    if has_ifma == "true":
        dispatch = collect(mode, "ifma-dispatch", {"solidus416": 18})["solidus416"]
        if any(row.get("hardware_ifma") is not True for row in dispatch["rows"]):
            raise SystemExit("The Solidus416 IFMA dispatch suite requires a hardware IFMA build.")
        suites["solidus416"]["ifma_dispatch"] = dispatch
        ifma = collect(mode, "ifma", {"solidus416-ifma": 12})["solidus416-ifma"]
        if any(row.get("hardware_ifma") is not True for row in ifma["rows"]):
            raise SystemExit("The Solidus416 IFMA suite requires a hardware IFMA build.")
        suites["solidus416-ifma"] = ifma
    if has_asm == "true":
        dispatch = collect(mode, "asm-dispatch", {"solidus416": 18})["solidus416"]
        asm = collect(mode, "asm", {"solidus416-asm": 8})["solidus416-asm"]
        for row in dispatch["rows"] + asm["rows"]:
            if (row.get("hardware_asm") is not True or row["unsafe_code"] is not True
                    or row["tier"] != "scalar_asm_rust"):
                raise SystemExit("The Solidus416 ASM suites require a hardware BMI2+ADX+AVX2 build.")
        suites["solidus416"]["asm_dispatch"] = dispatch
        suites["solidus416-asm"] = asm
    if skip_openssl == "false":
        suites.update(collect(mode, "openssl", {"openssl": 12}))
    if skip_libdecaf == "false":
        suites.update(collect(mode, "libdecaf", {"libdecaf": 8}))
    runs[mode] = suites


def run_entries(suites):
    for suite, result in suites.items():
        if suite in {"dalek", "solidus416"}:
            for backend, run in result.items():
                yield f"{suite} ({backend})", run
        else:
            yield suite, result


counters = sorted({r["cycle_counter"] for suites in runs.values() for _, r in run_entries(suites)})
report = {
    "schema_version": 1,
    "provenance": provenance,
    "methodology": {
        **expected_options,
        "cycle_counter": counters[0] if len(counters) == 1 else "mixed",
        "cycle_counters": counters,
        "wall_clock": {"rust": "std::time::Instant", "c": "CLOCK_MONOTONIC_RAW"},
        "notes": [
            "Each executable warms up once before timing. Each operation passes its self-test before calibration.",
            "The harness doubles the iteration count until calibration reaches the requested duration. If any measured sample is shorter, it doubles the count and restarts the series. All reported samples for an operation use the same count.",
            "The reported quartiles interpolate at sorted zero-based ranks (N - 1) times 0.25, 0.50, and 0.75. IQR equals Q3 minus Q1.",
            "Each sample is divided by its iteration count and batch size. N=32 rows report per-signature measurements. Timing includes the timed loop, measurement boundaries, and any library dispatch described in the row.",
            "Hardware CPU cycles count the calling thread in user mode at the running core frequency. Turbo can change wall time and the relationship between core cycles and time.",
            "rdtsc_ref_ticks measures elapsed TSC reference ticks, including time when the thread is descheduled. The cycles field is null if no counter is available.",
            "Single signature rows use a 64-byte message. Batch rows use distinct 64-byte messages, keys, and signatures. Fixture setup and key generation for DH and signature rows occur outside the timed loops. OpenSSL generates benchmark keys through its provider.",
            "The scalar solidus416 and liquidus416 crates use forbid(unsafe_code). Counter FFI and timestamp assembly are in the harness.",
            "Dalek tier and unsafe_code describe the build configuration. Its backend_dispatch field identifies the available runtime path for dispatched operations. Some operations use serial algorithms in both builds.",
            "C rows identify optimized native libraries built from pinned source with C or assembly implementations (OpenSSL 3.5.10 LTS static libcrypto and pinned libdecaf) compiled with the mode's target flags.",
            "The libdecaf Decaf448 base operation uses a precomputed comb, and its Ed448 signing uses decaf_ed448_keypair_sign with a pre-derived keypair. Per-operation notes record other scope differences.",
        ],
    },
    "runs": runs,
}
if has_ifma == "false":
    report["methodology"]["notes"].append(
        "The Solidus416 IFMA suites were skipped because the pinned CPU lacks avx512ifma or avx512vl."
    )
if has_asm == "false":
    report["methodology"]["notes"].append(
        "The Solidus416 ASM suites were skipped because BMI2 and ADX were unavailable on at least one candidate CPU."
    )
temporary = None
try:
    with tempfile.NamedTemporaryFile(mode="w", dir=out.parent, prefix=".benchmark-",
                                     encoding="utf-8", delete=False) as output:
        temporary = Path(output.name)
        json.dump(report, output, indent=2, allow_nan=False)
        output.write("\n")
    os.replace(temporary, out)
finally:
    if temporary is not None:
        temporary.unlink(missing_ok=True)

families = [
    ("Key generation", {"x416_keygen", "x416_keygen_batch8", "x448_keygen", "x25519_keygen", "ecdh_keygen"}),
    ("Key agreement", {"x416_dh", "x416_dh_batch8", "x448_dh", "x25519_dh", "ecdh_dh", "p384_ecdh_dh", "p521_ecdh_dh"}),
    ("Fixed-base multiplication", {"group_mul_base", "group_mul_base_batch8", "subgroup_mul_base", "decaf_mul_base", "ristretto_mul_base"}),
    ("Variable-base multiplication", {"group_mul_scalar", "group_mul_scalar_batch8", "subgroup_mul_scalar", "decaf_mul_scalar", "ristretto_mul_scalar"}),
    ("Point compression", {"group_compress", "subgroup_compress", "decaf_compress", "ristretto_compress"}),
    ("Point decompression", {"group_decompress", "subgroup_from_bytes", "decaf_decompress", "ristretto_decompress"}),
    ("Signing", {"sig_sign", "sig_sign_hedged", "ecdsa_sign", "p384_ecdsa_sign", "p521_ecdsa_sign", "ed448_sign", "ed25519_sign"}),
    ("Verification", {"sig_verify", "ecdsa_verify", "p384_ecdsa_verify", "p521_ecdsa_verify", "ed448_verify", "ed25519_verify", "ed25519_verify_strict"}),
    ("Batch verification", {"sig_verify_batch_32", "ed25519_verify_batch_32"}),
    ("Half-aggregated verification", {"sig_half_aggregate_32", "sig_verify_half_agg_32"}),
    ("Elligator-2", {"ell2_encode_stealth", "ell2_decode"}),
    ("Hash-to-group", {"hash_to_group", "subgroup_hash_to_curve"}),
]
units = {"perf_hw_cpu_cycles": "core cycles", "rdtsc_ref_ticks": "TSC ticks", "none": "no counter"}
field = [("Field arithmetic", {"field_mul", "field_square", "field_mul_small", "field_invert"}),
         ("Packed field arithmetic", {"field_mul_x4", "field_square_x4", "field_mul_x8", "field_square_x8"})]
for mode, suites in runs.items():
    count = sum(len(r["rows"]) for _, r in run_entries(suites))
    print(f"\n{mode.capitalize()} medians ({count} operation self-tests passed)")
    summary_families = field[:1] + (field[1:] if "solidus416-ifma" in suites else []) + families
    for family, ops in summary_families:
        print(f"  {family}")
        for label, result in run_entries(suites):
            for row in result["rows"]:
                if row["op"] not in ops:
                    continue
                counter = units[row["cycle_counter"]]
                cycle_text = f"{row['cycles']['median']:,.0f} {counter}" if row["cycles"] else counter
                print(f"    {label:<19} {row['op']:<23} {cycle_text:>20}  {row['ns']['median'] / 1000:9.3f} us")
print(f"\nCertificate written to {out}")
PY
