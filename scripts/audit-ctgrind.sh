#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
repo_dir=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'echo "FAIL: ctgrind audit (see output above)." >&2' ERR

cc=${CC:-gcc}
if ! command -v valgrind >/dev/null || ! command -v "$cc" >/dev/null || ! printf '#include <valgrind/memcheck.h>\n' | "$cc" -E - >/dev/null 2>&1; then
    echo "FAIL: ctgrind requires Valgrind, <valgrind/memcheck.h>, and a C compiler (gcc or CC)." >&2
    exit 1
fi

mkdir "$tmp/driver"
cat > "$tmp/audit.rs" <<'RUST'
#![no_std]

use core::{hint::black_box, panic::PanicInfo};
use solidus416::{
    CompressedSolidus, EdwardsPoint, FieldElement as SolidusField,
    MontgomeryPoint, Scalar as SolidusScalar, SolidusPoint, montgomery, sig::SigningKey,
};
use liquidus416::{
    CompressedPoint, ExtendedPoint, FieldElement as LiquidusField, Scalar as LiquidusScalar,
    SubgroupPoint,
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

#[panic_handler]
fn panic(_: &PanicInfo<'_>) -> ! {
    unsafe extern "C" {
        fn abort() -> !;
    }
    unsafe { abort() }
}

unsafe extern "C" {
    fn ctgrind_taint(ptr: *mut u8, len: usize);
}

fn audit_solidus416_field(a_bytes: &[u8; 52], b_bytes: &[u8; 52], choice: Choice) {
    let a = SolidusField::from_bytes_mod_p(a_bytes);
    let b = SolidusField::from_bytes_mod_p(b_bytes);
    let small = u32::from_le_bytes(*b_bytes.first_chunk().unwrap());
    black_box(SolidusField::from_bytes_canonical(a_bytes));
    black_box(a.add(&b));
    black_box(a.sub(&b));
    black_box(a.neg());
    black_box(a.mul(&b));
    black_box(a.square());
    black_box(a.mul_small(small));
    black_box(a.invert());
    let mut batch = [a; 65];
    batch[1] = b;
    batch[63] = SolidusField::conditional_select(&a, &SolidusField::ZERO, choice);
    batch[64] = b;
    SolidusField::batch_invert(&mut batch);
    black_box(batch);
    black_box(SolidusField::sqrt_ratio_m1(&a, &b));
    black_box(a.ct_abs());
    black_box(a.is_negative());
    black_box(a.ct_eq(&b));
    black_box(SolidusField::conditional_select(&a, &b, choice));
    black_box(a.to_bytes());
}

fn audit_solidus416_scalar(input: &[u8; 104], bytes: &[u8; 52], choice: Choice) -> SolidusScalar {
    let a = SolidusScalar::from_bytes_mod_order(bytes);
    let b = SolidusScalar::from_bytes_mod_order_wide(input);
    black_box(SolidusScalar::from_canonical_bytes(bytes));
    black_box(a.add(&b));
    black_box(a.sub(&b));
    black_box(a.neg());
    black_box(a.mul(&b));
    black_box(a.invert());
    let mut batch = [a; 65];
    batch[1] = b;
    batch[63] = SolidusScalar::conditional_select(&a, &SolidusScalar::ZERO, choice);
    batch[64] = SolidusScalar::conditional_select(&b, &SolidusScalar::ZERO, !choice);
    SolidusScalar::batch_invert(&mut batch);
    black_box(batch);
    black_box(a.bit(173));
    black_box(a.ct_eq(&b));
    black_box(SolidusScalar::conditional_select(&a, &b, choice));
    black_box(a.to_bytes());
    a
}

fn audit_solidus416(input: &[u8; 104], a: &[u8; 52], b: &[u8; 52], choice: Choice) {
    audit_solidus416_field(a, b, choice);
    let scalar = audit_solidus416_scalar(input, a, choice);

    let montgomery_a = MontgomeryPoint(*a);
    let montgomery_b = MontgomeryPoint(*b);
    black_box(MontgomeryPoint::conditional_select(&montgomery_a, &montgomery_b, choice));
    black_box(montgomery_a.ct_eq(&montgomery_b));
    black_box(montgomery::x416(a, b));
    black_box(montgomery::x416_base(a));
    let ss1 = montgomery::diffie_hellman(a, &montgomery_b);
    let ss2 = montgomery::diffie_hellman(b, &montgomery_a);
    let fallback = montgomery::diffie_hellman(
        &[1; 52],
        &MontgomeryPoint(montgomery::X416_BASEPOINT_BYTES),
    )
    .unwrap();
    let ss1_val = black_box(ss1.unwrap_or(fallback));
    let ss2_val = black_box(ss2.unwrap_or(fallback));
    black_box(montgomery::SharedSecret::conditional_select(&ss1_val, &ss2_val, choice));
    black_box(ss1_val.ct_eq(&ss2_val));
    black_box((ss1, ss2));

    let u = SolidusField::from_bytes_mod_p(a);
    black_box(montgomery::ell2_decode(a));
    black_box(montgomery::ell2_encode(&u, choice));
    black_box(montgomery::ell2_encode_stealth(a, b[0]));

    let edwards = EdwardsPoint::mul_base(&scalar);
    let doubled = black_box(edwards.double());
    black_box(edwards.ct_eq(&doubled));
    black_box(EdwardsPoint::conditional_select(&edwards, &doubled, choice));
    black_box(edwards.add(&doubled));
    black_box(doubled.mul_scalar(&scalar));
    black_box(edwards.is_torsion_free());

    black_box(SigningKey::from_bytes(a).is_some());
    let mut k = SigningKey::from_bytes(&[7; 52]).unwrap();
    unsafe { ctgrind_taint((&raw mut k).cast(), core::mem::size_of::<SigningKey>()) };
    black_box(k.verifying_key());
    black_box(k.sign(b));
    let _ = black_box(k.sign_with_context(b, b"ctx"));
    black_box(k.sign_hedged(b, b));
    let _ = black_box(k.sign_hedged_with_context(b, b"ctx", b));

    let solidus = SolidusPoint::from_uniform_bytes(input);
    black_box(SolidusPoint::hash_to_group(a, b"Solidus416/hash-to-group"));
    black_box(SolidusPoint::mul_base(&scalar));
    let doubled = black_box(solidus.double());
    black_box(solidus.add(&doubled));
    black_box(doubled.mul_scalar(&scalar));
    black_box(solidus.to_montgomery());
    black_box(solidus.ct_eq(&doubled));
    black_box(SolidusPoint::conditional_select(&solidus, &doubled, choice));
    let compressed = black_box(solidus.compress());
    let encoded = CompressedSolidus(*b);
    black_box(compressed.ct_eq(&encoded));
    black_box(CompressedSolidus::conditional_select(&compressed, &encoded, choice));
    black_box(compressed.decompress());
    black_box(encoded.decompress());
}

fn audit_liquidus416(input: &[u8; 104], a_bytes: &[u8; 52], b_bytes: &[u8; 52], choice: Choice) {
    let a = LiquidusField::from_bytes_mod_p(a_bytes);
    let b = LiquidusField::from_bytes_mod_p_wide(input);
    let small = u32::from_le_bytes(*b_bytes.first_chunk().unwrap());
    black_box(LiquidusField::from_bytes_canonical(a_bytes));
    black_box(a.add(&b));
    black_box(a.sub(&b));
    black_box(a.neg());
    black_box(a.mul(&b));
    black_box(a.square());
    black_box(a.mul_small(small));
    black_box(a.invert());
    let mut batch = [a; 65];
    batch[1] = b;
    batch[63] = LiquidusField::conditional_select(&a, &LiquidusField::ZERO, choice);
    batch[64] = b;
    LiquidusField::batch_invert(&mut batch);
    black_box(batch);
    black_box(LiquidusField::sqrt_ratio_i(&a, &b));
    black_box(a.ct_abs());
    black_box(a.is_negative());
    black_box(a.ct_eq(&b));
    black_box(LiquidusField::conditional_select(&a, &b, choice));
    black_box(a.to_bytes());

    let sa = LiquidusScalar::from_bytes_mod_order(a_bytes);
    let sb = LiquidusScalar::from_bytes_mod_order_wide(input);
    black_box(LiquidusScalar::from_canonical_bytes(a_bytes));
    black_box(sa.add(&sb));
    black_box(sa.sub(&sb));
    black_box(sa.neg());
    black_box(sa.mul(&sb));
    black_box(sa.invert());
    let mut batch = [sa; 65];
    batch[1] = sb;
    batch[63] = LiquidusScalar::conditional_select(&sa, &LiquidusScalar::ZERO, choice);
    batch[64] = LiquidusScalar::conditional_select(&sb, &LiquidusScalar::ZERO, !choice);
    LiquidusScalar::batch_invert(&mut batch);
    black_box(batch);
    black_box(sa.bit(173));
    black_box(sa.ct_eq(&sb));
    black_box(LiquidusScalar::conditional_select(&sa, &sb, choice));
    black_box(sa.to_bytes());

    let point = ExtendedPoint::mul_base(&sa);
    let doubled = black_box(point.double());
    black_box(point.ct_eq(&doubled));
    black_box(ExtendedPoint::conditional_select(&point, &doubled, choice));
    black_box(point.add(&doubled));
    black_box(doubled.mul_scalar(&sa));
    black_box(point.is_torsion_free());
    black_box(ExtendedPoint::map_to_curve_elligator2(&a));
    let compressed = black_box(point.compress());
    let encoded = CompressedPoint::from_slice(b_bytes).unwrap();
    black_box(compressed.ct_eq(&encoded));
    black_box(CompressedPoint::conditional_select(&compressed, &encoded, choice));
    black_box(compressed.decompress());
    black_box(encoded.decompress());

    let sg = SubgroupPoint::from_uniform_bytes(input);
    black_box(SubgroupPoint::hash_to_curve(a_bytes, b"Liquidus416/hash-to-curve"));
    black_box(SubgroupPoint::from_bytes(b_bytes));
    black_box(SubgroupPoint::mul_base(&sa));
    black_box(sg.mul_scalar(&sa));
    black_box(sg.to_bytes());
}

#[unsafe(no_mangle)]
pub extern "C" fn audit(input: &[u8; 104]) {
    let a = input.first_chunk::<52>().unwrap();
    let b = input.last_chunk::<52>().unwrap();
    let choice = Choice::from(a[0] & 1);
    audit_solidus416(input, a, b, choice);
    audit_liquidus416(input, a, b, choice);
}
RUST

cat > "$tmp/driver/main.c" <<'C'
#include <stddef.h>
#include <string.h>
#include <valgrind/memcheck.h>

extern void audit(const unsigned char input[104]);
void rust_eh_personality(void) {}
void ctgrind_taint(void *ptr, size_t len) {
    VALGRIND_MAKE_MEM_UNDEFINED(ptr, len);
}

int main(void) {
    unsigned char input[104];
    for (size_t i = 0; i < sizeof(input); ++i) {
        input[i] = (unsigned char)(17 + 73 * i);
    }
    input[51] &= 0x0f; /* Start with canonical elements and scalars. */
    VALGRIND_MAKE_MEM_UNDEFINED(input, sizeof(input));
    audit(input);

    memset(input, 0xff, sizeof(input));
    VALGRIND_MAKE_MEM_UNDEFINED(input, sizeof(input));
    audit(input);

    memset(input, 0, sizeof(input));
    VALGRIND_MAKE_MEM_UNDEFINED(input, sizeof(input));
    audit(input);
    return 0;
}
C

python3 - "$repo_dir" "$tmp" <<'PY'
import json
from pathlib import Path
import sys

repo_dir = Path(sys.argv[1])
tmp = Path(sys.argv[2])
c416_path = json.dumps(str(repo_dir / "crates" / "solidus416"), ensure_ascii=False).replace("\x7f", r"\u007f")
l416_path = json.dumps(str(repo_dir / "crates" / "liquidus416"), ensure_ascii=False).replace("\x7f", r"\u007f")
(tmp / "Cargo.toml").write_text(f'''\
[package]
name = "ctgrind-audit"
version = "0.0.0"
edition = "2024"

[lib]
path = "audit.rs"
crate-type = ["staticlib"]

[dependencies]
solidus416 = {{ path = {c416_path} }}
liquidus416 = {{ path = {l416_path} }}
subtle = {{ version = "2.6", default-features = false }}

[profile.release]
panic = "abort"
''', encoding="utf-8")

audit_package = '''
[[package]]
name = "ctgrind-audit"
version = "0.0.0"
dependencies = [
 "solidus416",
 "liquidus416",
 "subtle",
]
'''
import re
lock = (repo_dir / "Cargo.lock").read_text(encoding="utf-8")
for excluded in ("solidus416-ifma", "solidus416-asm"):
    lock = lock.replace(f' "{excluded}",\n', "")
    lock = re.sub(
        rf'\n\[\[package\]\]\nname = "{re.escape(excluded)}"\n.*?(?=\n\[\[package\]\]|\Z)',
        "",
        lock,
        flags=re.S,
    )
(tmp / "Cargo.lock").write_text(lock.replace("\nversion = 4\n", "\nversion = 4\n" + audit_package, 1),
                               encoding="utf-8")
PY

host=$(rustc -vV | sed -n 's/^host: //p')
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
cargo build --quiet --locked --release --manifest-path "$tmp/Cargo.toml" \
    --target "$host" --target-dir "$tmp/target" --message-format=json > "$tmp/build.json"
archive=$(python3 - "$tmp/build.json" <<'PY'
import json
import sys

archives = []
with open(sys.argv[1], encoding="utf-8") as output:
    for line in output:
        message = json.loads(line)
        if message["reason"] == "compiler-artifact" and message["target"]["name"] == "ctgrind_audit":
            archives.extend(path for path in message["filenames"] if path.endswith(".a"))
if len(archives) != 1:
    sys.exit(f"Expected one ctgrind_audit static library, found {len(archives)}.")
print(archives[0])
PY
)

"$cc" -g -O2 "$tmp/driver/main.c" "$archive" -o "$tmp/driver/audit"
valgrind --error-exitcode=1 --track-origins=yes "$tmp/driver/audit"

echo "PASS: ctgrind reported 0 Valgrind errors across solidus416 and liquidus416."
