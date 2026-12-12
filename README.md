# Solidus416

**Solidus416** is a 416-bit elliptic-curve suite built over the unique 416-bit Goldilocks prime `p = 2^416 - 2^208 - 1`, paired with an embedded twisted Edwards curve **Liquidus416** over Solidus416's 414-bit scalar field. Solidus416 targets 206.8-bit classical Pollard rho security and 138.0-bit cube-root security on both the curve and its twist, fits natively into eight 52-bit limbs (matching AVX-512 IFMA 52-bit multipliers and exact 52-byte wire encodings), and provides X416 Diffie-Hellman with bidirectional Elligator-2, a cofactor-free prime-order Decaf group, and SolSig416 Schnorr signatures with non-interactive half-aggregation. Both curves are rigidly selected from `k = 1` with zero free parameters and ship with SafeCurves ECPP certificates, `#![no_std]` Rust crates, Lean 4 formal proofs, constant-time audits, and reproducible benchmarks.

- Design paper: [Solidus416: A 416-Bit Goldilocks Elliptic-Curve Suite](paper/solidus416.pdf)
- Normative specification: [spec/SOLIDUS416.md](spec/SOLIDUS416.md)

## Workspace Crates

All workspace crates require Rust 1.89 or newer (edition 2024).

- [`solidus416`](crates/solidus416): `#![no_std]`, `#![forbid(unsafe_code)]`. Implements Solidus416 (`a = 1`, `d = -44875`, cofactor 4 on curve and twist, 414-bit prime order `n = 5 mod 8`, `n = 2 mod 3`):
  - **X416:** Montgomery ladder Diffie-Hellman with constant-time all-zero shared secret rejection and bidirectional Elligator-2 (`ell2_encode_stealth` with a 4-bit tweak).
  - **`SolidusPoint`:** Hamburg's Decaf quotient `2*E_d / E_d[2]` with canonical 52-byte encodings, RFC 9380 `SHAKE256` hash-to-group, constant-time basepoint and scalar multiplication, and variable-time multiscalar multiplication.
  - **SolSig416:** Prime-order Schnorr signatures with deterministic and hedged signing, context binding, randomized batch verification, and non-interactive half-aggregation (`104*N` bytes to `52*N + 52` bytes with zero curve operations at the aggregator).
  - Optional `asm` and `ifma` features (enable `std`) add runtime dispatch for x86-64 BMI2+ADX+AVX2 and AVX-512 IFMA+VL. Dispatch prefers `ifma`, then `asm`, then portable Rust (with single-element Decaf and Elligator-2 encode/decode preferring `asm` when both are enabled, while `ell2_encode_stealth` prefers `ifma`).
- [`liquidus416`](crates/liquidus416): `#![no_std]`, `#![forbid(unsafe_code)]`. Implements the embedded complete twisted Edwards curve (`a = -1`, `d = -12918`) over Solidus416's scalar field `F_n` (412-bit prime subgroup, `gcd(3, p_L - 1) = 1` for cubic Poseidon S-boxes), with single-exponentiation `sqrt_ratio_i`, canonical 52-byte encodings, Elligator-2 (`z = 2`), `SHAKE256` `hash_to_curve` (via RFC 9380 `expand_message_xof`), and a prime-order `SubgroupPoint` API.
- [`solidus416-asm`](crates/solidus416-asm): Optional x86-64 BMI2+ADX+AVX2 scalar assembly (`core::arch::asm!`, zero `.S` build dependencies) for Solidus416 field arithmetic, X416, Elligator-2, Edwards arithmetic (with internal twisted `a = -1` 4-isogenous prime-order operations), and Decaf encoding behind a safe capability token (`AsmBackend::detect()`). Supports `std` runtime detection or compile-time `+bmi2,+adx,+avx2` selection without `std`.
- [`solidus416-ifma`](crates/solidus416-ifma): Optional AVX-512 IFMA+VL backend with a Lean-verified portable fallback, resident 4-lane point arithmetic, internal twisted `a = -1` 4-isogenous basepoint, double-scalar, and multiscalar multiplication, batched Decaf codecs, and 8-way lockstep batches. Supports `std` runtime detection (`has_hardware_ifma()`) or compile-time `+avx512ifma,+avx512vl` selection without `std`.

## Usage

### X416 Diffie-Hellman

```rust
use solidus416::{MontgomeryPoint, diffie_hellman, x416_base};

let alice_secret = [0x11u8; 52];
let bob_secret = [0x22u8; 52];

let alice_public = MontgomeryPoint(x416_base(&alice_secret));
let bob_public = MontgomeryPoint(x416_base(&bob_secret));

let alice_shared = diffie_hellman(&alice_secret, &bob_public).unwrap();
let bob_shared = diffie_hellman(&bob_secret, &alice_public).unwrap();
assert_eq!(alice_shared.as_bytes(), bob_shared.as_bytes());
```

### Solidus416 Group and SolSig416

```rust
use solidus416::sig::SigningKey;
use solidus416::{Scalar, SolidusPoint};

let point = SolidusPoint::hash_to_group(b"example", b"my-app/v1");
let scalar = Scalar::from_u64(7);
let encoded = (point * scalar).compress();
assert_eq!(encoded.decompress().unwrap(), point * scalar);

let key = SigningKey::from_bytes(&[0x33u8; 52]).unwrap();
let sig = key.sign(b"hello solidus416").unwrap();
assert!(key.verifying_key().verify(b"hello solidus416", &sig).is_ok());
```

### Liquidus416

```rust
use liquidus416::{Scalar, SubgroupPoint};

let point = SubgroupPoint::mul_base(&Scalar::from_u64(7));
let encoded = point.to_bytes();
let decoded = SubgroupPoint::from_bytes(&encoded).unwrap();
assert_eq!(decoded.to_bytes(), encoded);
```

### API Safety Notes

- Use `solidus416::diffie_hellman` for key agreement with constant-time rejection of all-zero shared secrets from low-order peer keys.
- Use `SolidusPoint` (in `solidus416`) and `SubgroupPoint` (in `liquidus416`) for protocols that expect a prime-order group with canonical encodings.
- Call `vartime_*` helpers (`vartime_double_scalar_mul_basepoint`, `vartime_multiscalar_mul`) only on public scalars and points. For secret scalars, use `mul_base` or `mul_scalar`.
- Signature verification runs in variable time with respect to public inputs. Key derivation and signing run in constant time.
- Do not reuse raw 52-byte secrets across `X416` and `SolSig416`; derive separate subkeys from a master seed with domain separation.

## Benchmarks

Selected single-core medians on a dedicated AMD Ryzen 9 9950X (Zen 5, native builds, 64-byte signature messages; full comparative tables in Section 7.2 of [the paper](paper/solidus416.pdf)):

- `solidus416` (`scalar`, portable safe Rust): X416 DH 110.3 us, basepoint mul 18.3 us, variable-base mul 91.9 us, SolSig416 sign 29.5 us, verify 97.8 us, 32-sig batch verify 55.8 us/sig (3.1x to 7.0x faster than RustCrypto `p384`, `p521`, and `ed448-goldilocks` on signing and verification).
- `solidus416` (`asm`, x86-64 BMI2+ADX+AVX2, no IFMA): X416 keygen 14.2 us, X416 DH 63.7 us, basepoint mul 11.7 us, variable-base mul 60.4 us, Decaf compress/decompress 5.5/5.7 us, SolSig416 sign 18.7 us, verify 66.4 us, 32-sig batch verify 30.1 us/sig (outperforms `libdecaf` C X448/Ed448, `aws-lc` C+asm P-384 and P-521, and OpenSSL across every benchmarked 384-bit-and-above operation).
- `solidus416` (`ifma`, AVX-512 IFMA): X416 keygen 9.8 us, X416 DH 40.7 us, basepoint mul 7.2 us, variable-base mul 38.6 us, SolSig416 sign 15.9 us, verify 48.9 us, 32-sig batch verify 9.8 us/sig, 32-sig half-aggregated verify 12.1 us/sig; 8-way lockstep `solidus416-ifma` reaches 3.6 us/op X416 keygen, 11.1 us/op X416 DH, and 2.7 us/op basepoint mul.
- `liquidus416` (portable safe Rust): subgroup basepoint mul 27.9 us, variable-base mul 152.1 us, compress 17.8 us, hash-to-curve 38.6 us.

The standalone benchmark harness in `benchmarks/` measures portable and native builds of all four crates against `p384`, `p521`, `aws-lc-rs`, `ed448-goldilocks`, `curve25519-dalek` / `ed25519-dalek` / `x25519-dalek`, pinned OpenSSL `3.5.10` LTS, and pinned `libdecaf`. Run `./scripts/reproduce-benchmarks.sh` on x86-64 Linux (pass `--mode native|portable`, `--quick`, `--skip-openssl`, `--skip-libdecaf`, or `--out PATH`) to write `benchmarks_report.json`.

## Verification and Reproducibility

Verification spans three layers, all enforced in [CI](.github/workflows/ci.yml):

- **Curve parameters and SafeCurves certificates:** `scripts/certify_safecurves.py` checks the Atkin-Morain ECPP primality proofs, total curve and twist orders (`|E| = 4n`, `|E_L| = 4n_L`), CM discriminants, and embedding degrees in `spec/*_cert.json`. `scripts/verify_solidus.py` and `scripts/verify_liquidus.py` regenerate `spec/*_test_vectors.json` independently from those certificates.
- **Lean 4 math and Rust MIR proofs:** `Solidus416Math` (zero external Lean dependencies) specifies the curves, FIPS 202 `SHAKE256`, and RFC 9380 `expand_message_xof`, and proves primality of `p`, `n`, and `n_L`. Charon and Aeneas translate Rust MIR for `solidus416`, `liquidus416`, and `solidus416-ifma::portable` into committed `Types.lean` and `Funs.lean` files (checked byte-for-byte fresh in CI against pinned Aeneas `nightly-2026.12.06-7d2dc39`). Hand-written refinement proofs (`Solidus416Core`, `Liquidus416Core`, and `Solidus416IfmaCore`) verify overflow-freedom, panic-freedom, and mathematical equivalence for the portable field, scalar, curve, X416, Decaf, and individual SolSig416 cores (plus batch and half-aggregation algebraic equations) using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with `sorry`, `admit`, `native_decide`, `run_cmd`, and custom axioms rejected.
- **Hardware backends and constant-time audits:** `solidus416-asm`, the specialized `solidus416-ifma/src/avx512/` kernels, and the batch/half-aggregation loop wrappers sit outside the Lean refinement boundary and are verified by differential tests against the Lean-verified portable core (under Intel SDE and dedicated Zen 5 hardware, alongside CI) plus x86-64 release disassembly inspection (`scripts/audit-ct.sh`, checking zero integer divisions, branchless paths, absence of masked memory loads in secret table scans, and `vpmadd52luq`/`vpmadd52huq` emission). Portable `solidus416` and `liquidus416` are additionally checked under Valgrind Memcheck taint analysis (`scripts/audit-ctgrind.sh`).

**Trusted computing base:** Lean 4 kernel, `rustc`/LLVM, Charon/Aeneas and its Rust stdlib models, the external Lean models for `subtle`, `zeroize`, and `Vec4`/`Vec8` 52-bit lane ops, compiler/CPU constant-time lowering and stack/register erasure, differential and disassembly coverage of `solidus416-asm` and `avx512/`, and `certify_safecurves.py` for full curve/twist orders beyond Lean's primality and generator-order checks.

### Reproduce the Paper

1. **Verify SafeCurves ECPP certificates and reference test vectors** (Python 3 with `cypari`):

```sh
uv run --with cypari python3 scripts/certify_safecurves.py --verify spec/solidus416_cert.json
uv run --with cypari python3 scripts/certify_safecurves.py --verify spec/liquidus416_cert.json
uv run --with cypari python3 scripts/verify_solidus.py --input spec/solidus416_cert.json
uv run --with cypari python3 scripts/verify_liquidus.py --input spec/liquidus416_cert.json
```

2. **Re-verify exhaustive parameter rigidity** (`k = 1..44,875` and `k_L = 1..12,918`; downloads PARI `seadata` into `.cache/` on first run):

```sh
./scripts/reproduce-search.sh --reverify-rigidity
```

3. **Run Rust tests, Lean 4 / Aeneas MIR proofs, and constant-time audits** (flags: `--rust`, `--aeneas`, `--ct`, `--ctgrind`, `--skip-ctgrind`, `--require-extraction`):

```sh
./scripts/verify.sh
```

4. **Run the benchmark suite** on x86-64 Linux (writes `benchmarks_report.json`):

```sh
./scripts/reproduce-benchmarks.sh
```

5. **Rebuild the paper PDF** from Markdown and CSS (requires `pandoc` and headless `chromium`):

```sh
./paper/build.sh
```

## Repository Layout

- `paper/` holds the design paper PDF, Markdown and CSS sources, and `build.sh`.
- `spec/` holds [SOLIDUS416.md](spec/SOLIDUS416.md), SafeCurves ECPP certificates, and deterministic test vectors.
- `crates/` holds the four Cargo workspace crates (`solidus416`, `liquidus416`, `solidus416-asm`, `solidus416-ifma`).
- `verification/` holds `math/` (`Solidus416Math`) and `proofs/` (generated `Types.lean`/`Funs.lean`, external models, refinement proofs, and `SoundnessContract.lean` for each extracted crate).
- `benchmarks/` holds the standalone Rust and C benchmark harnesses.
- `scripts/` holds curve search, SafeCurves certification, vector generation, Aeneas extraction, verification, constant-time audits, and benchmark reproduction.

## Security and License

These crates have not yet undergone a third-party cryptographic audit. Constant-time codegen depends on compiler version and CPU target; re-run `./scripts/audit-ct.sh` and `./scripts/audit-ctgrind.sh` when changing toolchains or targets. Report suspected vulnerabilities privately before opening a public issue.

The code, proofs, scripts, and specification in this repository are dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option. The paper in `paper/` is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (Copyright (c) 2026 Ahmet Eren Eravşar).
