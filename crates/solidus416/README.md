# solidus416

`#![no_std]`, `#![forbid(unsafe_code)]` Rust implementation of the **Solidus416** elliptic-curve suite over the 416-bit Goldilocks prime `p = 2^416 - 2^208 - 1` (52-byte encodings, 206.8-bit classical and 138.0-bit cube-root security).

Provides:
- **X416:** Montgomery ladder Diffie-Hellman with constant-time low-order rejection and bidirectional Elligator-2 (`ell2_encode_stealth`).
- **`SolidusPoint`:** Cofactor-free prime-order Decaf group with canonical 52-byte encodings, RFC 9380 `SHAKE256` hash-to-group, constant-time scalar multiplication, and variable-time multiscalar multiplication.
- **SolSig416:** Prime-order Schnorr signatures with deterministic and hedged signing, context binding, batch verification, and non-interactive half-aggregation.

## Features

- Default (`no_std`, MSRV 1.89): portable safe Rust, formally verified in Lean 4 via Charon and Aeneas.
- `std`: enables standard library support for optional hardware backends.
- `asm` (enables `std`): runtime dispatch to [`solidus416-asm`](https://github.com/aeeravsar/solidus416/tree/main/crates/solidus416-asm) on x86-64 CPUs with BMI2, ADX, and AVX2.
- `ifma` (enables `std`): runtime dispatch to [`solidus416-ifma`](https://github.com/aeeravsar/solidus416/tree/main/crates/solidus416-ifma) on x86-64 CPUs with AVX-512 IFMA and VL.

## Links

- Repository: [github.com/aeeravsar/solidus416](https://github.com/aeeravsar/solidus416)
- Design paper: [paper/solidus416.pdf](https://github.com/aeeravsar/solidus416/blob/main/paper/solidus416.pdf)
- Normative specification: [spec/SOLIDUS416.md](https://github.com/aeeravsar/solidus416/blob/main/spec/SOLIDUS416.md)

## License

Dual-licensed under [MIT](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-MIT) or [Apache-2.0](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-APACHE), at your option.
