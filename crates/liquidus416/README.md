# liquidus416

`#![no_std]`, `#![forbid(unsafe_code)]` Rust implementation of **Liquidus416**, the embedded complete twisted Edwards curve (`a = -1`, `d = -12918`) defined directly over Solidus416's 414-bit scalar field `F_n` (MSRV 1.89).

Designed for transparent zero-knowledge circuits (Bulletproofs, IPA, Pedersen hashes, Sigma protocols) with a 412-bit prime-order subgroup, `gcd(3, p_L - 1) = 1` for cubic `x^3` Poseidon S-boxes, single-exponentiation `sqrt_ratio_i`, canonical 52-byte encodings, Elligator-2 (`z = 2`), `SHAKE256` `hash_to_curve` (via RFC 9380 `expand_message_xof`), and a prime-order `SubgroupPoint` API alongside full-curve `ExtendedPoint` arithmetic.

The arithmetic core is formally verified in Lean 4 via Charon and Aeneas.

## Links

- Repository: [github.com/aeeravsar/solidus416](https://github.com/aeeravsar/solidus416)
- Design paper: [paper/solidus416.pdf](https://github.com/aeeravsar/solidus416/blob/main/paper/solidus416.pdf)
- Normative specification: [spec/SOLIDUS416.md](https://github.com/aeeravsar/solidus416/blob/main/spec/SOLIDUS416.md)

## License

Dual-licensed under [MIT](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-MIT) or [Apache-2.0](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-APACHE), at your option.
