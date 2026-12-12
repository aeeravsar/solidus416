# solidus416-asm

x86-64 BMI2+ADX+AVX2 inline scalar assembly (`core::arch::asm!`, zero `.S` build dependencies) backend for **Solidus416** field arithmetic, X416, Elligator-2, Edwards arithmetic (including internal twisted `a = -1` 4-isogenous prime-order operations), and Decaf encoding (MSRV 1.89).

All hardware operations are gated behind the safe capability token `AsmBackend::detect()`. Most callers should enable the `asm` feature on [`solidus416`](https://github.com/aeeravsar/solidus416/tree/main/crates/solidus416) rather than using this crate directly.

## Features

- Default (`no_std`): compiles for x86-64 targets with `+bmi2,+adx,+avx2` enabled at compile time; returns `None` from `AsmBackend::detect()` otherwise.
- `std`: enables runtime CPU detection for BMI2, ADX, and AVX2 on x86-64.

## Links

- Repository: [github.com/aeeravsar/solidus416](https://github.com/aeeravsar/solidus416)
- Design paper: [paper/solidus416.pdf](https://github.com/aeeravsar/solidus416/blob/main/paper/solidus416.pdf)
- Normative specification: [spec/SOLIDUS416.md](https://github.com/aeeravsar/solidus416/blob/main/spec/SOLIDUS416.md)

## License

Dual-licensed under [MIT](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-MIT) or [Apache-2.0](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-APACHE), at your option.
