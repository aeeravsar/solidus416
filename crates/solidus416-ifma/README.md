# solidus416-ifma

Packed 4-lane and 8-lane AVX-512 IFMA+VL field and curve arithmetic backend for **Solidus416**, with a Lean-verified portable fallback (MSRV 1.89).

Provides `Fe4` and `Fe8` field operations, resident 4-lane point arithmetic, internal twisted `a = -1` 4-isogenous basepoint, double-scalar, and multiscalar multiplication, batched Decaf compression/decompression, and 8-way lockstep batch X416 and Edwards operations (`x416_batch8`, `x416_base_batch8`, `mul_base_batch8_bytes`, `mul_scalar_batch8_bytes`). For single-operation dispatch, enable the `ifma` feature on [`solidus416`](https://github.com/aeeravsar/solidus416/tree/main/crates/solidus416).

## Features

- Default (`no_std`): selects AVX-512 IFMA kernels when `+avx512ifma,+avx512vl` are enabled at compile time, and falls back to portable lanes otherwise.
- `std`: enables runtime CPU/OS feature detection (`has_hardware_ifma()`).

## Links

- Repository: [github.com/aeeravsar/solidus416](https://github.com/aeeravsar/solidus416)
- Design paper: [paper/solidus416.pdf](https://github.com/aeeravsar/solidus416/blob/main/paper/solidus416.pdf)
- Normative specification: [spec/SOLIDUS416.md](https://github.com/aeeravsar/solidus416/blob/main/spec/SOLIDUS416.md)

## License

Dual-licensed under [MIT](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-MIT) or [Apache-2.0](https://github.com/aeeravsar/solidus416/blob/main/LICENSE-APACHE), at your option.
