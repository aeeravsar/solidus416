# Solidus416 and Liquidus416 Specification

This document specifies a matched pair of SafeCurves-compliant elliptic curves at the 416-bit tier:

- **Solidus416:** defined over the unique 416-bit Goldilocks prime `p = 2^416 - 2^208 - 1`. It provides 206.83-bit classical Pollard rho security and 138.00-bit (rounded) cube-root (`O(n^(1/3))`) security on both the curve and its quadratic twist, with exact 52-byte encodings across Diffie-Hellman (`X416`), prime-order group elements (`Solidus416` via Hamburg's Decaf quotient), and prime-order Schnorr digital signatures with non-interactive half-aggregation (`SolSig416`).
- **Liquidus416:** the companion embedded complete twisted Edwards curve defined directly over Solidus416's 414-bit scalar field `F_n`. It enables native scalar-field elliptic-curve arithmetic inside transparent zero-knowledge circuits (Bulletproofs, IPA, Pedersen hashes, Sigma protocols) with 205.83-bit / 205.33-bit Pollard rho security, 137.33-bit / 137.00-bit cube-root security, cubic `x^3` Poseidon S-boxes, and 52-byte compressed point encodings.

Both curves are rigidly selected by global minimality from `k = 1` with zero free parameters and ship with standalone zero-trust verification certificates containing complete prime factorizations, Atkin-Morain ECPP primality proofs, and Hasse-interval point-count witnesses.

---

## 1. Suite Naming, Wire Sizes, and Domain Tags

- **Main curve and prime-order group:** `Solidus416` (52-byte canonical encodings via the Decaf quotient `2*E_d / E_d[2]`; internal cofactor-4 Edwards curve is `Edwards416`, with no separate `Ed416` wire format)
- **Diffie-Hellman:** `X416` (52-byte keys, 52-byte shared secrets, 52-byte statistically uniform Elligator-2 stealth representatives)
- **Digital signatures:** `SolSig416` (pure prime-order Schnorr over `Solidus416`; 52-byte seeds, 52-byte public keys, 104-byte individual signatures, `52*N + 52`-byte non-interactively half-aggregated signatures for `N` entries)
- **Embedded ZK curve:** `Liquidus416` (52-byte compressed encodings over `F_n`)

All multi-byte field elements, scalars, and length prefixes (unless explicitly noted as RFC 9380 `I2OSP`) are serialized in little-endian byte order. All hashing uses FIPS 202 `SHAKE256`. Protocol hashes use the notation
`H_tag(x, L) = SHAKE256(x || I2OSP(L, 2) || tag || I2OSP(|tag|, 1), L)` from RFC 9380 `expand_message_xof`, with the tag encoded as ASCII. The output length satisfies `0 <= L <= 65535` and each protocol tag is between 1 and 255 bytes. Hash-to-group uses the same framing and RFC 9380 oversize-DST rule.

### Prefix-Free Domain Separation Tags

Every protocol tag is a distinct ASCII string under `"Solidus416/"` or `"Liquidus416/"` with no tag a prefix of another:

- `"Solidus416/hash-to-group"` (default example DST for `SolidusPoint::hash_to_group`)
- `"Solidus416/key"` (`SolSig416` seed expansion)
- `"Solidus416/nonce"` (`SolSig416` deterministic nonce)
- `"Solidus416/hedged-nonce"` (`SolSig416` hedged nonce)
- `"Solidus416/challenge"` (`SolSig416` challenge)
- `"Solidus416/half-agg-transcript"` (`SolSig416` half-aggregation batch commitment)
- `"Solidus416/half-agg-weight"` (`SolSig416` half-aggregation per-entry weight)
- `"Liquidus416/hash-to-curve"` (default example DST for `Liquidus416::SubgroupPoint::hash_to_curve`)

---

## 2. Base Field of Solidus416

The base field prime is:

```text
p = 2^416 - 2^208 - 1 = phi^2 - phi - 1,   where phi = 2^208
```

For `162 <= m <= 223` (324 to 446 bits), `m = 208` is the unique integer such that `2^(2m) - 2^m - 1` is prime.

- Decimal: `169230328010303641331690318856389386196071598838855992136870091178871743226194193992506142233229486675299383870011013888737279`
- Hex (big-endian): `0xfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff`
- Congruence: `p = 7 (mod 8)` (`p = 3 (mod 4)`), so `-1` is non-square and `2` is square.
- Wire alignment: exact 52 bytes (`13 x 32`-bit words). Because `2^416 mod p = 2^208 + 1`, reducing a uniform 52-byte integer modulo `p` has exact total variation distance `2^-208 - (3 * 2^208 + 2) / (2^416 * p) < 2^-208`.

### Hardware and Limb Arithmetic

- **Portable 64-bit (`8 x 52`-bit unsaturated limbs):** `p` splits symmetrically into two `4 x 52`-bit halves at `phi = 2^208`. Using `phi^2 = phi + 1 (mod p)`, Karatsuba multiplication computes `(a_0 + phi*a_1)(b_0 + phi*b_1) = (a_0*b_0 + a_1*b_1) + phi*((a_0 + a_1)(b_0 + b_1) - a_0*b_0)` in 48 `u64 x u64 -> u128` multiplies (30 for squaring) with zero reduction multiplies and 12 bits of carry headroom per limb. Each half-sum product coefficient stays below `2^108`, and because `(a_0 + a_1)(b_0 + b_1) >= a_0*b_0` coefficient by coefficient before carrying, the subtraction never underflows in unsigned `u128`.
- **AVX-512 IFMA (`vpmadd52`):** The `8 x 52`-bit radix matches the 52-bit multiplier width of AVX-512 IFMA natively (8 limbs in one 512-bit ZMM register, symmetric 4 + 4 Karatsuba halves).
- **32-bit and SIMD (`16 x 26`-bit limbs):** Splits into two `8 x 26`-bit halves with 12 bits of accumulator headroom in `u64` (and exact 52-bit integer products in IEEE-754 `f64`).
- **Inverse square root exponent:** `(p - 3)/4 = 2^414 - 2^206 - 1 = (2^207 - 1)*2^207 + (2^206 - 1)`, computed in 413 squarings and 12 multiplications.

### Canonical Field Operations

- `is_negative(e)`: returns true iff `e mod 2 == 1` on canonical `e in [0, p - 1]`.
- `ct_abs(e)`: returns `-e mod p` if `is_negative(e)`, else `e` (always even LSB).
- `sqrt_ratio_m1(u, v)`: returns `(false, 0)` whenever `v == 0`. For `v != 0`, computes `r = ct_abs(u * (u * v)^((p - 3)/4) mod p)`. Returns `(true, r)` if `r^2 * v == u`, `(false, r)` if `r^2 * v == -u` and `u != 0`.

---

## 3. Solidus416 Equations, Rigidity, and Parameters

We define two 4-isogenous curves over `F_p` parameterized by a single positive integer `k`:

1. **Untwisted complete Edwards curve `E_d` (`Edwards416`):**
   `x^2 + y^2 = 1 + d * x^2 * y^2`, with `a = 1`, `d = -k`.
2. **4-isogenous Montgomery curve `E_M`:**
   `v^2 = u^3 + A * u^2 + u`, with `A = 2 - 4d = 4k + 2`, `B = 1`, `a24 = (A - 2)/4 = k`.

### Rigid Selection Rule

Search `k = 1, 2, 3, ...` in strictly increasing order and select the least positive `k` satisfying:

1. `Legendre(d, p) = -1` (complete Edwards addition formulas over all of `E_d(F_p)`).
2. `Legendre(1 - d, p) = -1` (cyclic 4-torsion `Z/4Z` on both `E_d` and `E_M`, and `A^2 - 4 = 16k(k + 1)` non-square).
3. `|E_d(F_p)| = |E_M(F_p)| = 4 * n`, where `n` is prime and `n != p`.
4. `|E'_d(F_p)| = |E'_M(F_p)| = 2(p + 1) - 4n = 4 * n_twist`, where `n_twist` is prime and `n_twist != p` (minimal twist cofactor `h' = 4`, with no extra composite factor).
5. CM discriminant `|D| > 2^100`, where `D = coredisc(t^2 - 4p)` and `t = p + 1 - 4n`.
6. Embedding degrees `ord_n(p) >= (n - 1)/100` and `ord_{n_twist}(p) >= (n_twist - 1)/100`, verified via complete factorizations of `n - 1` and `n_twist - 1`.

Exhaustive search over `1 <= k <= 44,874` proves `k = 44,875` is the unique global minimum.

### Degree-4 Isogeny and Aligned Generators

The degree-4 isogeny `phi: E_d -> E_M` (with cyclic kernel `ker(phi) ~= Z/4Z` over `F_p(sqrt(d))` intersecting `E_d(F_p)` in `E_d(F_p)[2] = {(0, 1), (0, -1)}`) is:

```text
phi(x, y) = (y^2 / x^2,  y * (2 - x^2 - y^2) / x^3)
```

Because `n` is odd, `phi` restricts to a group isomorphism `E_d[n] -> E_M[n]`.

1. **Montgomery generator `G_M = (u_G, v_G)`:** Least integer `u_G >= 2` such that `u_G^3 + A*u_G^2 + u_G` is square in `F_p`, with `v_G = min(v, p - v)` and `n * G_M = O_M`.
2. **Edwards and Solidus416 generator `G_E = (x_G, y_G)`:** The unique point `G_E in E_d[n]` such that `phi(G_E) = G_M`.
3. **Canonical Montgomery 4-torsion point `Q_4`:** `Q_4 = (-1, 2 * SQRT_MINUS_D mod p)` on `E_M`, where `SQRT_MINUS_D = ct_abs(sqrt(-d))` (the unique even square root of `k = 44875` in `F_p`) and `INVSQRT_MINUS_D = SQRT_MINUS_D^(-1) mod p`. `Q_4` satisfies `2 * Q_4 = (0, 0)`, `4 * Q_4 = O_M`, and `Legendre(-1, p) = -1`.

Because `G_E in E_d[n] subset 2*E_d` and `phi(G_E) = G_M`, `SolidusPoint::GENERATOR` equals `G_E` directly with no extra factor of 2 or 4, and `SolidusPoint::GENERATOR.to_montgomery()` equals `u = 2`.

### Proven Solidus416 Parameters

- `k`: `44875` (fits in `u16`)
- `a`: `1`, `d`: `-44875`
- `A`: `179502`, `B`: `1`, `a24`: `44875`
- `curve_cofactor`: `4`, `twist_cofactor`: `4`
- `n` (414-bit prime, `n = 5 mod 8`, `n = 2 mod 3`):
  `42307582002575910332922579714097346549017899709713998034217522710281512856295463049753891817547981643775955664749539200474189`
- `n_twist` (414-bit prime):
  `42307582002575910332922579714097346549017899709713998034217522879154358756801633946499179299066761693873736270255967743894451`
- `trace`: `337745691801012341793490574963037560100195561211012857086840524`
- `cm_discriminant` (415.73 bits):
  `-140712289927767537481999799158577234184878133928496922096217217238442609070880303244528495004042754201454556081817160736588635`
- `embedding_degree`: `n - 1` (index 1, exact maximal)
- `twist_embedding_degree`: `(n_twist - 1) / 2` (index 2)
- Pollard rho security: `206.83` bits (curve and twist)
- Cube-root security: `138.00` bits (curve and twist)
- `G_M`:
  - `u`: `2`
  - `v`: `25685359699069766241084434083748857126748614305269229175569710381365606066103109989425426432529204430190504466062555552918721`
- `Q_4`:
  - `u`: `p - 1`
  - `v`: `71074283436745758815986565330006621314083947636461263408960547753675721551475854645730964493417923042662149793259358808753937`
- `G_E`:
  - `x`: `61314754570423155789937889247955672266443433252959685418472100882523040681155824645141038178307110699797621976173209651024457`
  - `y`: `137754622708935416685578220148198658781890986272605774995697118220113844668173412502733496804441273190228615782550432669368366`
- `G_Solidus` (52 bytes hex):
  `e2be5e01fbdc200196a49978652f7049683af0d149902c3804f048bf79aad1cb54dd901b974ecc43610c65e24f3897633459e211`
- Quotient constants:
  - `MINUS_D`: `44875`
  - `ONE_MINUS_D`: `44876`
  - `ONE_MINUS_TWO_D`: `89751`
  - `SQRT_MINUS_D`: `120152305723524700073838442093198003755077773237658627772915319466273732388835024319118553363323704858980766831635186348745608`
  - `INVSQRT_MINUS_D`: `104361694024175068329179722165012962277607675374727566106548834507239755410158457167218754152056220801569221851847274039651821`

---

## 4. X416 Diffie-Hellman and Bidirectional Elligator-2

### X416 Scalar Multiplication

`X416(scalar_52, u_52)` follows RFC 7748 Section 5 with `a24 = 44875` and basepoint `X416_BASEPOINT_BYTES = [2, 0, ..., 0]` (52 bytes):

1. Clamp `k`: `k[0] &= 0xFC` (clears cofactor 4 on both curve and twist) and `k[51] |= 0x80` (fixes the ladder length at 416 bits).
2. Decode `x1 = u_52 mod p`.
3. Run the 416-step constant-time Montgomery ladder (`t = 415` down to `0`) with `a24 = 44875`.
4. Return `(x2 * z2^(p - 2)) mod p` as 52 little-endian bytes (`0^(-1) = 0`).

`diffie_hellman(secret_52, peer_u_52)` computes `shared = X416(secret_52, peer_u_52)` and rejects the all-zero output `[0; 52]` in constant time. Because both `curve_cofactor = 4` and `twist_cofactor = 4`, every nonzero output comes from a prime-order subgroup (`E[n]` or `E'[n_twist]`), preventing small-subgroup leakage.

### Bidirectional Elligator-2 Stealth Keys

With `p = 3 (mod 4)`, the non-square constant on `E_M: v^2 = u(u^2 + A*u + 1)` is `z = -1`.

- **Decode (`ell2_decode(r)`):** Given `r in F_p`, set `D = (1 - r^2) mod p`. If `D == 0`, return `u = 0`. Otherwise set `u_1 = -A / D mod p`. If `u_1(u_1^2 + A*u_1 + 1)` is square in `F_p`, return `u_1`; else return `u_2 = (-u_1 - A) mod p`.
- **Raw encode (`ell2_encode(u, v_is_neg)`):** For `(u, v) in E_M(F_p)` with `u not in {0, -A}`, compute `(ok, r) = sqrt_ratio_m1(u, u + A)` if `v_is_neg` else `sqrt_ratio_m1(u + A, u)`. If `ok` (probability ~50%), return `ct_abs(r)`; else return none.
- **Cofactor-randomized stealth keypair (`ell2_encode_stealth(secret_52, tweak_byte)`):**
  Points in `E_M[n]` always have `Legendre(u, p) = +1`, and X416 clamping (`k = 4m` with `m in [2^413, 2^414 - 1]`) reaches only half of `E_M[n]`, leaving `-P` outside the clamped image for almost every `P`. To make `r` genuinely statistically uniform over `F_p`:
  1. Clamp `secret_52` per `X416` and compute full affine `P = (u, v) = [k] G_M` on `E_M`.
  2. Extract `coset = tweak_byte & 3`, `sign_bit = (tweak_byte >> 2) & 1`, and `neg_p = (tweak_byte >> 3) & 1` from 4 independent uniform random bits (high bits `4..7` are ignored).
  3. If `neg_p == 1`, replace `P` with `-P = (u, -v mod p)`.
  4. Shift `P' = (u', v') = P + coset * Q_4` on `E_M` (returning none if `P'` is infinity).
  5. Compute `r_abs = ell2_encode(u', is_negative(v'))`; if none, sample a fresh `secret_52` and a fresh `tweak_byte` and retry (never hold `secret_52` fixed while re-rolling `tweak_byte`, or `P` will be biased toward points with more encodable cosets). Because `u' in {0, -A}` is excluded, `r_abs` is always nonzero and even, so `r_abs` and `-r_abs` are strictly disjoint.
  6. Set `r = (-r_abs) mod p` if `sign_bit == 1` else `r_abs`, and serialize `r` as 52 little-endian bytes.

The peer decodes `u' = ell2_decode(r)` and computes `diffie_hellman(sk_bob, u')`. Because `X416` is `u`-only (`u([k]G_M) = u([-k]G_M)`) and clamps `sk_bob` to a multiple of 4, `[4m]((+-P) + coset * Q_4) = [+-(4m)]P` yields the exact same `u`-coordinate shared secret with Alice's original `secret_52`, while `r` is statistically indistinguishable from 52 uniform random bytes (statistical distance `< 2^-205` unconditionally, `~2^-206.14` heuristically).

---

## 5. Solidus416 Prime-Order Group

The prime-order `Solidus416` group instantiates Hamburg's Decaf quotient construction (RFC 9496 Section 5) over `E_d: x^2 + y^2 = 1 - 44875*x^2*y^2`, representing the prime-order quotient `2*E_d / E_d[2]` of order `n` as extended points `(X : Y : Z : T) in 2*E_d`.

- **Generator:** `SolidusPoint::GENERATOR = G_E`.
- **Equality (`ct_eq(P, Q)`):** `X_1 * Y_2 == Y_1 * X_2 (mod p)`.
- **Map to Montgomery (`to_montgomery(P)`):** `u = (Y * X^(p - 2))^2 mod p` (`X = 0` maps to `u = 0`). Because `ker(phi) ∩ E_d(F_p) = E_d(F_p)[2]`, this is invariant across quotient representatives.
- **Compression (`compress`):**
  1. `u_1 = (X + T)(X - T)`
  2. `(_, invsqrt) = sqrt_ratio_m1(1, u_1 * X^2 * ONE_MINUS_D)`
  3. `ratio = ct_abs(invsqrt * u_1 * SQRT_MINUS_D)`
  4. `u_2 = INVSQRT_MINUS_D * ratio * Z - T`
  5. `s = ct_abs(invsqrt * X * u_2 * ONE_MINUS_D)`
  6. Return `s` as 52 little-endian bytes.
- **Decompression (`decompress`):**
  1. Decode canonical `s in [0, p - 1]`; reject if `s >= p` or `is_negative(s)`.
  2. `s_2 = s^2`, `u_1 = 1 + s_2`, `u_2 = u_1^2 + 4 * MINUS_D * s_2`.
  3. `(ok, invsqrt) = sqrt_ratio_m1(1, u_2 * u_1^2)`; reject if `!ok`.
  4. `u_3 = ct_abs(2 * s * invsqrt * u_1 * SQRT_MINUS_D)`.
  5. `x = u_3 * invsqrt * u_2 * INVSQRT_MINUS_D`, `y = (1 - s_2) * invsqrt * u_1`, `t = x * y`.
  6. Output `(x : y : 1 : t)`.
- **Elligator-2 map (`map(t)` for `t in F_p`):**
  1. `r = -t^2 mod p`.
  2. `u_0 = d * (r - 1) mod p`, `u_1 = (u_0 + 1) * (u_0 - r) mod p`.
  3. `(was_square, v) = sqrt_ratio_m1(ONE_MINUS_TWO_D, (r + 1) * u_1)`.
  4. If `was_square`: `v' = v`, `sgn = 1`; else `v' = t * v`, `sgn = -1`.
  5. `s = v' * (r + 1) mod p`.
  6. `w_0 = 2 * ct_abs(s)`, `w_1 = s^2 + 1`, `w_2 = s^2 - 1`, `w_3 = v' * s * (r - 1) * ONE_MINUS_TWO_D + sgn`.
  7. Output `(w_0 * w_3 : w_2 * w_1 : w_1 * w_3 : w_0 * w_2)`.
- **Uniform bytes (`from_uniform_bytes(bytes_104)`):**
  Split 104 uniform bytes into two 52-byte little-endian halves reduced modulo `p` (bias `< 2^-208`), apply `map` to each half, and add the two points.
- **Hash-to-group (`hash_to_group(msg, dst)`):**
  Expand `(msg, dst)` to 104 bytes via RFC 9380 Section 5.3.2 `expand_message_xof` using `SHAKE256` with `OVERSIZE_DST_LEN = 64`:
  1. If `len(dst) > 255`: `dst_prime = SHAKE256("H2C-OVERSIZE-DST-" || dst, 64)`, else `dst_prime = dst`.
  2. `uniform_104 = SHAKE256(msg || I2OSP(104, 2) || dst_prime || I2OSP(len(dst_prime), 1), 104)`.
  3. Return `from_uniform_bytes(uniform_104)`.
  Default example DST: `"Solidus416/hash-to-group"` (callers should pass an application-specific DST).

---

## 6. SolSig416 Signatures and Non-Interactive Half-Aggregation

`SolSig416` is a pure prime-order Schnorr signature scheme operating directly on the `Solidus416` group using `SHAKE256` with RFC 9380 suffix DSTs under `"Solidus416/"` and optional context `ctx` (`len(ctx) <= 255`). Wide scalar reduction uses 104 bytes (`2 * 52`, bias `2^-420.36 < 2^-420` modulo 414-bit `n`). Any non-identity `Solidus416` point `A = [a] G_E` is a valid public key, so threshold, multisignature, adaptor, and additively tweaked key schemes (such as MuSig2, FROST, and hierarchical derivation) verify identically under `verify`, `verify_batch`, and half-aggregation with no cofactor adjustments. Do not reuse the same raw 52-byte secret key across `X416` and `SolSig416`; derive separate subkeys from a master seed with domain separation.

### Individual Signatures

- **Key derivation (`from_seed(sk_52)`):**
  1. `H = H_{"Solidus416/key"}(sk_52, 156)`.
  2. `a = H[0..104] mod n` (abort if `a == 0`).
  3. `prefix = H[104..156]` (52 bytes).
  4. `pk = ([a] G_E).compress()` (52 bytes).
- **Deterministic signing (`sign(sk_52, ctx, msg)`):**
  1. `r = H_{"Solidus416/nonce"}(prefix || pk || len(ctx)_1 || ctx || msg, 104) mod n` (abort if `r == 0`).
  2. `R = ([r] G_E).compress()` (52 bytes).
  3. `c = H_{"Solidus416/challenge"}(R || pk || len(ctx)_1 || ctx || msg, 104) mod n`.
  4. `s = (r + c * a) mod n` (52 little-endian bytes).
  5. Return `R || s` (104 bytes).
- **Hedged signing (`sign_hedged(sk_52, ctx, msg, aux_52)`):**
  Identical to deterministic signing, except step 1 mixes 52 fresh random bytes `aux_52` under a distinct DST:
  `r = H_{"Solidus416/hedged-nonce"}(prefix || aux_52 || pk || len(ctx)_1 || ctx || msg, 104) mod n` (abort if `r == 0`).
  Output format and verification are identical to deterministic signatures.
- **Verification (`verify(pk_52, ctx, msg, sig_104)`):**
  1. Decode `A = CompressedSolidus(pk_52).decompress()`, rejecting non-canonical encodings and rejecting `A == IDENTITY`.
  2. Decode `R = CompressedSolidus(sig_104[0..52]).decompress()`.
  3. Decode `s` from `sig_104[52..104]`, strictly requiring `0 <= s < n`.
  4. Compute `c = H_{"Solidus416/challenge"}(sig_104[0..52] || pk_52 || len(ctx)_1 || ctx || msg, 104) mod n`.
  5. Accept iff `[s] G_E == R + [c] A` in `Solidus416`.
- **Randomized batch verification (`verify_batch`):**
  Given a non-empty list of `(pk_i, ctx_i, msg_i, sig_i)` validated as in steps 1 to 4 and fresh independent random weights `z_i in [1, 2^128)`, check:
  `[(sum z_i * s_i) mod n] G_E == sum [z_i] R_i + sum [(z_i * c_i) mod n] A_i`.
  Because `Solidus416` has cofactor 1, single and batch verification avoid cofactor-induced disagreement, and fresh independent weights in `[1, 2^128)` give statistical forgery probability at most `1/(2^128 - 1)` per batch (independent of discrete-log or cube-root attacks).

### Non-Interactive Half-Aggregation

Any third party can compress a non-empty sequence of `N >= 1` independent `SolSig416` signatures `(pk_i, ctx_i, msg_i, R_i || s_i)` (`i = 0..N - 1`) without signer interaction from `104 * N` bytes down to `52 * N + 52` bytes (`R_0 || ... || R_{N-1} || s_agg`):

1. **Full-batch transcript commitment (`T`, 64 bytes):**
   Require `N >= 1` and `len(ctx_i) <= 255` for every entry. Compute:
   ```text
   T = H_{"Solidus416/half-agg-transcript"}(
         le64(N)
         || for i in 0..N:
              pk_i (52 B) || R_i (52 B) || len(ctx_i)_1 || ctx_i || le64(len(msg_i)) || msg_i,
         64
       )
   ```
   Here `le64(x)` is the 8-byte little-endian encoding of `x`. After the last entry, absorb
   `I2OSP(64, 2) || "Solidus416/half-agg-transcript" || I2OSP(30, 1)` and squeeze 64 bytes.
2. **Deterministic per-entry Fiat-Shamir weights (`z_i`):**
   For each `i in 0..N`:
   `z_i = H_{"Solidus416/half-agg-weight"}(T || le64(i), 104) mod n`.
3. **Aggregation (`aggregate_signatures`):**
   For each `i in 0..N`, strictly decode `s_i in [0, n - 1]` from `sig_i[52..104]`, copy `R_i = sig_i[0..52]`, and accumulate:
   `s_agg = (sum_{i=0}^{N-1} z_i * s_i) mod n` (52 little-endian bytes).
   Aggregation performs zero elliptic-curve operations.
4. **Verification (`verify_half_aggregated`):**
   Given `(pk_i, ctx_i, msg_i)`, commitments `R_0, ..., R_{N-1}`, and `s_agg`:
   - Require `N >= 1`, `len(ctx_i) <= 255`, and canonical `s_agg in [0, n - 1]`.
   - Recompute `T` and each `z_i`.
   - For each `i`, decode `A_i = decompress(pk_i)` (rejecting non-canonical or `A_i == IDENTITY`), decode `R_i = decompress(r_bytes_i)`, and compute the standard individual challenge `c_i = H_{"Solidus416/challenge"}(r_bytes_i || pk_i || len(ctx_i)_1 || ctx_i || msg_i, 104) mod n`.
   - Accept iff `[s_agg] G_E == sum [z_i] R_i + sum [(z_i * c_i) mod n] A_i` in `Solidus416`.

---

## 7. Liquidus416 Embedded Twisted Edwards Curve

`Liquidus416` is defined over the 414-bit scalar field `F_{p_L}` of `Solidus416`, where `p_L = n`.

Because `p_L = 5 (mod 8)` and `p_L = 2 (mod 3)`:
- `-1` is square in `F_{p_L}`, enabling complete `a = -1` twisted Edwards coordinates (8M/7M extended addition, 6 R1CS constraints in affine).
- `2` is non-square in `F_{p_L}`, `SQRT_M1 = ct_abs(2^((p_L - 1)/4) mod p_L)` is the even square root of `-1` (itself non-square), and `SQRT_2_DIV_I = ct_abs(sqrt(2 / SQRT_M1))` is the even square root of `2 / SQRT_M1` (satisfying `SQRT_2_DIV_I^2 * SQRT_M1 = 2 mod p_L`).
- Single-exponentiation constant-time `sqrt_ratio_i(u, v)` computes square roots and ratios with no Tonelli-Shanks loop.
- Because `gcd(3, p_L - 1) = 1` (and `gcd(5, n_L - 1) = 1`), `x -> x^3` is a permutation over `F_{p_L}`, giving algebraic hashes (Poseidon, Poseidon2, Rescue, MiMC) over Solidus416's scalar field the minimum cubic S-box (`alpha = 3`, 2 multiplication constraints per S-box).
- Because `4 * p_L = 2^416 - 2^208 - trace`, `2^416 mod p_L = 2^208 + trace` is 209 bits, so reducing a uniform 52-byte integer modulo `p_L` has statistical bias `2^-207.14 < 2^-207`.

### Curve Equations and Birational Map

1. **Complete twisted Edwards model `E_L`:**
   `-x^2 + y^2 = 1 + d_L * x^2 * y^2`, with `a_L = -1`, `d_L = -k_L`.
2. **Birational Montgomery model `M_L`:**
   `B_L * v^2 = u^3 + A_L * u^2 + u`, with `A_L = -2(1 + k_L)/(k_L - 1) mod p_L`, `B_L = 4/(k_L - 1) mod p_L`, `a24_L = (A_L - 2)/4 mod p_L`.
3. **Birational equivalence:**
   - `M_L -> E_L`: `(u, v) -> (u/v, (u - 1)/(u + 1))`, with `O_M -> (0, 1)` and `(0, 0) -> (0, -1)`.
   - `E_L -> M_L`: `(x, y) -> ((1 + y)/(1 - y), (1 + y)/((1 - y) * x))`, with `(0, 1) -> O_M` and `(0, -1) -> (0, 0)`.

### Rigid Selection Rule

Search `k_L = 1, 2, 3, ...` in strictly increasing order for the least positive `k_L` with `Legendre(-k_L, p_L) = -1`, orders `(h_L * n_L, h'_L * n'_L)` with `{h_L, h'_L} = {4, 8}`, `n_L` and `n'_L` prime and distinct from `p_L`, `|D_L| > 2^100`, and embedding degrees `>= (m - 1)/100`. Exhaustive search from `k_L = 1` proves `k_L = 12,918` is the global minimum, landing on the smaller main-curve cofactor `h_L = 4`.

### Proven Liquidus416 Parameters

- `p_L`: `n` (414-bit prime, `p_L = 5 mod 8`, `p_L = 2 mod 3`)
- `k_L`: `12918` (fits in `u16`)
- `a_L`: `-1`, `d_L`: `-12918`
- `A_L`: `25783485757085822260646167648012256099238902726242052529640035517173962158764255254909238707729171750391292327390909079982410`
- `B_L`: `16524096245490088072276412066085090449778996983471945504577487193107550697531207794844653109818809893384663337358630120491777`
- `a24_L`: `6445871439271455565161541912003064024809725681560513132410008879293490539691063813727309676932292937597823081847727269995602`
- `curve_cofactor`: `4`, `twist_cofactor`: `8`
- `n_L` (412-bit prime, `n_L = 5 mod 8`):
  `10576895500643977583230644928524336637254474927428499508554380652286506645962430691450561702146127910697614965284797643059053`
- `n_twist_L` (411-bit prime):
  `5288447750321988791615322464262168318627237463714249754277190351427124891092650416713192103313931455595181433544985978589021`
- `trace_L`: `101135486272445740283951645008963470000985495803610348628237978`
- `cm_discriminant_L` (413.91 bits):
  `-39750485356684895138242295555139241057120541626672202110039546518196199003097132971162877281508060845111854502380627950092068`
- `embedding_degree_L`: `(n_L - 1) / 4` (index 4)
- `twist_embedding_degree_L`: `(n_twist_L - 1) / 3` (index 3)
- Pollard rho security: `205.83` bits (curve), `205.33` bits (twist)
- Cube-root security: `137.33` bits (curve), `137.00` bits (twist)
- `G_M_L` (least `u >= 2` of prime order `n_L`, with `v_G = min(v, p_L - v)`):
  - `u`: `10`
  - `v`: `7983802889547021710802790593572675214531111469177359028673081980113892799024214706614379956997522354163239584753512393383075`
- `G_E_L`:
  - `x`: `33209701310497554283417789321658714362782912759583074411470177075740996974709896244727828991389850493725329724092368728612544`
  - `y`: `23076862910495951090685043480416734481282490750753089836845921478335370648888434390774850082298899078423248544408839563895013`
- `G_E_L` compressed (52 bytes hex):
  `e5e009d03d6514ed1cb5096cf105a6f39d3d0c381458104628a9a28b2ebae8a28b2ebae8a28b2ebae8a28b2ebae8a28b2ebae822`
- Square-root constants:
  - `SQRT_M1`: `33939811914461095186670670625534370071909751603655119703058004329238073378313269058270227148621331225353076216542206385367080`
  - `SQRT_2_DIV_I`: `8367770088114815146251909088562976477108148106058878331159518381043439477982193991483664668926650418422879448207332815107110`

### Canonical Compressed Encoding (52 Bytes)

Because `p_L` is 414 bits, a compressed `Liquidus416` point fits in exact 52 bytes (`enc_len = 52`):

- Bits `0..413`: canonical `y in [0, p_L - 1]` (little-endian).
- Bit `414`: must be `0`.
- Bit `415` (MSB of byte 51): `x & 1` (parity of canonical `x`).

Decompression computes `x^2 = (y^2 - 1) / (d_L * y^2 + 1) mod p_L` via `sqrt_ratio_i` and rejects any input with `y >= p_L` (which also rejects bit 414 set), non-square radicand, or negative zero (`x == 0` with sign bit `1`). Unlike `Solidus416`, raw decompression returns a full-group point in `E_L(F_{p_L})` of order dividing `4 * n_L`; protocols requiring prime-order points must verify `[n_L]P = O` (as in `SubgroupPoint::from_bytes`) or clear the cofactor (`[4]P`).

### Single-Exponentiation `sqrt_ratio_i` and Exception-Free Hash-to-Curve

- **`sqrt_ratio_i(u, v)`:**
  Returns `(false, 0)` whenever `v == 0`. Otherwise computes `r = (u * v^3) * (u * v^7)^((p_L - 5)/8) mod p_L` and `check = v * r^2 mod p_L`. If `check == -u` or `check == -u * SQRT_M1`, sets `r = r * SQRT_M1 mod p_L`. Returns `(check == u or check == -u, ct_abs(r))`.
- **`map_to_curve_elligator2(r)` (`z = 2`):**
  1. `denom = (1 + 2 * r^2) mod p_L` (provably never zero in `F_{p_L}` because `-1/2` is non-square).
  2. `u_1 = (-A_L / denom) mod p_L`, `g_1 = u_1 * (u_1^2 + A_L * u_1 + 1) mod p_L`.
  3. `(is_sq1, v_raw) = sqrt_ratio_i(g_1, B_L)`.
  4. If `is_sq1`: `u = u_1`, `v = ct_abs(v_raw)`.
     Else: `u = (-u_1 - A_L) mod p_L`, `v = (-ct_abs(v_raw * r * SQRT_2_DIV_I)) mod p_L`.
  5. If `(u, v) == (0, 0)` (which occurs iff `r == 0`, since `-A_L / B_L = (k_L + 1) / 2` is non-square in `F_{p_L}`), return `(0 : -1 : 1 : 0)`. Otherwise return extended Edwards `(u*(u + 1) : v*(u - 1) : v*(u + 1) : u*(u - 1))` (`u + 1` is never zero on `M_L`).
- **`from_uniform_bytes(bytes_104)` and `hash_to_curve(msg, dst)`:**
  Expand `(msg, dst)` to 104 bytes using RFC 9380 `expand_message_xof` (`SHAKE256`, `OVERSIZE_DST_LEN = 64`), with default example DST `"Liquidus416/hash-to-curve"` (callers should pass an application-specific DST). Split into two 52-byte little-endian halves reduced modulo `p_L`, apply `map_to_curve_elligator2` to each half, add the two Edwards points, and clear the cofactor by doubling twice (`[4](P_0 + P_1)`) to land in the prime-order subgroup `E_L[n_L]`.

---

## 8. Independent Verification and Artifacts

All mathematical claims are backed by standalone JSON certificates and deterministic reference vectors under `spec/`:

- [solidus416_cert.json](solidus416_cert.json): SafeCurves certificate for `Solidus416` (8 ECPP proofs, complete factorizations, Hasse witnesses).
- [solidus416_test_vectors.json](solidus416_test_vectors.json): derived constants and deterministic test vectors for field arithmetic, Edwards, Solidus416 group, X416, Elligator-2 stealth keys, and SolSig416 (individual, hedged, batch, and half-aggregated).
- [liquidus416_cert.json](liquidus416_cert.json): SafeCurves certificate for `Liquidus416` (10 ECPP proofs, complete factorizations, Hasse witnesses).
- [liquidus416_test_vectors.json](liquidus416_test_vectors.json): derived constants and deterministic test vectors for `Liquidus416` group operations, compression, `sqrt_ratio_i`, and Elligator-2 hash-to-curve.
