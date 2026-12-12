<header class="paper-header">
  <h1>Solidus416:<br/>A 416-Bit Goldilocks Elliptic-Curve Suite</h1>
  <div class="authors">Ahmet Eren Eravşar</div>
  <div class="date">December 12, 2026</div>
</header>

<section class="abstract">
  <div class="abstract-title">Abstract</div>
  <p>
    Systems moving beyond 256-bit elliptic curves typically turn to NIST P-384, NIST P-521, Curve41417, or Mike Hamburg's Ed448-Goldilocks. Building on Ed448-Goldilocks's golden-ratio Solinas prime family, this paper introduces <strong>Solidus416</strong>, a uniform 52-byte elliptic-curve suite over $p = 2^{416} - 2^{208} - 1$, the unique prime of that form between 384 and 448 bits. The prime gives $8 \times 52$-bit Goldilocks Karatsuba arithmetic aligned natively with 52-bit hardware vector multipliers, and the first SafeCurves-rigid curve over $\mathbb{F}_p$ achieves 206.8 bits of Pollard rho security and 138.0 bits under an $O(n^{1/3})$ cube-root cost model. Over this curve, the suite specifies X416 key exchange and a single cofactor-free Decaf group for signatures with zero-curve-operation half-aggregation. The same rigid curve search yields a scalar prime with $n \equiv 5 \pmod{24}$, enabling both the complete $a = -1$ embedded twisted Edwards curve <strong>Liquidus416</strong> and cubic $x^3$ algebraic hash S-boxes for zero-knowledge circuits.
  </p>
</section>

## 1. Introduction

Since Curve25519<sup class="cite">2</sup> and complete Edwards addition laws became standard, 256-bit elliptic curves have carried most deployed public-key cryptography, offering fast constant-time arithmetic and roughly 126 bits of security against generic $O(n^{1/2})$ Pollard rho attacks. Even as standards transition toward post-quantum algorithms, many deployed privacy and multi-party protocols (such as confidential transactions, zero-knowledge range and membership proofs, threshold signatures, and blind or linkable signatures) still depend on homomorphic discrete-logarithm groups where practical drop-in post-quantum replacements do not yet exist.

At the same time, classical security floors have moved past 256 bits. Institutional suites no longer treat 256-bit curves as a long-term baseline: NSA CNSA 1.0 retired P-256 in favor of 384-bit curves, and CNSA 2.0 retains that 384-bit classical floor during the post-quantum transition. Parameter selection also increasingly budgets not only against generic $O(n^{1/2})$ Pollard rho attacks <span style="white-space:nowrap">($\log_2(\sqrt{\pi n / 4})$</span> bits) but also against an $O(n^{1/3})$ cube-root cost model <span style="white-space:nowrap">($\frac{1}{3}\log_2 n$</span> bits). Under a cube-root model, 256-bit curves such as Curve25519 and secp256k1 drop to roughly 84 to 85 bits, NIST P-384 sits right on the 128-bit edge with zero cushion, and any cofactor-4 Edwards curve over a 384-bit prime falls below 128 bits (around 127.3 bits). Stepping slightly past 384 bits restores a clear margin under both models without jumping to a 521-bit curve like NIST P-521.

The main curves already deployed or specified above 256 bits each carry distinct trade-offs. NIST P-384 and P-521 provide prime-order groups and wide standards and library support, yet their curve constants come from seeded SHA-1 hashes rather than SafeCurves minimal-constant searches,<sup class="cite">5</sup> their short-Weierstrass form requires 12 field multiplications for complete addition<sup class="cite">20</sup> (versus 8M full and 7M mixed on twisted Edwards curves<sup class="cite">14</sup>), and they lack a fast $x$-only Montgomery ladder. NIST P-521 additionally stretches every field coordinate to 66 bytes (67 bytes compressed) and carries a quadratic twist with cofactor $1.55 \times 10^{18}$. Curve41417,<sup class="cite">3</sup> over $p = 2^{414} - 17$, is a SafeCurves-verified 52-byte Edwards curve, but its cofactor of 8 trims its prime subgroup order to 411 bits, its Crandall prime leaves two spare top bits and requires a constant multiplication during reduction, and its 2014 design predates Decaf-only prime-order groups and embedded zero-knowledge companions.

Ed448-Goldilocks,<sup class="cite">13</sup> over $p = 2^{448} - 2^{224} - 1$, introduced golden-ratio Karatsuba arithmetic and directly inspired this work. Its design is remarkably clean, yet the sequence in which its standards were finalized left a few practical splits: Ed448 was standardized in RFC 8032<sup class="cite">16</sup> six years before Decaf448 reached RFC 9496,<sup class="cite">7</sup> leaving ecosystems with both 56-byte X448/Decaf448 and 57-byte cofactor-4 Ed448 encodings; its natural $8 \times 56$-bit radix predates 52-bit hardware vector multipliers; and its scalar prime ($q_{448} \equiv 3 \pmod 8$, $q_{448} \equiv 1 \pmod 3$) prevents both a complete $a = -1$ embedded twisted Edwards curve and cubic $x^3$ algebraic hash S-boxes.

Starting from the same golden-ratio prime family without legacy wire formats to preserve leads directly to $p = 2^{416} - 2^{208} - 1$. The rest of this paper develops the suite from the ground up: field arithmetic (Section 2), rigid curve selection and the Decaf prime-order group (Section 3), 52-byte key exchange and signature protocols (Section 4), the embedded curve **Liquidus416** and cubic algebraic hashes (Section 5), trade-offs and comparisons (Section 6), and implementation, verification, and benchmarks (Section 7), with complete parameters and specifications in Appendices A and B.

## 2. The Field $p = 2^{416} - 2^{208} - 1$

Fast elliptic-curve implementations typically choose primes with sparse binary structure so modular reduction avoids general division: word-aligned Solinas primes (such as NIST P-384), pseudo-Mersenne or Crandall primes <span style="white-space:nowrap">($2^k - c$,</span> such as Curve25519, Curve41417, and NIST P-521), or Hamburg's golden-ratio Solinas primes.<sup class="cite">13</sup> Word-aligned Solinas primes tie reduction to fixed 32- or 64-bit word boundaries, while Crandall primes multiply every top-limb overflow by $c$ (except rare Mersenne primes such as $2^{521} - 1$) and offer no algebraic split that folds reduction into Karatsuba multiplication.

Golden-ratio Solinas primes of the form
$$p = 2^{2m} - 2^m - 1 = \varphi^2 - \varphi - 1, \qquad \varphi = 2^m$$
avoid both limitations: because $\varphi^2 \equiv \varphi + 1 \pmod p$, modular reduction merges directly into Karatsuba multiplication with zero reduction multiplications across any limb width dividing $m$. Across the cryptographic range from 200 to 600 bits, only six exponents produce a prime: $m \in \{108, 161, 208, 224, 225, 240\}$, corresponding to 216, 322, 416, 448, 450, and 480 bits. Between 384 bits and Ed448-Goldilocks's 448 bits, there is exactly one:
$$p = 2^{416} - 2^{208} - 1 \qquad (m = 208).$$

### 2.1 Arithmetic Across 64-Bit, SIMD, and 32-Bit Targets

Writing two field elements as $a = a_0 + \varphi a_1$ and $b = b_0 + \varphi b_1$, the identity $\varphi^2 \equiv \varphi + 1 \pmod p$ combines Karatsuba multiplication and modular reduction into a single formula:

<div class="eq-row"><div class="eq-body">$$(a_0 + \varphi a_1)(b_0 + \varphi b_1) \equiv (a_0 b_0 + a_1 b_1) + \varphi\big((a_0 + a_1)(b_0 + b_1) - a_0 b_0\big) \pmod p.$$</div><div class="eq-num">(1)</div></div>

For non-negative limbs, $(a_0 + a_1)(b_0 + b_1) \ge a_0 b_0$ holds termwise, so scalar Karatsuba subtraction never underflows in unsigned arithmetic.

The factorization $208 = 4 \times 52 = 8 \times 26 = 16 \times 13$ aligns cleanly across hardware word widths. On portable 64-bit CPUs, $p$ splits into eight 52-bit limbs ($4 + 4$) with 12 bits of headroom per limb, requiring 48 word multiplications per field product (30 for squaring) and zero reduction multiplications.

That same $8 \times 52$-bit layout matches x86-64 vector multiply-accumulate hardware (AVX-512 IFMA and AVX-IFMA), which multiplies 52-bit unsigned integers across four- or eight-lane 64-bit vectors and accumulates the low and high 52-bit halves of each product directly in 64-bit lanes. Portable 64-bit code and IFMA vector code therefore share one limb width with zero radix conversion, and vector multiplication and squaring stay inside 64-bit SIMD lanes without 128-bit arithmetic. By comparison, Curve448's $8 \times 56$-bit limbs spill into nine 50-bit limbs on IFMA hardware (breaking the symmetric Goldilocks split, or requiring ten 45-bit limbs to preserve it). At the curve layer, four-lane vectors run four independent field operations of a single point addition or doubling in parallel, while eight-lane vectors execute eight scalar multiplications in lockstep.

On 32-bit platforms, ARM NEON, and WebAssembly, $p$ splits symmetrically into sixteen 26-bit limbs ($8 + 8$), leaving 7 bits of headroom across the Karatsuba middle sums in 64-bit accumulators.

### 2.2 Wire Width, Modular Bias, and Inverse Square Roots

At 416 bits, a field element occupies 52 bytes ($13 \times 32$-bit words) with zero spare padding bits. Since $2^{416} - p = 2^{208} + 1$, reducing a uniform 52-byte integer modulo $p$ introduces statistical bias below $2^{-208}$.

Finally, $p \equiv 7 \pmod 8$, so $-1$ is non-square, $2$ is square, and combined inversion and square roots (`invsqrt`) reduce to a single exponentiation by $(p - 3)/4$. Because the binary expansion of $(p - 3)/4$ consists almost entirely of two long runs of ones, its addition chain takes 413 squarings and 12 multiplications, saving 32 squarings compared with Curve448 ($445S + 12M$). Since Decaf compression, decompression, and Elligator-2 hashing are all dominated by `invsqrt`, that saving lowers latency at every wire boundary.

## 3. Solidus416: Rigid Curve Selection and Prime-Order Group

With $p$ fixed uniquely, curve selection follows SafeCurves<sup class="cite">5</sup> directly. Over $\mathbb{F}_p$, we parameterize an untwisted Edwards curve and its 4-isogenous Montgomery curve by a single positive integer $k$:

<div class="eq-row"><div class="eq-body">$$E_d : x^2 + y^2 = 1 + d x^2 y^2 \quad (a = 1,\; d = -k), \qquad E_M : v^2 = u^3 + (4k + 2) u^2 + u \quad (a_{24} = (A - 2)/4 = k).$$</div><div class="eq-num">(2)</div></div>

We test $k = 1, 2, 3, \dots$ in ascending order for the first curve satisfying every SafeCurves requirement: complete Edwards addition ($\left(\frac{d}{p}\right) = -1$), cyclic 4-torsion ($\left(\frac{1-d}{p}\right) = -1$), minimal symmetric cofactors $(4, 4)$ with prime $n$ and $n_{\mathrm{twist}}$, fundamental complex-multiplication discriminant $|D| > 2^{100}$, and embedding degrees at least $(n - 1)/100$ on both the curve and its twist. The search stops at **$k = 44{,}875$**, which we name **Solidus416**, recalling both its golden-ratio Solinas prime and the *solidus*, the gold coin whose standard held unchanged for centuries.

### 3.1 Algebraic Structure and Zero-Shift Generator Alignment

With minimal cofactor 4, Solidus416 has a 414-bit prime subgroup order $n$, giving 206.8 bits of Pollard rho security and 138.0 bits under an $O(n^{1/3})$ cube-root model on both the curve and its twist. The Montgomery ladder constant $a_{24} = 44{,}875$ fits in 16 bits, and the main subgroup reaches the maximal embedding degree $\mathrm{ord}_n(p) = n - 1$ ($p$ is a primitive root modulo $n$).

The 4-isogeny

<div class="eq-row"><div class="eq-body">$$\phi(x, y) = \left(\frac{y^2}{x^2},\; \frac{y(2 - x^2 - y^2)}{x^3}\right)$$</div><div class="eq-num">(3)</div></div>

maps $E_d$ onto $E_M$ with rational kernel $E_d(\mathbb{F}_p)[2] = \{(0, 1), (0, -1)\}$. Because $\gcd(4, n) = 1$, $\phi$ restricts to an isomorphism $E_d(\mathbb{F}_p)[n] \xrightarrow{\sim} E_M(\mathbb{F}_p)[n]$. On $E_M$, the least non-trivial integer coordinate $u = 2$ already lies in $E_M(\mathbb{F}_p)[n]$. Choosing $G_M = (2, v_G)$ with $v_G = \min(v, p - v)$ and setting $G_E \in E_d(\mathbb{F}_p)[n]$ to its unique prime-order preimage aligns the two generators directly: any Solidus416 public key $[a]G$ maps to its X416 coordinate $u([a]G_M)$ with no factor-of-2 or factor-of-4 scaling.

Because $p \equiv 7 \pmod 8$ has $-1$ non-square, the full order-$4n$ curve is unconditionally complete only in untwisted form $E_{1, -44875}$. For point arithmetic inside the prime-order group, implementations can either stay on $E_{1, -44875}$ in extended coordinates <span style="white-space:nowrap">$(X, Y, Z, T)$</span> or map internally to the 4-isogenous twisted curve $E_{-1, -44876}$ (following Hamburg's twisted-isogeny Decaf construction<sup class="cite">11,12</sup>) for 8M full and 7M mixed twisted Edwards addition<sup class="cite">14</sup> with the exact same wire encoding.

### 3.2 A Cofactor-Free Prime-Order Group

Many real-world bugs in Curve25519 and Curve448 deployments have stemmed from cofactors rather than curve arithmetic. Because Ed25519 and Ed448 were standardized in RFC 8032<sup class="cite">16</sup> years before ristretto255 and decaf448 reached RFC 9496,<sup class="cite">7</sup> ecosystems had to maintain cofactor-$h$ signature formats alongside prime-order groups. In cofactor-$h$ EdDSA, for example, strict single verification checks $[s]B = R + [c]A$ while cofactored batch verification checks $[h s]B = [h]R + [h c]A$: an adversarial signature carrying a low-order torsion component in $R$ or $A$ can pass batch verification on one node while failing strict verification on another. Similar cofactor subtleties affect VRF uniqueness, ring-signature key images, and multi-party blinding.

Solidus416 avoids that split by defining no cofactor-4 signature format at all. It exposes Hamburg's Decaf quotient<sup class="cite">7,12</sup> $\mathbb{G} = 2E_d(\mathbb{F}_p) / E_d(\mathbb{F}_p)[2]$ directly as the sole **Solidus416** group, with canonical 52-byte encodings and RFC 9380 hash-to-group<sup class="cite">8</sup> (Appendices A and B). With low-order torsion excluded from $\mathbb{G}$, cofactor disagreement between single and batched verification is eliminated.

## 4. Protocols Over 52-Byte Encodings

With prime order and canonical 52-byte encodings established at the group layer, the protocol layer stays compact and uniform. Normative algorithms, byte framing, domain-separation tags, and check vectors are collected in Appendix B.

### 4.1 X416 and 4-Bit Clamped Elligator-2

**X416** applies the RFC 7748 Montgomery ladder<sup class="cite">18</sup> to $E_M$ ($a_{24} = 44{,}875$, basepoint $u = 2$) with 52-byte scalar clamping <span style="white-space:nowrap">($k = 4m$,</span> $m \in [2^{413}, 2^{414} - 1]$), rejecting an all-zero shared secret in constant time against low-order peer keys.

Censorship-resistant transports pair X416 with Elligator-2<sup class="cite">4</sup> ($z = -1$) so ephemeral public keys are indistinguishable from 52 uniform random bytes. Following Vaillant's Elligator specification,<sup class="cite">21</sup> encoding a clamped key uses a 4-bit uniform random tweak: a 2-bit torsion coset $[c]Q_4$ (for a generator $Q_4$ of $E_M(\mathbb{F}_p)[4]$), a representative sign bit, and a fourth bit conditionally negating $P \mapsto -P$, retrying with a fresh secret and tweak on the $\approx 50\%$ encoding failures. That fourth bit is essential under clamping: because $m \in [2^{413}, 2^{414} - 1]$ covers only the upper half of $\mathbb{Z}/n\mathbb{Z}$ and Elligator-2 maps $+P$ and $-P$ to distinct representatives $r$ and $1/r$, omitting negation leaves roughly half of $\mathbb{F}_p$ unreachable. Negating $P$ leaves $u([k]G_M)$ unchanged while covering both halves of $\mathbb{Z}/n\mathbb{Z}$ up to a tiny boundary region of width $O(2^{206})$, yielding an unconditional total variation distance $\mathrm{TVD} < 2^{-205}$ against uniform 52-byte strings (proved in Appendix B).

### 4.2 SolSig416 Signatures and Half-Aggregation

**SolSig416** defines prime-order Schnorr signatures over $\mathbb{G}$ with 52-byte public keys, 104-byte signatures $(R, s)$, and SHAKE256 wide scalar reduction (104 little-endian bytes reduced modulo $n$, bias $< 2^{-420}$). Alongside deterministic signing, SolSig416 includes a hedged mode that mixes 52 fresh random bytes into the nonce under a separate domain tag, protecting long-lived keys against fault-injection attacks on deterministic nonces<sup class="cite">1</sup> while degrading cleanly to deterministic security if the random source fails.

Because $\mathbb{G}$ has cofactor 1, randomized batch verification with fresh secret 128-bit verifier weights eliminates cofactor disagreement altogether, leaving only the standard $1/(2^{128} - 1)$ statistical batching error. Following Chalkias et al.,<sup class="cite">6</sup> an untrusted aggregator can also compress $N$ independent signatures from $104N$ bytes down to $52N + 52$ bytes $(R_0, \dots, R_{N-1}, s_{\mathrm{agg}})$ by hashing the ordered batch to derive scalar weights $z_i$ and computing only the scalar inner product

<div class="eq-row"><div class="eq-body">$$s_{\mathrm{agg}} = \sum_{i=0}^{N-1} z_i s_i \bmod n.$$</div><div class="eq-num">(4)</div></div>

Aggregation requires **zero elliptic-curve operations** at the aggregator; the verifier checks the entire aggregate in a single multi-scalar multiplication,

<div class="eq-row"><div class="eq-body">$$[s_{\mathrm{agg}}]G = \sum_{i=0}^{N-1} [z_i]R_i + \sum_{i=0}^{N-1} [(z_i c_i) \bmod n]A_i.$$</div><div class="eq-num">(5)</div></div>

Because SolSig416 uses plain prime-order Schnorr equations, multi-signatures (MuSig2<sup class="cite">19</sup>), threshold signatures (FROST<sup class="cite">17</sup>), and adaptor signatures instantiate directly over $\mathbb{G}$ and remain compatible with both batch verification and half-aggregation.

## 5. Scalar-Field Properties, Liquidus416, and Zero-Knowledge Systems

Once $p$ and $k = 44{,}875$ are fixed, Solidus416's scalar field brings an unexpected bonus.

In discrete-logarithm zero-knowledge proof systems instantiated over Solidus416 (such as Bulletproofs and inner-product arguments), the arithmetic circuit operates over the scalar field $\mathbb{F}_n$. Just as Zcash Sapling introduced Jubjub over BLS12-381's scalar field,<sup class="cite">15</sup> circuits over $\mathbb{F}_n$ gain native efficiency from two arithmetic properties: a fast complete $a = -1$ embedded twisted Edwards curve over $\mathbb{F}_n$ (where $n \equiv 1 \pmod 4$ makes $-1$ square, and $n \equiv 5 \pmod 8$ also makes $2$ non-square for single-exponentiation square roots), and a low-degree power permutation $x \mapsto x^\alpha$ for algebraic hashes such as Poseidon<sup class="cite">9</sup> (where cubic $\alpha = 3$ requires $n \equiv 2 \pmod 3$). Table 1 compares the scalar-prime residues modulo 8 and modulo 3 across deployed curves.

<table class="booktabs">
  <thead>
    <tr>
      <th>Curve</th>
      <th>Scalar prime $n \bmod 8$</th>
      <th>Scalar prime $n \bmod 3$</th>
      <th>Complete $a = -1$ twin</th>
      <th>Minimal Poseidon S-box</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td>Curve25519</td>
      <td class="num">$5$</td>
      <td class="num">$1$</td>
      <td>Yes</td>
      <td>$x^5$ (3 mul)</td>
    </tr>
    <tr>
      <td>NIST P-384</td>
      <td class="num">$3$</td>
      <td class="num">$1$</td>
      <td>No ($-1$ non-square)</td>
      <td>$x^5$ (3 mul)</td>
    </tr>
    <tr>
      <td>Curve41417</td>
      <td class="num">$1$</td>
      <td class="num">$1$</td>
      <td>Yes (Tonelli-Shanks)</td>
      <td>$x^5$ (3 mul)</td>
    </tr>
    <tr>
      <td>Curve448</td>
      <td class="num">$3$</td>
      <td class="num">$1$</td>
      <td>No ($-1$ non-square)</td>
      <td>$x^5$ (3 mul)</td>
    </tr>
    <tr>
      <td>NIST P-521</td>
      <td class="num">$1$</td>
      <td class="num">$2$</td>
      <td>Yes (Tonelli-Shanks)</td>
      <td>$x^3$ (2 mul)</td>
    </tr>
    <tr>
      <td><strong>Solidus416</strong></td>
      <td class="num"><strong>$5$</strong></td>
      <td class="num"><strong>$2$</strong></td>
      <td><strong>Yes: Liquidus416 ($k_L = 12{,}918$)</strong></td>
      <td><strong>$x^3$ (2 mul)</strong></td>
    </tr>
  </tbody>
</table>
<div class="table-caption"><strong>Table 1.</strong> Residue classes of scalar primes modulo 8 and modulo 3 and their consequences for embedded curves and power-map zero-knowledge hashes.</div>

The first SafeCurves constant $k = 44{,}875$ landed directly on $n \equiv 5 \pmod{24}$ (both $n \equiv 5 \pmod 8$ and $n \equiv 2 \pmod 3$). No other curve in Table 1 satisfies both congruences at once: NIST P-521 admits cubic S-boxes, but over a 521-bit curve whose scalar prime $n \equiv 1 \pmod 8$ lacks the single-exponentiation $5 \pmod 8$ square-root shortcut. Moreover, because $p = 2^{416} - 2^{208} - 1$, the top 207 bits of $p_L = n = 2^{414} - \Delta_n$ are all ones ($\Delta_n < 2^{207}$), so modular reduction in both Solidus416 scalar arithmetic and Liquidus416 base-field arithmetic folds an 828-bit product using only a half-width 207-bit constant.

### 5.1 Liquidus416

Because $p_L = n \equiv 5 \pmod 8$, $-1$ is square and $2$ is non-square in $\mathbb{F}_{p_L}$. Searching $k_L = 1, 2, 3, \dots$ for the first complete twisted Edwards curve $E_L : -x^2 + y^2 = 1 - k_L x^2 y^2$ meeting all SafeCurves criteria with minimal cofactors $\{4, 8\}$ stops at the 14-bit constant **$k_L = 12{,}918$**. We name this embedded companion **Liquidus416**, after the *liquidus* phase boundary paired with the *solidus* in metallurgy.

Liquidus416 has main cofactor 4, twist cofactor 8, and a 412-bit prime subgroup order $n_L$, providing 205.8 bits of Pollard rho security and 137.3 bits under a cube-root model. Inside an arithmetic circuit, complete affine addition takes 6 R1CS multiplications and complete affine doubling takes 5. Outside the circuit (during prover witness generation and verification), its $a_L = -1$ form provides Hisil-Wong-Carter-Dawson 8M full and 7M mixed extended addition,<sup class="cite">14</sup> while $p_L \equiv 5 \pmod 8$ gives single-exponentiation `sqrt_ratio_i` via $(p_L - 5)/8$ and constant-time Elligator-2 hashing with $z = 2$. Points compress into 52 bytes; full decoding, subgroup validation, and hash-to-curve rules are specified in Appendix A.

### 5.2 Cubic Algebraic Hashes

Because $p_L \equiv 2 \pmod 3$ (and likewise $p \equiv 2 \pmod 3$), $\gcd(3, p_L - 1) = 1$, making $x \mapsto x^3$ a permutation over both fields of Solidus416. Power-map hash designs such as Poseidon<sup class="cite">9</sup> and Poseidon2<sup class="cite">10</sup> therefore admit the minimal cubic S-box $\alpha = 3$ (2 multiplications per S-box) rather than $\alpha = 5$ (3 multiplications) on Curve25519, NIST P-384, Curve41417, and Curve448.

Cutting each S-box from 3 multiplications to 2 reduces every full round by a third. Under standard 128-bit Poseidon round counts ($R_F = 8$, $R_P = 84$ for $x^3$ versus $R_P = 56$ for $x^5$), cubic S-boxes reduce total S-box R1CS multiplications from 240 to 216 at width $t = 3$ (10% savings for 2-to-1 hashing) and from 384 to 312 at width $t = 9$ (19% savings for 8-ary Merkle compression). Each $\mathbb{F}_n$ element additionally packs 51 raw bytes rather than 31 on a 256-bit curve, reducing absorbs for wide transcripts.

Together, the outer and inner layers align cleanly for transparent discrete-logarithm proof systems: Solidus416 provides a torsion-free group for commitments, signatures, and inner-product arguments, while Liquidus416 and cubic-S-box hashes run natively over $\mathbb{F}_n$.

## 6. Trade-offs and Comparison

The Solidus416 suite comes with clear architectural boundaries. First, because $p$ and $k$ were selected rigidly rather than searched for FFT-friendly roots of unity, $\nu_2(p_L - 1) = 2$, which pairs naturally with inner-product arguments and Bulletproofs/Bulletproofs+ rather than radix-2 FFT SNARKs over $\mathbb{F}_{p_L}$. Second, Liquidus416 is a one-level embedded companion like Jubjub rather than a recursive 2-cycle <span style="white-space:nowrap">($n_L \ne p$).</span> Third, 52-byte elements are 20 bytes wider than Curve25519 (while remaining 4 to 5 bytes narrower than Curve448 and 14 to 15 bytes narrower than NIST P-521).

<table class="booktabs">
  <thead>
    <tr>
      <th>Intrinsic Property</th>
      <th>Curve25519</th>
      <th>NIST P-384</th>
      <th>Curve41417</th>
      <th>Curve448</th>
      <th>NIST P-521</th>
      <th>Solidus416</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td><strong>Field prime</strong></td>
      <td>$2^{255}-19$</td>
      <td>Solinas 384</td>
      <td>$2^{414}-17$</td>
      <td>$2^{448}-2^{224}-1$</td>
      <td>$2^{521}-1$</td>
      <td><strong>$2^{416}-2^{208}-1$</strong></td>
    </tr>
    <tr>
      <td><strong>SafeCurves rigid</strong></td>
      <td>Yes</td>
      <td>No</td>
      <td>Yes</td>
      <td>Yes</td>
      <td>No</td>
      <td><strong>Yes</strong> (first $k$, $k_L$)</td>
    </tr>
    <tr>
      <td><strong>Wire encoding</strong></td>
      <td class="num">32 B</td>
      <td class="num">48 B / 49 B comp.</td>
      <td class="num">52 B (2 spare)</td>
      <td class="num">56 B (Ed: 57 B)</td>
      <td class="num">66 B / 67 B comp.</td>
      <td class="num"><strong>52 B (exact)</strong></td>
    </tr>
    <tr>
      <td><strong>Pollard rho (bits)</strong></td>
      <td class="num">125.8</td>
      <td class="num">191.8</td>
      <td class="num">205.3</td>
      <td class="num">222.8</td>
      <td class="num">260.3</td>
      <td class="num"><strong>206.8</strong> (L: 205.8)</td>
    </tr>
    <tr>
      <td><strong>Cube-root $\frac{1}{3}\log_2 n$</strong></td>
      <td class="num">84.0</td>
      <td class="num">128.0</td>
      <td class="num">137.0</td>
      <td class="num">148.7</td>
      <td class="num">173.7</td>
      <td class="num"><strong>138.0</strong> (L: 137.3)</td>
    </tr>
    <tr>
      <td><strong>Cofactor (curve, twist)</strong></td>
      <td class="num">(8, 4)</td>
      <td class="num">(1, 1)</td>
      <td class="num">(8, 8)</td>
      <td class="num">(4, 4)</td>
      <td class="num">(1, $1.55 \times 10^{18}$)</td>
      <td class="num"><strong>(4, 4)</strong> (L: (4, 8))</td>
    </tr>
    <tr>
      <td><strong>Edwards complete law</strong></td>
      <td>Yes ($a=-1$)</td>
      <td>No (12M SW)</td>
      <td>Yes ($a=1$)</td>
      <td>Yes ($a=1$)</td>
      <td>No (12M SW)</td>
      <td><strong>Yes</strong> ($a=1$; L: $a=-1$)</td>
    </tr>
    <tr>
      <td><strong>64-bit limb radix</strong></td>
      <td>$5 \times 51$b</td>
      <td>$6 \times 64$b</td>
      <td>$8 \times 52$b ($\times 68$)</td>
      <td>$8 \times 56$b</td>
      <td>$9 \times 58$b</td>
      <td><strong>$8 \times 52$b (IFMA, no red. mul)</strong></td>
    </tr>
    <tr>
      <td><strong>Scalar-field ZK</strong></td>
      <td>min $x^5$</td>
      <td>min $x^5$</td>
      <td>min $x^5$</td>
      <td>min $x^5$</td>
      <td>min $x^3$, TS sqrt</td>
      <td><strong>Liquidus416 + $x^3$</strong></td>
    </tr>
  </tbody>
</table>
<div class="table-caption"><strong>Table 2.</strong> Intrinsic mathematical and hardware comparison of Solidus416 (with its embedded companion Liquidus416 denoted L) against deployed and SafeCurves elliptic curves. SW denotes Renes-Costello-Batina<sup class="cite">20</sup> complete short-Weierstrass addition, TS denotes Tonelli-Shanks square roots ($n \equiv 1 \pmod 8$), and wire widths list raw field/Montgomery/Decaf coordinates alongside compressed SEC1 or EdDSA sizes where they differ.</div>

## 7. Implementation, Verification, and Benchmarks

### 7.1 Certification, Reference Implementation, and Verification

Every SafeCurves criterion for both curves can be verified independently from Appendix A: Atkin-Morain ECPP proofs certify the primality of $p$, $n$, $n_{\mathrm{twist}}$, $n_L$, $n_{\mathrm{twist},L}$, and all large factors of their order-minus-one and discriminant factorizations, and exhaustive searches over $1 \le k < 44{,}875$ and $1 \le k_L < 12{,}918$ confirm strict minimality. The accompanying repository at `https://github.com/aeeravsar/solidus416` publishes the certificates, full positive and negative test-vector suites, and reference implementations.

The Rust workspace provides portable implementations of Solidus416 and Liquidus416 alongside optional x86-64 scalar assembly (using the twisted $E_{-1, -44876}$ representation of Section 3.1) and AVX-512 IFMA backends. Machine-checked Lean 4 proofs via Aeneas verify overflow freedom and functional equivalence of the portable field and curve arithmetic cores over $\mathbb{F}_p$ and $\mathbb{F}_{p_L}$ without custom axioms. The assembly and IFMA backends are tested differentially against the verified core, and constant-time execution is checked through disassembly audits and dynamic Valgrind taint analysis.

### 7.2 Benchmarks

Tables 3 and 4 report single-core median execution times on an AMD Ryzen 9 9950X (Zen 5, native builds, 64-byte signature messages). Portable x86-64 builds with runtime feature detection closely match the native timings on the hardware backends; dependency pins and reproduction scripts are included in the repository.

<table class="booktabs bench">
  <thead>
    <tr class="superhead">
      <th class="empty" colspan="2"></th>
      <th class="grp-start" colspan="2">Key Exchange</th>
      <th class="grp-start" colspan="4">Group Arithmetic</th>
      <th class="grp-start" colspan="3">Signatures</th>
    </tr>
    <tr class="subhead">
      <th>Implementation</th>
      <th>Tier</th>
      <th class="num grp-start">Keygen</th>
      <th class="num">DH</th>
      <th class="num grp-start">Base</th>
      <th class="num">VarMul</th>
      <th class="num">Comp</th>
      <th class="num">Decomp</th>
      <th class="num grp-start">Sign</th>
      <th class="num">Verify</th>
      <th class="num">Batch32</th>
    </tr>
  </thead>
  <tbody>
    <tr class="group-row"><td colspan="11">384+ Bit Curves: Portable Rust</td></tr>
    <tr class="highlight">
      <td><strong>Solidus416</strong></td>
      <td>Rust</td>
      <td class="num grp-start"><strong>27.9</strong></td>
      <td class="num"><strong>110.3</strong></td>
      <td class="num grp-start"><strong>18.3</strong></td>
      <td class="num"><strong>91.9</strong></td>
      <td class="num">9.7</td>
      <td class="num"><strong>9.8</strong></td>
      <td class="num grp-start"><strong>29.5</strong></td>
      <td class="num"><strong>97.8</strong></td>
      <td class="num"><strong>55.8</strong></td>
    </tr>
    <tr>
      <td>RustCrypto p384</td>
      <td>Rust</td>
      <td class="num grp-start">81.5</td>
      <td class="num">333.1</td>
      <td class="num grp-start">76.5</td>
      <td class="num">329.1</td>
      <td class="num">5.2</td>
      <td class="num">16.2</td>
      <td class="num grp-start">90.3</td>
      <td class="num">366.1</td>
      <td class="num">--</td>
    </tr>
    <tr>
      <td>RustCrypto p521</td>
      <td>Rust</td>
      <td class="num grp-start">80.2</td>
      <td class="num">303.6</td>
      <td class="num grp-start">70.9</td>
      <td class="num">283.7</td>
      <td class="num">10.0</td>
      <td class="num">12.1</td>
      <td class="num grp-start">94.5</td>
      <td class="num">330.2</td>
      <td class="num">--</td>
    </tr>
    <tr>
      <td>ed448-goldilocks</td>
      <td>Rust</td>
      <td class="num grp-start">193.1</td>
      <td class="num">193.2</td>
      <td class="num grp-start">333.5</td>
      <td class="num">333.5</td>
      <td class="num">18.7</td>
      <td class="num">19.1</td>
      <td class="num grp-start">205.7</td>
      <td class="num">452.9</td>
      <td class="num">--</td>
    </tr>
    <tr class="group-row"><td colspan="11">384+ Bit Curves: Assembly, C, and AVX-512 IFMA</td></tr>
    <tr class="highlight">
      <td><strong>Solidus416</strong></td>
      <td>x86-64 asm</td>
      <td class="num grp-start">14.2</td>
      <td class="num">63.7</td>
      <td class="num grp-start">11.7</td>
      <td class="num">60.4</td>
      <td class="num"><strong>5.5</strong></td>
      <td class="num"><strong>5.7</strong></td>
      <td class="num grp-start">18.7</td>
      <td class="num">66.4</td>
      <td class="num">30.1</td>
    </tr>
    <tr class="highlight">
      <td><strong>Solidus416</strong></td>
      <td>AVX-512 IFMA</td>
      <td class="num grp-start"><strong>9.8</strong></td>
      <td class="num"><strong>40.7</strong></td>
      <td class="num grp-start"><strong>7.2</strong></td>
      <td class="num"><strong>38.6</strong></td>
      <td class="num">7.1</td>
      <td class="num">7.2</td>
      <td class="num grp-start"><strong>15.9</strong></td>
      <td class="num"><strong>48.9</strong></td>
      <td class="num"><strong>9.8</strong></td>
    </tr>
    <tr>
      <td>libdecaf (X448/Ed448)</td>
      <td>C</td>
      <td class="num grp-start">20.5</td>
      <td class="num">73.1</td>
      <td class="num grp-start">13.9</td>
      <td class="num">62.5</td>
      <td class="num">6.7</td>
      <td class="num">6.7</td>
      <td class="num grp-start">22.2</td>
      <td class="num">79.0</td>
      <td class="num">--</td>
    </tr>
    <tr>
      <td>AWS-LC (P-384)</td>
      <td>C+asm</td>
      <td class="num grp-start">--</td>
      <td class="num">71.6</td>
      <td class="num grp-start">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num grp-start">43.7</td>
      <td class="num">100.1</td>
      <td class="num">--</td>
    </tr>
    <tr>
      <td>AWS-LC (P-521)</td>
      <td>C+asm</td>
      <td class="num grp-start">--</td>
      <td class="num">118.2</td>
      <td class="num grp-start">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num grp-start">86.1</td>
      <td class="num">179.0</td>
      <td class="num">--</td>
    </tr>
    <tr>
      <td>OpenSSL (X448/Ed448)</td>
      <td>C+asm</td>
      <td class="num grp-start">--</td>
      <td class="num">84.5</td>
      <td class="num grp-start">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num grp-start">91.8</td>
      <td class="num">115.7</td>
      <td class="num">--</td>
    </tr>
    <tr>
      <td>OpenSSL (P-384)</td>
      <td>C+asm</td>
      <td class="num grp-start">--</td>
      <td class="num">368.2</td>
      <td class="num grp-start">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num grp-start">385.6</td>
      <td class="num">322.3</td>
      <td class="num">--</td>
    </tr>
    <tr class="group-row"><td colspan="11">256-Bit Reference (Curve25519 / Ed25519 / Ristretto255)</td></tr>
    <tr>
      <td>dalek</td>
      <td>Rust</td>
      <td class="num grp-start">7.4</td>
      <td class="num">26.0</td>
      <td class="num grp-start">5.5</td>
      <td class="num">21.2</td>
      <td class="num">2.2</td>
      <td class="num">2.2</td>
      <td class="num grp-start">8.1</td>
      <td class="num">25.7</td>
      <td class="num">10.6</td>
    </tr>
    <tr>
      <td>dalek</td>
      <td>AVX-512 IFMA</td>
      <td class="num grp-start">7.4</td>
      <td class="num">26.0</td>
      <td class="num grp-start">5.5</td>
      <td class="num">7.9</td>
      <td class="num">2.2</td>
      <td class="num">2.2</td>
      <td class="num grp-start">8.1</td>
      <td class="num">13.8</td>
      <td class="num">6.1</td>
    </tr>
    <tr>
      <td>AWS-LC (Curve25519)</td>
      <td>C+asm</td>
      <td class="num grp-start">--</td>
      <td class="num">12.0</td>
      <td class="num grp-start">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num grp-start">4.1</td>
      <td class="num">17.7</td>
      <td class="num">--</td>
    </tr>
  </tbody>
</table>
<div class="table-caption"><strong>Table 3.</strong> Median single-core latency in microseconds ($\mu$s) on AMD Ryzen 9 9950X (native builds). <code>Batch32</code> reports per-signature time for 32-signature batch verification.</div>

<table class="booktabs bench">
  <thead>
    <tr>
      <th>Operation</th>
      <th class="num">Portable</th>
      <th class="num">Asm</th>
      <th class="num">IFMA</th>
    </tr>
  </thead>
  <tbody>
    <tr class="group-row"><td colspan="4">Solidus416 Protocol Primitives</td></tr>
    <tr>
      <td>Elligator-2 stealth encode (hit) / decode</td>
      <td class="num">47.4 / 19.0</td>
      <td class="num">20.2 / <strong>5.5</strong></td>
      <td class="num"><strong>17.1</strong> / 7.0</td>
    </tr>
    <tr>
      <td>HashToGroup (RFC 9380 + Decaf Ell2)</td>
      <td class="num">20.4</td>
      <td class="num">11.7</td>
      <td class="num"><strong>7.7</strong></td>
    </tr>
    <tr>
      <td>SolSig416 half-aggregate / verify ($N = 32$, per sig)</td>
      <td class="num">0.98 / 69.1</td>
      <td class="num">0.96 / 36.4</td>
      <td class="num">0.96 / <strong>12.1</strong></td>
    </tr>
    <tr class="group-row"><td colspan="4">Solidus416 8-Way Lockstep Batch Throughput (per operation)</td></tr>
    <tr>
      <td>X416 keygen / DH (8 independent inputs)</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num"><strong>3.6 / 11.1</strong></td>
    </tr>
    <tr>
      <td>Group base mul / variable-base mul (8 independent inputs)</td>
      <td class="num">--</td>
      <td class="num">--</td>
      <td class="num"><strong>2.7 / 10.5</strong></td>
    </tr>
    <tr class="group-row"><td colspan="4">Liquidus416 Embedded Curve</td></tr>
    <tr>
      <td>Subgroup base mul / variable-base mul</td>
      <td class="num">27.9 / 152.1</td>
      <td class="num">--</td>
      <td class="num">--</td>
    </tr>
    <tr>
      <td>Subgroup compress / decode ($[n_L]P = \mathcal{O}$) / hash-to-curve</td>
      <td class="num">17.8 / 149.2 / 38.6</td>
      <td class="num">--</td>
      <td class="num">--</td>
    </tr>
  </tbody>
</table>
<div class="table-caption"><strong>Table 4.</strong> Solidus416 protocol primitives, 8-way lockstep IFMA throughput, and Liquidus416 embedded-curve timings ($\mu$s) on AMD Ryzen 9 9950X (native builds). Elligator-2 stealth encoding averages two attempts per hit.</div>

Portable Rust Solidus416 runs 3.1 to 7.0 times faster than RustCrypto P-384, P-521, and Ed448 on signing and verification. The scalar assembly backend outperforms `libdecaf`, AWS-LC (P-384 and P-521), and OpenSSL across every benchmarked 384-bit-and-above operation, and AVX-512 IFMA cuts latency further while reaching 11.1 $\mu$s per X416 exchange across 8-way batches. Single-element Decaf compression, decompression, and Elligator-2 decoding remain faster in scalar assembly than in 4-lane IFMA because the serial 413-squaring `invsqrt` chain leaves vector lanes underutilized; when both backends are enabled, those operations dispatch to scalar assembly.

Every baseline is measured through its standard public API, reflecting natural library differences such as precomputed basepoint tables, per-call public-key parsing, DER signature encoding, and OpenSSL's EVP provider layer.

<div style="page-break-before: always;"></div>

## 8. Conclusion

Stepping slightly past 384 bits to the unique 416-bit golden-ratio Solinas prime $p = 2^{416} - 2^{208} - 1$ restores margin above 128 bits under both Pollard rho (206.8 bits) and cube-root (138.0 bits) cost models without taking on the 66-byte wire width or arithmetic cost of a 521-bit curve. Its $8 \times 52$-bit Goldilocks representation aligns portable 64-bit arithmetic and 52-bit hardware vector multipliers around a single radix, while exposing Hamburg's Decaf quotient as the sole group eliminates the dual-format cofactor splits that complicated earlier suites.

Across the full stack, every layer follows from the same rigid SafeCurves selection with uniform 52-byte encodings: X416 key exchange with 4-bit clamped Elligator-2, prime-order SolSig416 signatures with zero-curve-operation half-aggregation, and the scalar-field companion Liquidus416 paired with cubic $x^3$ algebraic hashes over $\mathbb{F}_n$. Together, Solidus416 and Liquidus416 define a self-contained classical and zero-knowledge curve suite above the 384-bit floor.

## References

<ol class="refs">
  <li>D. F. Aranha, C. Orlandi, A. Takahashi, and G. Zaverucha. <em>Security of Hedged Fiat-Shamir Signatures under Fault Attacks.</em> EUROCRYPT 2020, LNCS 12105, pp. 644-674.</li>
  <li>D. J. Bernstein. <em>Curve25519: New Diffie-Hellman Speed Records.</em> PKC 2006, LNCS 3958, pp. 207-228.</li>
  <li>D. J. Bernstein, C. Chuengsatiansup, and T. Lange. <em>Curve41417: Karatsuba Revisited.</em> CHES 2014, LNCS 8731, pp. 316-334.</li>
  <li>D. J. Bernstein, M. Hamburg, A. Krasnova, and T. Lange. <em>Elligator: Elliptic-Curve Points Indistinguishable from Uniform Random Strings.</em> ACM CCS 2013, pp. 967-980.</li>
  <li>D. J. Bernstein and T. Lange. <em>SafeCurves: Choosing Safe Curves for Elliptic-Curve Cryptography.</em> <code>https://safecurves.cr.yp.to/</code>.</li>
  <li>K. Chalkias, F. Garillot, Y. Kondi, and V. Nikolaenko. <em>Non-Interactive Half-Aggregation of EdDSA and Variants of Schnorr Signatures.</em> CT-RSA 2021, IACR ePrint 2021/350.</li>
  <li>H. de Valence, J. Grigg, M. Hamburg, I. Lovecruft, G. Tankersley, and F. Valsorda. <em>The ristretto255 and decaf448 Groups.</em> RFC 9496, 2023.</li>
  <li>A. Faz-Hernandez, S. Scott, N. Sullivan, R. S. Wahby, and C. A. Wood. <em>Hashing to Elliptic Curves.</em> RFC 9380, 2023.</li>
  <li>L. Grassi, D. Khovratovich, C. Rechberger, A. Roy, and M. Schofnegger. <em>Poseidon: A New Hash Function for Zero-Knowledge Proof Systems.</em> USENIX Security 2021.</li>
  <li>L. Grassi, D. Khovratovich, and M. Schofnegger. <em>Poseidon2: A Faster Version of the Poseidon Hash Function.</em> AFRICACRYPT 2023, IACR ePrint 2023/323.</li>
  <li>M. Hamburg. <em>Twisting Edwards Curves with Isogenies.</em> IACR Cryptology ePrint Archive, Report 2014/027.</li>
  <li>M. Hamburg. <em>Decaf: Eliminating Cofactors Through Point Compression.</em> CRYPTO 2015, LNCS 9215, pp. 705-723.</li>
  <li>M. Hamburg. <em>Ed448-Goldilocks, a New Elliptic Curve.</em> IACR Cryptology ePrint Archive, Report 2015/625.</li>
  <li>H. Hisil, K. K.-H. Wong, G. Carter, and E. Dawson. <em>Twisted Edwards Curves Revisited.</em> ASIACRYPT 2008, LNCS 5350, pp. 326-343.</li>
  <li>D. Hopwood, S. Bowe, T. Hornby, and N. Wilcox. <em>Zcash Protocol Specification (Sapling, Section 5.4.9.3: Jubjub).</em> Electric Coin Company.</li>
  <li>S. Josefsson and I. Liusvaara. <em>Edwards-Curve Digital Signature Algorithm (EdDSA).</em> RFC 8032, 2017.</li>
  <li>C. Komlo and I. Goldberg. <em>FROST: Flexible Round-Optimized Schnorr Threshold Signatures.</em> SAC 2020, LNCS 12804, pp. 34-65 (RFC 9591, 2024).</li>
  <li>A. Langley, M. Hamburg, and S. Turner. <em>Elliptic Curves for Security.</em> RFC 7748, 2016.</li>
  <li>J. Nick, T. Ruffing, and Y. Seurin. <em>MuSig2: Simple Two-Round Schnorr Multi-Signatures.</em> CRYPTO 2021, LNCS 12825, pp. 189-221.</li>
  <li>J. Renes, C. Costello, and L. Batina. <em>Complete Addition Formulas for Prime Order Elliptic Curves.</em> EUROCRYPT 2016, LNCS 9665, pp. 403-428.</li>
  <li>L. Vaillant. <em>Elligator: Key Exchange, Points, and Random Strings.</em> <code>https://elligator.org/</code>.</li>
</ol>

<div style="page-break-before: always;"></div>

## Appendix A. Rigidly Selected Parameters and Wire Formats

For both curves, $\mathrm{ct\_abs}(x)$ denotes the canonical even representative in $\{x, -x\} \subset \mathbb{F}_q$. Solidus416 uses 52-byte little-endian Decaf (RFC 9496 Section 5: $a = 1$, $d = -44{,}875$, $a - d = 44{,}876$, even sign rule, $\mathrm{SQRT\_MINUS\_D} = \mathrm{ct\_abs}(\sqrt{44{,}875})$, $\mathrm{INVSQRT\_MINUS\_D} = \mathrm{SQRT\_MINUS\_D}^{-1} \bmod p$), with Hamburg's dual 4-isogeny<sup class="cite">11</sup> linking $E_{1, -44875}$ and $E_{-1, -44876}$ (composing to $[4]P$).

<table class="params">
  <tr><td class="k">Prime $p$</td><td class="v num">169230328010303641331690318856389386196071598838855992136870091178871743226194193992506142233229486675299383870011013888737279</td></tr>
  <tr><td class="k">Curve constants</td><td class="v">$k = 44{,}875$, $a = 1$, $d = -44{,}875$, $A = 179{,}502$, $B = 1$, $a_{24} = (A-2)/4 = 44{,}875$, cofactors $(4, 4)$</td></tr>
  <tr><td class="k">Order $n$ (414-bit)</td><td class="v num">42307582002575910332922579714097346549017899709713998034217522710281512856295463049753891817547981643775955664749539200474189</td></tr>
  <tr><td class="k">Twist $n_{\mathrm{twist}}$</td><td class="v num">42307582002575910332922579714097346549017899709713998034217522879154358756801633946499179299066761693873736270255967743894451</td></tr>
  <tr><td class="k">Trace $t$</td><td class="v num">337745691801012341793490574963037560100195561211012857086840524</td></tr>
  <tr><td class="k">Security / CM / Emb.</td><td class="v">$\rho = 206.83$ bits, cube-root $= 138.00$ bits, $|D| = 415.73$ bits, $\mathrm{ord}_n(p) = n - 1$, $\mathrm{ord}_{n_{\mathrm{twist}}}(p) = (n_{\mathrm{twist}} - 1)/2$</td></tr>
  <tr><td class="k">$G_M = (2, v_G)$</td><td class="v num">v = 25685359699069766241084434083748857126748614305269229175569710381365606066103109989425426432529204430190504466062555552918721</td></tr>
  <tr><td class="k">$Q_4 = (-1, v_{Q4})$</td><td class="v num">v = 71074283436745758815986565330006621314083947636461263408960547753675721551475854645730964493417923042662149793259358808753937</td></tr>
  <tr><td class="k">$G_E = (x_G, y_G)$</td><td class="v num">x = 61314754570423155789937889247955672266443433252959685418472100882523040681155824645141038178307110699797621976173209651024457<br/>y = 137754622708935416685578220148198658781890986272605774995697118220113844668173412502733496804441273190228615782550432669368366</td></tr>
  <tr><td class="k">$G_{\mathrm{Solidus}}$ (52B)</td><td class="v num">e2be5e01fbdc200196a49978652f7049683af0d149902c3804f048bf79aad1cb54dd901b974ecc43610c65e24f3897633459e211</td></tr>
</table>
<div class="table-caption"><strong>Table 5.</strong> Rigidly selected parameters for Solidus416 (certified via Atkin-Morain ECPP primality proofs).</div>

<table class="params">
  <tr><td class="k">Base field $p_L$</td><td class="v">$p_L = n$ (414-bit prime, $p_L \equiv 5 \pmod 8$, $p_L \equiv 2 \pmod 3$)</td></tr>
  <tr><td class="k">Curve constants</td><td class="v">$k_L = 12{,}918$, $a_L = -1$, $d_L = -12{,}918$, cofactors $(4, 8)$</td></tr>
  <tr><td class="k">$A_L = \frac{-2(k_L+1)}{k_L-1}$</td><td class="v num">25783485757085822260646167648012256099238902726242052529640035517173962158764255254909238707729171750391292327390909079982410</td></tr>
  <tr><td class="k">$B_L = \frac{4}{k_L-1}$</td><td class="v num">16524096245490088072276412066085090449778996983471945504577487193107550697531207794844653109818809893384663337358630120491777</td></tr>
  <tr><td class="k">Order $n_L$ (412-bit)</td><td class="v num">10576895500643977583230644928524336637254474927428499508554380652286506645962430691450561702146127910697614965284797643059053</td></tr>
  <tr><td class="k">Twist $n_{\mathrm{twist},L}$</td><td class="v num">5288447750321988791615322464262168318627237463714249754277190351427124891092650416713192103313931455595181433544985978589021</td></tr>
  <tr><td class="k">Security / CM / Emb.</td><td class="v">$\rho = 205.83 / 205.33$ bits, cube-root $= 137.33 / 137.00$ bits, $|D_L| = 413.91$ bits, $\mathrm{ord}_{n_L}(p_L) = (n_L - 1)/4$, $\mathrm{ord}_{n_{\mathrm{twist},L}}(p_L) = (n_{\mathrm{twist},L} - 1)/3$</td></tr>
  <tr><td class="k">$G_{M,L} = (10, v)$</td><td class="v num">v = 7983802889547021710802790593572675214531111469177359028673081980113892799024214706614379956997522354163239584753512393383075</td></tr>
  <tr><td class="k">$G_{E,L}$ (52B comp.)</td><td class="v num">e5e009d03d6514ed1cb5096cf105a6f39d3d0c381458104628a9a28b2ebae8a28b2ebae8a28b2ebae8a28b2ebae8a28b2ebae822</td></tr>
  <tr><td class="k">$\mathrm{SQRT\_M1}$</td><td class="v num">33939811914461095186670670625534370071909751603655119703058004329238073378313269058270227148621331225353076216542206385367080</td></tr>
  <tr><td class="k">$\mathrm{SQRT\_2\_DIV\_I}$</td><td class="v num">8367770088114815146251909088562976477108148106058878331159518381043439477982193991483664668926650418422879448207332815107110</td></tr>
</table>
<div class="table-caption"><strong>Table 6.</strong> Rigidly selected Liquidus416 parameters (ECPP-certified); $\mathrm{SQRT\_2\_DIV\_I} = \mathrm{ct\_abs}(\sqrt{2/i})$ for $i = \mathrm{SQRT\_M1}$.</div>

**Liquidus416 encoding, birational map, and hashing.** Points encode in 52 little-endian bytes with canonical $y \in [0, p_L - 1]$ (bits $0\text{--}413$), bit $414 = 0$, and bit $415 = x \bmod 2$; decoding checks $y < p_L$, solves $x^2 = (y^2 - 1)/(1 - k_L y^2)$ via `sqrt_ratio_i`, rejects non-squares or $(x = 0 \land \text{sign} = 1)$, and verifies $[n_L]P = \mathcal{O}$ for subgroup decoding (distinct from cofactor clearing $[4]P$). On $B_L v^2 = u^3 + A_L u^2 + u$, $G_{M,L} = (10, v)$ ($v = \min(v, p_L - v)$) maps onto $E_L$ via $(u/v,\; (u-1)/(u+1))$. `HashToCurve(msg, dst)` expands 104 bytes via RFC 9380 `expand_message_xof` (SHAKE256), reduces two 52-byte little-endian halves mod $p_L$, maps each via Elligator-2 ($z = 2$, sending the unique $r = 0$ singularity $(0,0)$ to $(0,-1)$), sums them, and multiplies by $4$.

<div style="page-break-before: always;"></div>

## Appendix B. Protocol Summary

Throughout this appendix, every $H_{\mathrm{tag}}(x)$ uses RFC 9380 `expand_message_xof` over SHAKE256, absorbing $(x \parallel \mathrm{I2OSP}(L, 2) \parallel \mathrm{tag} \parallel \mathrm{I2OSP}(|\mathrm{tag}|, 1))$ (with oversize DSTs hashed per RFC 9380 Section 5.3.3) and squeezing $L = 104$ little-endian bytes reduced modulo $n$ for scalars (bias $< 2^{-420}$), $64$ bytes for hashes, or $156$ bytes for $H_{\mathrm{key}}$; suffix framing keeps all fixed protocol tags and distinct effective `HashToGroup` DSTs disjoint (callers should reserve `Solidus416/*`). Below, $\mathrm{enc}(P)$ is the 52-byte canonical Solidus416 encoding of $P \in \mathbb{G}$.

<div class="algo-box">
<div class="algo-title">X416 Key Exchange and 4-Bit Stealth Encoding</div>
<ol>
  <li><strong>Clamping &amp; Ladder:</strong> Given 52-byte secret $k$, set <code>k[0] &amp;= 0xfc</code> and <code>k[51] |= 0x80</code> (yielding $k = 4m$, $m \in [2^{413}, 2^{414} - 1]$). Raw $\mathrm{X416}(k, u)$ interprets $u$ as a 52-byte little-endian integer mod $p$ and runs the 416-bit RFC 7748 ladder ($a_{24} = 44{,}875$); public key is $\mathrm{X416}(k, 2)$, and Diffie-Hellman rejects an all-zero shared output in constant time before KDF derivation.</li>
  <li><strong>Stealth Encoding:</strong> Given uniform 52-byte secret $k$ (clamped per Step 1) and independent 4-bit tweak $\tau \in \{0, \dots, 15\}$ with $c = \tau \bmod 4$, $s_r = \lfloor \tau / 4 \rfloor \bmod 2$, $b = \lfloor \tau / 8 \rfloor \bmod 2$, compute $P = [k]G_M$ and $P' = (u', v') = (-1)^b P + [c]Q_4$. Reject if $P' = \mathcal{O}$ or $u' \in \{0, -A\}$. Set $q = (u' + A)/u'$ if $v'$ is even else $u'/(u' + A)$; reject if $q$ is non-square, else set $r = \mathrm{ct\_abs}(\sqrt{q})$ and output $r$ if $s_r = 0$ or $-r$ if $s_r = 1$ (52-byte little-endian). On rejection ($\approx 50\%$), resample $k$ and $\tau$.</li>
  <li><strong>Stealth Decoding:</strong> Decode 52-byte little-endian $r$ modulo $p$, set $u_1 = -A / (1 - r^2) \bmod p$ (with $u_1 = 0$ if $r^2 \equiv 1 \pmod p$), and output $u = u_1$ if $u_1(u_1^2 + A u_1 + 1)$ is square in $\mathbb{F}_p$, else $u = -u_1 - A \bmod p$.</li>
  <li><strong>Statistical-Distance Bound:</strong> Since $\gcd(4, n) = 1$, reducing $m \in M_+ = [2^{413}, 2^{414} - 1]$ modulo $n = 2^{414} - \Delta_n$ gives $[0, \Delta_n - 1] \cup [2^{413}, n - 1]$, and negating modulo $n$ gives $M_- = [0, 2^{413} - \Delta_n] \cup [n - \Delta_n + 1, n - 1]$, leaving a gap of $\Delta_n - 1$ scalars and an overlap of $2\Delta_n - 1$. Each scalar hits at most $8$ representatives across four cosets and two signs, while $r \in \{0, \pm 1\}$ and the $2^{208} + 1$ strings $\ge p$ are never output. Over $B = 2^{416}$ byte strings, the counts $h \le 8(\Delta_n - 1) + 3 + (2^{208} + 1)$ of unhit strings and $d_2 \le 8(2\Delta_n - 1)$ of twice-covered strings leave $W = B - h + d_2$ accepted $(k, \tau)$ pairs; conditioning on acceptance gives $\mathrm{TVD} = \frac{1}{2}[h/B + (B - h - d_2)|1/W - 1/B| + d_2|2/W - 1/B|] \le \max(h, d_2)/B < 2^{-205}$.</li>
</ol>
</div>

<div class="algo-box">
<div class="algo-title">SolSig416 Signatures, Batch Verification, and Half-Aggregation</div>
<ol>
  <li><strong>Key Generation:</strong> From 52-byte seed $\mathrm{sk}$, squeeze 156 bytes from $H_{\mathrm{key}}(\mathrm{sk})$: reduce little-endian bytes $0..103$ modulo $n$ to obtain $a$ (abort if $a = 0$), take bytes $104..155$ as $\mathrm{prefix}$, and publish $\mathrm{pk} = \mathrm{enc}([a]G)$.</li>
  <li><strong>Signing:</strong> Given message $M$ and context $\mathrm{ctx}$ ($|\mathrm{ctx}| \le 255$), derive $r$ deterministically via $r = H_{\mathrm{nonce}}(\mathrm{prefix} \parallel \mathrm{pk} \parallel |\mathrm{ctx}|_1 \parallel \mathrm{ctx} \parallel M) \bmod n$, or in hedged mode with 52 random bytes $\mathrm{aux}$ via $r = H_{\mathrm{hedged}}(\mathrm{prefix} \parallel \mathrm{aux} \parallel \mathrm{pk} \parallel |\mathrm{ctx}|_1 \parallel \mathrm{ctx} \parallel M) \bmod n$ (abort if $r = 0$). Compute $R = [r]G$, $c = H_{\mathrm{chal}}(\mathrm{enc}(R) \parallel \mathrm{pk} \parallel |\mathrm{ctx}|_1 \parallel \mathrm{ctx} \parallel M) \bmod n$, and $s = (r + c a) \bmod n$; output $\sigma = (\mathrm{enc}(R), s)$ (104 bytes).</li>
  <li><strong>Verification &amp; Batch Verification:</strong> Check $|\mathrm{ctx}| \le 255$, decode $A \ne \mathcal{O}$, canonical $R \in \mathbb{G}$, and canonical $s \in [0, n - 1]$, recompute $c$, and accept iff $[s]G = R + [c]A$. For a non-empty batch ($N \ge 1$), perform all individual decoding checks first, sample fresh secret verifier weights $z_i \in [1, 2^{128})$, and check <span style="white-space:nowrap">$[(\sum z_i s_i) \bmod n]G = \sum [z_i]R_i + \sum [(z_i c_i) \bmod n]A_i$.</span></li>
  <li><strong>Half-Aggregation ($104N \to 52N + 52$ bytes):</strong> For $N \ge 1$, commit to the ordered batch in 64-byte transcript $T = H_{\mathrm{agg}}(N \parallel (\mathrm{pk}_i \parallel \mathrm{enc}(R_i) \parallel |\mathrm{ctx}_i|_1 \parallel \mathrm{ctx}_i \parallel |M_i|_8 \parallel M_i)_{i=0}^{N-1})$, derive $z_i = H_{\mathrm{wt}}(T \parallel i) \bmod n$, and output $(\mathrm{enc}(R_0), \dots, \mathrm{enc}(R_{N-1}), s_{\mathrm{agg}})$ per (4) (checking canonical $s_i < n$). Verification checks $N \ge 1$, $|\mathrm{ctx}_i| \le 255$, decodes every $A_i \ne \mathcal{O}$, $R_i$, and canonical $s_{\mathrm{agg}} \in [0, n - 1]$, and verifies (5) in one multi-scalar multiplication.</li>
</ol>
</div>

<div class="algo-box">
<div class="algo-title">HashToGroup, Endianness, and Domain-Separation Tags</div>
<ol>
  <li><strong>HashToGroup($\mathrm{msg}, \mathrm{dst}$):</strong> Run RFC 9380 <code>expand_message_xof</code> (SHAKE256, 104 bytes), split into two 52-byte little-endian integers reduced mod $p$, map each via the RFC 9496 Section 5.3.4 Decaf Elligator-2 map ($a = 1$, $d = -44{,}875$, $\mathrm{SQRT\_MINUS\_D}$ per Appendix A), and return their sum in $\mathbb{G}$.</li>
  <li><strong>Scalar &amp; Integer Framing:</strong> All scalars use 52-byte little-endian canonical encodings; $|\mathrm{ctx}|_1$ is one byte; $N$, $i$, and $|M_i|_8$ are 8-byte little-endian unsigned integers.</li>
  <li><strong>Domain Tags:</strong> ASCII suffix tags: <code>Solidus416/key</code> ($H_{\mathrm{key}}$), <code>Solidus416/nonce</code> ($H_{\mathrm{nonce}}$), <code>Solidus416/hedged-nonce</code> ($H_{\mathrm{hedged}}$), <code>Solidus416/challenge</code> ($H_{\mathrm{chal}}$), <code>Solidus416/half-agg-transcript</code> ($H_{\mathrm{agg}}$), and <code>Solidus416/half-agg-weight</code> <span style="white-space:nowrap">($H_{\mathrm{wt}}$).</span></li>
</ol>
</div>

<table class="params compact">
  <tr><td class="k">X416 + Ell2 ($\tau=0$)</td><td class="v num">k (raw) = 0b6b06e6d847d1667afa9e9b15fa51349595862406b370916bf558e4e6432bcbe349de92b21c2641e2966843372fb3fa54ebb598<br/>u = 485d0de2b31780c71f3f576b5cc6bc95901ab863b251db73575d6e93cb03af4d0efe36042b39e6141ad7ab0ad01f84f1f31d9690<br/>r = 7a6614e7663305f7e316d61c9706a1af6e526cd0ca8ec0000ddf9aeeeb5e390f4ca90aa306c629c48efd3ef85c0ca552a21908aa</td></tr>
  <tr><td class="k">SolSig416 ($\mathrm{sk}=0^{52}$)</td><td class="v num">pk = be376103dfc0349a60ef21c48c03be07857516cc27c6ed2c489782cb1a853032a3a50b61235847ef21566dbab48cf15bb1868d15<br/>sig(&#34;&#34;) = 166e39783c665e1709060a51fc06062a9982b2558d6a7f40fff0166631752f9fd150cafa4d0c65d7316fdb74cb86d4af2436399b95b9ffc0c99ca9065a11506c2af8dcaaa708b3b44f6d87d294a9ad1e5a280d64cc118073468a9c8138e57291e7c73bcdc0c8a93c</td></tr>
</table>
<div class="table-caption"><strong>Table 7.</strong> Reference check vectors (empty message, empty context) for independent implementations; full positive and negative test-vector suites for Solidus416 and Liquidus416 are published in the repository.</div>
