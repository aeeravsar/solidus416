//! Bounded radix-2^52 field arithmetic for the x86-64 BMI2+ADX backend.
//!
//! Two zero-cost types enforce limb bounds statically:
//! - [`FeAsm`]: weak bound `0 <= x_i < B + 2^20` (`B = 2^52`).
//! - [`Loose`]: loose bound `0 <= x_i < 8 * B`.
//!
//! Every `mul`, `square`, `mul_small`, and `weak_reduce` outputs [`FeAsm`].

use crate::Limbs;

pub(crate) const RADIX: u32 = 52;
pub(crate) const B: u64 = 1u64 << RADIX;
pub(crate) const MASK: u64 = B - 1;
#[cfg(test)]
const WEAK_BOUND: u64 = B + (1u64 << 20);
#[cfg(test)]
const LOOSE_BOUND: u64 = 8 * B;

pub(crate) const MODULUS: [u64; 8] = [MASK, MASK, MASK, MASK, MASK - 1, MASK, MASK, MASK];
const TWO_P: [u64; 8] = [
    2 * MASK,
    2 * MASK,
    2 * MASK,
    2 * MASK,
    2 * (MASK - 1),
    2 * MASK,
    2 * MASK,
    2 * MASK,
];
const THREE_P: [u64; 8] = [
    3 * MASK,
    3 * MASK,
    3 * MASK,
    3 * MASK,
    3 * (MASK - 1),
    3 * MASK,
    3 * MASK,
    3 * MASK,
];

/// A weakly reduced field element (`0 <= limb < 2^52 + 2^20`).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub(crate) struct FeAsm(pub(crate) [u64; 8]);

/// An unreduced intermediate field element (`0 <= limb < 8 * 2^52`).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub(crate) struct Loose(pub(crate) [u64; 8]);

impl FeAsm {
    pub(crate) const ZERO: Self = Self([0; 8]);
    pub(crate) const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0]);
    pub(crate) const MINUS_ONE: Self =
        Self([MASK - 1, MASK, MASK, MASK, MASK - 1, MASK, MASK, MASK]);

    #[inline]
    pub(crate) const fn from_limbs(x: [u64; 8]) -> Self {
        Self(x)
    }

    #[inline]
    pub(crate) const fn from_u64(x: u64) -> Self {
        Self([x & MASK, x >> RADIX, 0, 0, 0, 0, 0, 0])
    }

    #[inline]
    pub(crate) const fn loose(&self) -> Loose {
        Loose(self.0)
    }

    #[inline]
    pub(crate) fn add(&self, rhs: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = self.0[i].wrapping_add(rhs.0[i]);
            i += 1;
        }
        Loose(out)
    }

    #[inline]
    pub(crate) fn sub(&self, rhs: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = self.0[i].wrapping_add(TWO_P[i]).wrapping_sub(rhs.0[i]);
            i += 1;
        }
        Loose(out)
    }

    #[inline]
    pub(crate) fn neg(&self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = TWO_P[i].wrapping_sub(self.0[i]);
            i += 1;
        }
        Loose(out)
    }

    #[inline]
    pub(crate) fn double(&self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = self.0[i].wrapping_add(self.0[i]);
            i += 1;
        }
        Loose(out)
    }

    /// Computes `self - b - c` (`self + 3P - b - c < 4B + delta`).
    #[inline]
    pub(crate) fn sub2(&self, b: &Self, c: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = self.0[i]
                .wrapping_add(THREE_P[i])
                .wrapping_sub(b.0[i])
                .wrapping_sub(c.0[i]);
            i += 1;
        }
        Loose(out)
    }

    /// Computes `self + b - c` (`self + b + 2P - c < 4B + 2*delta`).
    #[inline]
    pub(crate) fn add_sub(&self, b: &Self, c: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = self.0[i]
                .wrapping_add(b.0[i])
                .wrapping_add(TWO_P[i])
                .wrapping_sub(c.0[i]);
            i += 1;
        }
        Loose(out)
    }

    /// Computes `self + b - 2*c` (`self + b + 3P - 2*c < 5B + 2*delta`).
    #[inline]
    pub(crate) fn add_sub_double(&self, b: &Self, c: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = self.0[i]
                .wrapping_add(b.0[i])
                .wrapping_add(THREE_P[i])
                .wrapping_sub(c.0[i] << 1);
            i += 1;
        }
        Loose(out)
    }

    /// Computes `2*self + b` (`< 3B + 3*delta`).
    #[inline]
    pub(crate) fn double_add(&self, b: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = (self.0[i] << 1).wrapping_add(b.0[i]);
            i += 1;
        }
        Loose(out)
    }

    /// Computes `2*self - b` (`2*self + 2P - b < 4B + 2*delta`).
    #[inline]
    pub(crate) fn double_sub(&self, b: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = (self.0[i] << 1).wrapping_add(TWO_P[i]).wrapping_sub(b.0[i]);
            i += 1;
        }
        Loose(out)
    }

    /// Computes `2*self + a - b` (`2*self + a + 2P - b < 5B + 3*delta`).
    #[inline]
    pub(crate) fn double_add_sub(&self, a: &Self, b: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = (self.0[i] << 1)
                .wrapping_add(a.0[i])
                .wrapping_add(TWO_P[i])
                .wrapping_sub(b.0[i]);
            i += 1;
        }
        Loose(out)
    }

    /// Computes `2*self - a - b` (`2*self + 3P - a - b < 5B + 2*delta`).
    #[inline]
    pub(crate) fn double_sub2(&self, a: &Self, b: &Self) -> Loose {
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = (self.0[i] << 1)
                .wrapping_add(THREE_P[i])
                .wrapping_sub(a.0[i])
                .wrapping_sub(b.0[i]);
            i += 1;
        }
        Loose(out)
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        self.loose().mul(&rhs.loose())
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn square(&self) -> Self {
        self.loose().square()
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn mul_small(&self, c: u16) -> Self {
        self.loose().mul_small(c)
    }

    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn pow_p_minus_3_div_4(&self) -> Self {
        // xN = self^(2^N - 1). The final exponent has 207 ones, a zero, and
        // 206 more ones. This chain uses 413 squarings and 12 multiplications.
        let x2 = self.square().mul(self);
        let x3 = x2.square().mul(self);
        let x6 = x3.square_n(3).mul(&x3);
        let x12 = x6.square_n(6).mul(&x6);
        let x24 = x12.square_n(12).mul(&x12);
        let x25 = x24.square().mul(self);
        let x50 = x25.square_n(25).mul(&x25);
        let x100 = x50.square_n(50).mul(&x50);
        let x103 = x100.square_n(3).mul(&x3);
        let x206 = x103.square_n(103).mul(&x103);
        let x207 = x206.square().mul(self);
        x207.square_n(207).mul(&x206)
    }

    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn invert(&self) -> Self {
        let mut f = DIVSTEP_MODULUS;
        let [a, b, c, d, e, f5, h, i] = self.to_limbs();
        let mut g = [
            (a | b << 52) as i64 & DIVSTEP_MASK,
            (b >> 10 | c << 42) as i64 & DIVSTEP_MASK,
            (c >> 20 | d << 32) as i64 & DIVSTEP_MASK,
            (d >> 30 | e << 22) as i64 & DIVSTEP_MASK,
            (e >> 40 | f5 << 12) as i64 & DIVSTEP_MASK,
            (f5 >> 50 | h << 2 | i << 54) as i64 & DIVSTEP_MASK,
            (i >> 8) as i64,
        ];
        let mut d = [0; 7];
        let mut e = [1, 0, 0, 0, 0, 0, 0];
        let mut delta = 1;
        // Bernstein-Yang, "Fast constant-time gcd computation and modular
        // inversion", §11. The 1240 steps exceed the 416-bit bound of 1202.
        // Throughout, f = d * self and g = e * self modulo p.
        for _ in 0..20 {
            let (next_delta, u, v) = divsteps_62(delta, f[0], g[0]);
            delta = next_delta;
            (f, g) = (divstep_row(u, &f, &g, 0), divstep_row(v, &f, &g, 0));
            (d, e) = (
                divstep_row(u, &d, &e, divstep_modulus_factor(u, d[0], e[0])),
                divstep_row(v, &d, &e, divstep_modulus_factor(v, d[0], e[0])),
            );
        }
        // f = ±1 for nonzero inputs. For zero, f = p and d is still zero.
        divstep_output(d, 1 | (f[6] >> 63))
    }

    /// Returns `(is_square, nonnegative_root)` with the exact Solidus416 semantics.
    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn sqrt_ratio_m1(u: &Self, v: &Self) -> (u64, Self) {
        let r = u.mul(&u.mul(v).pow_p_minus_3_div_4());
        let check = v.mul(&r.square());
        let is_sq = check.ct_eq(u) & (1 ^ v.is_zero());
        let mut root = r;
        root.conditional_negate(root.is_negative());
        (is_sq, root)
    }

    #[inline]
    pub(crate) fn freeze(&self) -> Self {
        let mut limbs = self.0;
        let mut carry = 0u64;
        let mut i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & MASK;
            carry = wide >> RADIX;
            i += 1;
        }
        // Fold carry into limbs[0] and limbs[4]; if another carry out occurs, fold once more.
        limbs[0] = limbs[0].wrapping_add(carry);
        limbs[4] = limbs[4].wrapping_add(carry);
        carry = 0;
        i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & MASK;
            carry = wide >> RADIX;
            i += 1;
        }
        limbs[0] = limbs[0].wrapping_add(carry);
        limbs[4] = limbs[4].wrapping_add(carry);
        carry = 0;
        i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & MASK;
            carry = wide >> RADIX;
            i += 1;
        }
        let mut diff = [0u64; 8];
        let mut borrow = 0u64;
        i = 0;
        while i < 8 {
            let limb = limbs[i].wrapping_sub(MODULUS[i].wrapping_add(borrow));
            borrow = limb >> 63;
            diff[i] = limb & MASK;
            i += 1;
        }
        Self::select(&Self(diff), &Self(limbs), borrow)
    }

    #[inline]
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_limbs(&self) -> [u64; 8] {
        self.freeze().0
    }

    #[inline]
    pub(crate) fn from_bytes_mod_p(bytes: &[u8; 52]) -> Self {
        let mut limbs = [0u64; 8];
        let mut i = 0;
        while i < 4 {
            let j = 13 * i;
            let low = u64::from_le_bytes([
                bytes[j],
                bytes[j + 1],
                bytes[j + 2],
                bytes[j + 3],
                bytes[j + 4],
                bytes[j + 5],
                bytes[j + 6],
                0,
            ]);
            let high = u64::from_le_bytes([
                bytes[j + 6],
                bytes[j + 7],
                bytes[j + 8],
                bytes[j + 9],
                bytes[j + 10],
                bytes[j + 11],
                bytes[j + 12],
                0,
            ]);
            limbs[2 * i] = low & MASK;
            limbs[2 * i + 1] = high >> 4;
            i += 1;
        }
        Self(limbs)
    }

    /// Decodes a canonical little-endian integer in `[0, p)`.
    /// Returns `(value_or_zero, 1_if_canonical_else_0)`.
    #[inline]
    pub(crate) fn from_bytes_canonical(bytes: &[u8; 52]) -> (Self, u64) {
        let value = Self::from_bytes_mod_p(bytes);
        let mut borrow = 0u64;
        let mut i = 0;
        while i < 8 {
            let limb = value.0[i].wrapping_sub(MODULUS[i].wrapping_add(borrow));
            borrow = limb >> 63;
            i += 1;
        }
        (Self::select(&Self::ZERO, &value, borrow), borrow)
    }

    #[inline]
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_bytes(&self) -> [u8; 52] {
        let limbs = self.freeze().0;
        let mut bytes = [0u8; 52];
        let mut i = 0;
        while i < 4 {
            let low = limbs[2 * i];
            let high = limbs[2 * i + 1];
            let low_bytes = low.to_le_bytes();
            let high_bytes = ((low >> 48) | (high << 4)).to_le_bytes();
            let j = 13 * i;
            let mut k = 0;
            while k < 6 {
                bytes[j + k] = low_bytes[k];
                k += 1;
            }
            k = 0;
            while k < 7 {
                bytes[j + 6 + k] = high_bytes[k];
                k += 1;
            }
            i += 1;
        }
        bytes
    }

    #[inline]
    pub(crate) fn ct_eq(&self, rhs: &Self) -> u64 {
        let a = self.freeze().0;
        let b = rhs.freeze().0;
        let mut diff = 0u64;
        let mut i = 0;
        while i < 8 {
            diff |= a[i] ^ b[i];
            i += 1;
        }
        let nz = (diff | diff.wrapping_neg()) >> 63;
        1 ^ nz
    }

    #[inline]
    pub(crate) fn is_zero(&self) -> u64 {
        self.ct_eq(&Self::ZERO)
    }

    #[inline]
    pub(crate) fn is_negative(&self) -> u64 {
        self.freeze().0[0] & 1
    }

    // Make the mask opaque to LLVM so a two-valued choice stays a bitwise select.
    #[inline]
    pub(crate) fn select(a: &Self, b: &Self, choice: u64) -> Self {
        let mask = core::hint::black_box(choice.wrapping_neg());
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = a.0[i] ^ (mask & (a.0[i] ^ b.0[i]));
            i += 1;
        }
        Self(out)
    }

    #[inline]
    pub(crate) fn conditional_negate(&mut self, choice: u64) {
        let neg = self.neg().weak_reduce();
        *self = Self::select(self, &neg, choice);
    }

    #[inline]
    pub(crate) fn conditional_swap(a: &mut Self, b: &mut Self, choice: u64) {
        let mask = core::hint::black_box(choice.wrapping_neg());
        let mut i = 0;
        while i < 8 {
            let diff = mask & (a.0[i] ^ b.0[i]);
            a.0[i] ^= diff;
            b.0[i] ^= diff;
            i += 1;
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn mul_to(&self, rhs: &Self, out: &mut Self) {
        // SAFETY: The exclusive output contains eight limbs and cannot alias an input.
        #[allow(unsafe_code)]
        unsafe {
            mul_into(&self.0, &rhs.0, out.0.as_mut_ptr());
        }
    }
}

const DIVSTEP_RADIX: u32 = 62;
const DIVSTEP_MASK: i64 = (1 << DIVSTEP_RADIX) - 1;
const DIVSTEP_MODULUS: [i64; 7] = [
    DIVSTEP_MASK,
    DIVSTEP_MASK,
    DIVSTEP_MASK,
    DIVSTEP_MASK - (1 << 22),
    DIVSTEP_MASK,
    DIVSTEP_MASK,
    (1 << 44) - 1,
];

#[inline(never)]
fn divsteps_62(mut delta: i64, mut f: i64, mut g: i64) -> (i64, [i64; 2], [i64; 2]) {
    let (mut u, mut v, mut q, mut r) = (1i64, 0i64, 0i64, 1i64);
    for _ in 0..DIVSTEP_RADIX {
        let odd = (g & 1).wrapping_neg();
        let swap = core::hint::black_box(odd & !(delta.wrapping_sub(1) >> 63));
        delta = (delta ^ swap).wrapping_sub(swap).wrapping_add(1);
        // The low words retain enough bits to determine the next parity even
        // if the word addition wraps or the shift fills from a truncated sign.
        let next_g = g.wrapping_add(((f ^ swap).wrapping_sub(swap)) & odd) >> 1;
        f ^= (f ^ g) & swap;
        g = next_g;
        let next_q = q.wrapping_add((u ^ swap).wrapping_sub(swap) & odd);
        let next_r = r.wrapping_add((v ^ swap).wrapping_sub(swap) & odd);
        u = (u ^ ((u ^ q) & swap)) << 1;
        v = (v ^ ((v ^ r) & swap)) << 1;
        q = next_q;
        r = next_r;
    }
    (delta, [u, v], [q, r])
}

#[inline]
fn divstep_modulus_factor([u, v]: [i64; 2], d: i64, e: i64) -> i64 {
    // p = -1 modulo 2^62, so adding this multiple of p zeros the low word.
    // Its centered representative has magnitude at most 2^61.
    (u.wrapping_mul(d).wrapping_add(v.wrapping_mul(e)) << 2) >> 2
}

#[inline]
fn divstep_row([u, v]: [i64; 2], f: &[i64; 7], g: &[i64; 7], m: i64) -> [i64; 7] {
    // Each matrix row has L1 norm at most 2^62. The per-limb products of the
    // row and the centered modulus factor sum to less than 2^125 plus carry.
    let mut out = [0; 7];
    let u = i128::from(u);
    let v = i128::from(v);
    let m = i128::from(m);
    let mut carry = 0;
    for i in 0..7 {
        let word = u
            .wrapping_mul(i128::from(f[i]))
            .wrapping_add(v.wrapping_mul(i128::from(g[i])))
            .wrapping_add(m.wrapping_mul(i128::from(DIVSTEP_MODULUS[i])))
            .wrapping_add(carry);
        out[i] = word as i64 & DIVSTEP_MASK;
        carry = word >> DIVSTEP_RADIX;
    }
    // The low output limb is zero. Shift by 62 bits by dropping it.
    [out[1], out[2], out[3], out[4], out[5], out[6], carry as i64]
}

#[inline]
fn divstep_output(d: [i64; 7], sign: i64) -> FeAsm {
    // The coefficients start at 0 and 1, and each batch adds at most p/2
    // to their maximum magnitude. Add 11p before converting to unsigned
    // limbs, then fold the excess above bit 416.
    let mut limbs = [0; 7];
    let mut carry = 0;
    for i in 0..7 {
        let word = i128::from(sign.wrapping_mul(d[i]))
            .wrapping_add(11 * i128::from(DIVSTEP_MODULUS[i]))
            .wrapping_add(carry);
        limbs[i] = word as u64 & DIVSTEP_MASK as u64;
        carry = word >> DIVSTEP_RADIX;
    }
    let [a, b, c, d, e, f, g] = limbs;
    let high = g >> 44;
    FeAsm([
        (a & MASK).wrapping_add(high),
        (a >> 52 | b << 10) & MASK,
        (b >> 42 | c << 20) & MASK,
        (c >> 32 | d << 30) & MASK,
        ((d >> 22 | e << 40) & MASK).wrapping_add(high),
        (e >> 12 | f << 50) & MASK,
        (f >> 2) & MASK,
        (f >> 54 | g << 8) & MASK,
    ])
}

impl Loose {
    #[inline]
    pub(crate) fn weak_reduce(&self) -> FeAsm {
        let mut limbs = self.0;
        let mut c0 = 0u64;
        let mut i = 0;
        while i < 4 {
            let w = limbs[i].wrapping_add(c0);
            limbs[i] = w & MASK;
            c0 = w >> RADIX;
            i += 1;
        }
        let mut c4 = 0u64;
        i = 4;
        while i < 8 {
            let w = limbs[i].wrapping_add(c4);
            limbs[i] = w & MASK;
            c4 = w >> RADIX;
            i += 1;
        }
        limbs[0] = limbs[0].wrapping_add(c4);
        limbs[4] = limbs[4].wrapping_add(c0).wrapping_add(c4);
        let r0 = limbs[0] >> RADIX;
        limbs[0] &= MASK;
        limbs[1] = limbs[1].wrapping_add(r0);
        let r4 = limbs[4] >> RADIX;
        limbs[4] &= MASK;
        limbs[5] = limbs[5].wrapping_add(r4);
        FeAsm(limbs)
    }
}

// Register pairs r9:r10 and r11:r12 hold the low:high accumulators.
// MULX writes its high and low halves to r13 and r14, respectively.
// P and Q are the products of the low and high halves, respectively.
// R is the product of their sums. Use t = B^4 and t^2 = t + 1 to
// compute C[k] = P[k] + Q[k] + R[k+4] - P[k+4] and
// C[k+4] = R[k] - P[k] + Q[k+4] + R[k+4].
//
// ADCX and ADOX accumulate the shared R terms in both columns. Each 128-bit
// addition leaves its carry flag clear: the peak including radix carry is
// below 19*(8B)^2 + 2^63 < 2^115. The subtractions run after the additions,
// and R dominates P coefficientwise, so neither column can underflow.
macro_rules! accumulate {
    (r_high) => {
        "adcx r9, r14
         adox r11, r14
         adcx r10, r13
         adox r12, r13"
    };
    (q_low) => {
        "add r9, r14
         adc r10, r13"
    };
    (high) => {
        "add r11, r14
         adc r12, r13"
    };
    (p_low) => {
        "add r9, r14
         adc r10, r13
         sub r11, r14
         sbb r12, r13"
    };
    (p_high) => {
        "sub r9, r14
         sbb r10, r13"
    };
}

macro_rules! limb {
    ([$ptr:ident, $offset:literal], $index:literal) => {
        concat!(
            "[",
            stringify!($ptr),
            " + 8*(",
            stringify!($offset),
            "+",
            stringify!($index),
            ")]"
        )
    };
    (square_sums, 0) => {
        "rcx"
    };
    (square_sums, 1) => {
        "rsi"
    };
    (square_sums, 2) => {
        "rax"
    };
    (square_sums, 3) => {
        "r8"
    };
    (mul_rhs_sums, 0) => {
        "rax"
    };
    (mul_rhs_sums, 1) => {
        "r8"
    };
    (mul_rhs_sums, $index:literal) => {
        limb!([rcx, 2], $index)
    };
}

macro_rules! mulx {
    (square, off_diag, $dst_hi:literal, $dst_lo:literal, $a:tt, $b:tt, $i:tt, $j:tt) => {
        concat!(
            "mov rdx, ",
            limb!($a, $i),
            "\n",
            // LEA doubles the off-diagonal operand with CF and OF live.
            "lea rdx, [rdx + rdx]\n",
            "mulx ",
            $dst_hi,
            ", ",
            $dst_lo,
            ", ",
            limb!($b, $j),
            "\n",
        )
    };
    ($mode:ident, $kind:ident, $dst_hi:literal, $dst_lo:literal, $a:tt, $b:tt, $i:tt, $j:tt) => {
        concat!(
            "mov rdx, ",
            limb!($a, $i),
            "\n",
            "mulx ",
            $dst_hi,
            ", ",
            $dst_lo,
            ", ",
            limb!($b, $j),
            "\n",
        )
    };
}

macro_rules! product {
    (square, mirror, $phase:ident, $src:tt, $i:tt, $j:tt) => {
        ""
    };
    ($mode:ident, $kind:ident, seed_both, [$a:tt, $b:tt], $i:tt, $j:tt) => {
        concat!(
            "xor r9d, r9d\n",
            mulx!($mode, $kind, "r10", "r9", $a, $b, $i, $j),
            "mov r11, r9\n mov r12, r10\n",
        )
    };
    ($mode:ident, $kind:ident, seed_low, [$a:tt, $b:tt], $i:tt, $j:tt) => {
        mulx!($mode, $kind, "r10", "r9", $a, $b, $i, $j)
    };
    ($mode:ident, $kind:ident, seed_high, [$a:tt, $b:tt], $i:tt, $j:tt) => {
        mulx!($mode, $kind, "r12", "r11", $a, $b, $i, $j)
    };
    ($mode:ident, $kind:ident, $phase:ident, [$a:tt, $b:tt], $i:tt, $j:tt) => {
        concat!(
            mulx!($mode, $kind, "r13", "r14", $a, $b, $i, $j),
            accumulate!($phase),
            "\n",
        )
    };
}

// The (i, j) pairs in each four-by-four convolution column. Squaring
// doubles each off-diagonal term and skips its mirror.
macro_rules! column {
    ($mode:ident, $phase:ident, $src:tt, $k:tt) => {
        column!($mode, $phase, $phase, $src, $k)
    };
    ($mode:ident, $first:ident, $phase:ident, $src:tt, 0) => {
        product!($mode, diagonal, $first, $src, 0, 0)
    };
    ($mode:ident, $first:ident, $phase:ident, $src:tt, 1) => {
        concat!(
            product!($mode, off_diag, $first, $src, 0, 1),
            product!($mode, mirror, $phase, $src, 1, 0)
        )
    };
    ($mode:ident, $first:ident, $phase:ident, $src:tt, 2) => {
        concat!(
            product!($mode, off_diag, $first, $src, 0, 2),
            product!($mode, diagonal, $phase, $src, 1, 1),
            product!($mode, mirror, $phase, $src, 2, 0)
        )
    };
    ($mode:ident, $first:ident, $phase:ident, $src:tt, 3) => {
        concat!(
            product!($mode, off_diag, $first, $src, 0, 3),
            product!($mode, off_diag, $phase, $src, 1, 2),
            product!($mode, mirror, $phase, $src, 2, 1),
            product!($mode, mirror, $phase, $src, 3, 0)
        )
    };
    ($mode:ident, $first:ident, $phase:ident, $src:tt, 4) => {
        concat!(
            product!($mode, off_diag, $first, $src, 1, 3),
            product!($mode, diagonal, $phase, $src, 2, 2),
            product!($mode, mirror, $phase, $src, 3, 1)
        )
    };
    ($mode:ident, $first:ident, $phase:ident, $src:tt, 5) => {
        concat!(
            product!($mode, off_diag, $first, $src, 2, 3),
            product!($mode, mirror, $phase, $src, 3, 2)
        )
    };
    ($mode:ident, $first:ident, $phase:ident, $src:tt, 6) => {
        product!($mode, diagonal, $first, $src, 3, 3)
    };
}

// Keep the raw low words in XMM registers until all input limbs have
// been read. Each result limb is then stored exactly once, at scalar width.
macro_rules! save_pair {
    ($low:literal, $high:literal) => {
        concat!("movq ", $low, ", r9\n movq ", $high, ", r11\n")
    };
}

macro_rules! add_radix_carries {
    () => {
        "movq r14, xmm0
         movq r13, xmm1
         add r9, r14
         adc r10, 0
         add r11, r13
         adc r12, 0"
    };
}

macro_rules! next_radix_carries {
    () => {
        "shrd r9, r10, 52
         shrd r11, r12, 52
         movq xmm0, r9
         movq xmm1, r11"
    };
}

macro_rules! column_pair {
    ($mode:ident, $p:tt, $q:tt, $r:tt, 3, 7) => {
        concat!(
            column!($mode, seed_low, q_low, $q, 3),
            column!($mode, seed_high, high, $r, 3),
            column!($mode, p_low, $p, 3),
        )
    };
    ($mode:ident, $p:tt, $q:tt, $r:tt, $k:tt, $k4:tt) => {
        concat!(
            column!($mode, seed_both, r_high, $r, $k4),
            column!($mode, q_low, $q, $k),
            column!($mode, high, $q, $k4),
            column!($mode, high, $r, $k),
            column!($mode, p_low, $p, $k),
            column!($mode, p_high, $p, $k4),
        )
    };
}

macro_rules! streaming_product {
    ($mode:ident, $p:tt, $q:tt, $r:tt) => {
        concat!(
            column_pair!($mode, $p, $q, $r, 0, 4),
            save_pair!("xmm2", "xmm3"),
            next_radix_carries!(),
            "\n",
            column_pair!($mode, $p, $q, $r, 1, 5),
            add_radix_carries!(),
            "\n",
            save_pair!("xmm4", "xmm5"),
            next_radix_carries!(),
            "\n",
            column_pair!($mode, $p, $q, $r, 2, 6),
            add_radix_carries!(),
            "\n",
            save_pair!("xmm6", "xmm7"),
            next_radix_carries!(),
            "\n",
            column_pair!($mode, $p, $q, $r, 3, 7),
            add_radix_carries!(),
            "\n",
            "movq rax, xmm8
             mov r8d, {radix}
             bzhi r14, r9, r8
             bzhi r13, r11, r8
             mov [rax + 24], r14
             mov [rax + 56], r13
             shrd r9, r10, 52
             shrd r11, r12, 52

             movq r14, xmm2
             movq r13, xmm3
             bzhi r14, r14, r8
             bzhi r13, r13, r8\n",
            // Fold the outgoing carries q3*t + q7*t^2 = q7 + (q3+q7)*t.
            // Each q is below 2^63. In the last pair q3 < 513*B and
            // q7 < 1025*B, so the sums below fit in 64 bits. The final
            // shift adds less than 2^12 to limbs 1 and 5.
            "add r9, r11
             add r11, r14
             add r9, r13
             bzhi r14, r11, r8
             bzhi r13, r9, r8
             mov [rax], r14
             mov [rax + 32], r13
             shr r11, 52
             shr r9, 52
             movq r14, xmm4
             movq r13, xmm5
             bzhi r14, r14, r8
             bzhi r13, r13, r8
             add r11, r14
             add r9, r13
             mov [rax + 8], r11
             mov [rax + 40], r9
             movq r9, xmm6
             movq r11, xmm7
             bzhi r9, r9, r8
             bzhi r11, r11, r8
             mov [rax + 16], r9
             mov [rax + 48], r11",
        )
    };
}

macro_rules! half_sum {
    ($src:ident, $index:literal, $reg:ident) => {
        concat!(
            "mov ",
            stringify!($reg),
            ", ",
            limb!([$src, 0], $index),
            "\n",
            "add ",
            stringify!($reg),
            ", ",
            limb!([$src, 4], $index),
            "\n",
        )
    };
}

macro_rules! square_product {
    () => {
        concat!(
            half_sum!(rdi, 0, rcx),
            half_sum!(rdi, 1, rsi),
            half_sum!(rdi, 2, rax),
            half_sum!(rdi, 3, r8),
            streaming_product!(
                square,
                [[rdi, 0], [rdi, 0]],
                [[rdi, 4], [rdi, 4]],
                [square_sums, square_sums]
            ),
        )
    };
}

#[inline(never)]
#[target_feature(enable = "bmi2,adx")]
#[allow(unsafe_code)]
unsafe fn mul_into(a: &[u64; 8], b: &[u64; 8], out: *mut u64) {
    let mut sums = core::mem::MaybeUninit::<[u64; 6]>::uninit();
    // SAFETY: BMI2 and ADX are enabled. The template writes each scalar
    // scratch word before reading it and initializes all eight output limbs.
    unsafe {
        core::arch::asm!(
            "movq xmm8, rax",
            half_sum!(rdi, 0, r9),
            half_sum!(rdi, 1, r10),
            half_sum!(rdi, 2, r11),
            half_sum!(rdi, 3, r12),
            "mov [rcx], r9",
            "mov [rcx + 8], r10",
            "mov [rcx + 16], r11",
            "mov [rcx + 24], r12",
            half_sum!(rsi, 0, rax),
            half_sum!(rsi, 1, r8),
            half_sum!(rsi, 2, r9),
            half_sum!(rsi, 3, r10),
            "mov [rcx + 32], r9",
            "mov [rcx + 40], r10",
            streaming_product!(mul, [[rdi, 0], [rsi, 0]], [[rdi, 4], [rsi, 4]], [[rcx, 0], mul_rhs_sums]),
            radix = const RADIX,
            in("rdi") a.as_ptr(),
            in("rsi") b.as_ptr(),
            in("rcx") sums.as_mut_ptr(),
            inout("rax") out => _,
            out("r8") _,
            out("r9") _,
            out("r10") _,
            out("r11") _,
            out("r12") _,
            out("r13") _,
            out("r14") _,
            out("rdx") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            options(nostack),
        );
    }
}

#[inline(never)]
#[target_feature(enable = "bmi2,adx")]
#[allow(unsafe_code)]
unsafe fn square_into(a: &[u64; 8], out: *mut u64) {
    // SAFETY: BMI2 and ADX are enabled, and the template reads eight input
    // limbs and initializes all eight output limbs.
    unsafe {
        core::arch::asm!(
            "movq xmm8, rax",
            square_product!(),
            radix = const RADIX,
            in("rdi") a.as_ptr(),
            inout("rax") out => _,
            out("rcx") _,
            out("rsi") _,
            out("r8") _,
            out("r9") _,
            out("r10") _,
            out("r11") _,
            out("r12") _,
            out("r13") _,
            out("r14") _,
            out("rdx") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            options(nostack),
        );
    }
}

impl FeAsm {
    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn square_n(&self, n: usize) -> Self {
        if n == 0 {
            return *self;
        }
        let mut out = core::mem::MaybeUninit::<[u64; 8]>::uninit();
        // SAFETY: The first iteration reads self, and each later iteration
        // reads only the initialized output. The kernel finishes all input
        // reads before any output store. Only the public count controls the
        // branch and the choice of input address.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!(
                "movq xmm8, rax",
                "2:",
                square_product!(),
                "mov rdi, rax",
                "dec r15",
                "jnz 2b",
                radix = const RADIX,
                inout("rdi") self.0.as_ptr() => _,
                inout("rax") out.as_mut_ptr() => _,
                inout("r15") n => _,
                out("rcx") _,
                out("rsi") _,
                out("r8") _,
                out("r9") _,
                out("r10") _,
                out("r11") _,
                out("r12") _,
                out("r13") _,
                out("r14") _,
                out("rdx") _,
                out("xmm0") _,
                out("xmm1") _,
                out("xmm2") _,
                out("xmm3") _,
                out("xmm4") _,
                out("xmm5") _,
                out("xmm6") _,
                out("xmm7") _,
                out("xmm8") _,
                options(nostack),
            );
            Self(out.assume_init())
        }
    }
}

impl Loose {
    #[inline]
    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn mul(&self, rhs: &Self) -> FeAsm {
        let mut out = core::mem::MaybeUninit::<[u64; 8]>::uninit();
        // SAFETY: `mul_into` initializes all eight limbs of `out`.
        #[allow(unsafe_code)]
        unsafe {
            mul_into(&self.0, &rhs.0, out.as_mut_ptr().cast());
            FeAsm(out.assume_init())
        }
    }

    #[inline]
    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn square(&self) -> FeAsm {
        let mut out = core::mem::MaybeUninit::<[u64; 8]>::uninit();
        // SAFETY: `square_into` initializes all eight limbs of `out`.
        #[allow(unsafe_code)]
        unsafe {
            square_into(&self.0, out.as_mut_ptr().cast());
            FeAsm(out.assume_init())
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn mul_to(&self, rhs: &Self, out: &mut FeAsm) {
        // SAFETY: The exclusive output contains eight limbs and cannot alias an input.
        #[allow(unsafe_code)]
        unsafe {
            mul_into(&self.0, &rhs.0, out.0.as_mut_ptr());
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn square_to(&self, out: &mut FeAsm) {
        // SAFETY: The exclusive output contains eight limbs and cannot alias the input.
        #[allow(unsafe_code)]
        unsafe {
            square_into(&self.0, out.0.as_mut_ptr());
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn mul_small(&self, c: u16) -> FeAsm {
        let mut out = core::mem::MaybeUninit::<FeAsm>::uninit();
        // SAFETY: The target features enable MULX. The template reads only the
        // input limbs, initializes every output limb before reading it, and uses
        // distinct input and output buffers. All scratch registers and flags are
        // clobbered explicitly.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!(
                // Multiplication by c << 12 puts the radix carry in the high half.
                // Each limb receives only the previous product's carry, with the
                // final carry folded into limbs 0 and 4. Each carry is less
                // than 8*c for c > 0, so even their sum is below 2^20.
                "mulx r9, r11, [rdi]
                 shr r11, 12
                 mulx r10, r8, [rdi + 8]
                 shr r8, 12
                 add r8, r9
                 mov [rax + 8], r8
                 mulx r9, r8, [rdi + 16]
                 shr r8, 12
                 add r8, r10
                 mov [rax + 16], r8
                 mulx r10, r8, [rdi + 24]
                 shr r8, 12
                 add r8, r9
                 mov [rax + 24], r8
                 mulx r9, r12, [rdi + 32]
                 shr r12, 12
                 add r12, r10
                 mulx r10, r8, [rdi + 40]
                 shr r8, 12
                 add r8, r9
                 mov [rax + 40], r8
                 mulx r9, r8, [rdi + 48]
                 shr r8, 12
                 add r8, r10
                 mov [rax + 48], r8
                 mulx r10, r8, [rdi + 56]
                 shr r8, 12
                 add r8, r9
                 mov [rax + 56], r8
                 add r11, r10
                 mov [rax], r11
                 add r12, r10
                 mov [rax + 32], r12",
                in("rdi") self.0.as_ptr(),
                in("rax") out.as_mut_ptr(),
                in("rdx") u64::from(c) << 12,
                out("r8") _,
                out("r9") _,
                out("r10") _,
                out("r11") _,
                out("r12") _,
                options(nostack),
            );
            out.assume_init()
        }
    }
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn mul_limbs_asm(a: &Limbs, b: &Limbs) -> Limbs {
    let mut out = core::mem::MaybeUninit::<[u64; 8]>::uninit();
    // SAFETY: `mul_into` initializes all eight limbs of `out`.
    #[allow(unsafe_code)]
    unsafe {
        mul_into(a, b, out.as_mut_ptr().cast());
        FeAsm(out.assume_init()).to_limbs()
    }
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn square_limbs_asm(a: &Limbs) -> Limbs {
    let mut out = core::mem::MaybeUninit::<[u64; 8]>::uninit();
    // SAFETY: `square_into` initializes all eight limbs of `out`.
    #[allow(unsafe_code)]
    unsafe {
        square_into(a, out.as_mut_ptr().cast());
        FeAsm(out.assume_init()).to_limbs()
    }
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn mul_small_limbs_asm(a: &Limbs, c: u16) -> Limbs {
    Loose(*a).mul_small(c).to_limbs()
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn invert_limbs_asm(a: &Limbs) -> Limbs {
    FeAsm::from_limbs(*a).invert().to_limbs()
}

#[cfg(test)]
mod tests {
    use super::*;

    const SMALL_FACTORS: [u16; 5] = [0, 1, 44875, 44876, u16::MAX];
    const MAX_LOOSE: u64 = LOOSE_BOUND - 1;
    const CARRY_CASES: [Limbs; 10] = [
        [0; 8],
        MODULUS,
        [MASK; 8],
        [B; 8],
        [WEAK_BOUND - 1; 8],
        [MAX_LOOSE; 8],
        [MAX_LOOSE, 0, MAX_LOOSE, 0, MAX_LOOSE, 0, MAX_LOOSE, 0],
        [0, MAX_LOOSE, 0, MAX_LOOSE, 0, MAX_LOOSE, 0, MAX_LOOSE],
        [MAX_LOOSE, MAX_LOOSE, MAX_LOOSE, MAX_LOOSE, 0, 0, 0, 0],
        [0, 0, 0, 0, MAX_LOOSE, MAX_LOOSE, MAX_LOOSE, MAX_LOOSE],
    ];

    // Schoolbook convolution, reducing each high monomial using B^8 = B^4 + 1.
    fn reference_mul(a: &Limbs, b: &Limbs) -> Limbs {
        let mut coeff = [0u128; 15];
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                coeff[i + j] += u128::from(x) * u128::from(y);
            }
        }
        for i in (8..15).rev() {
            coeff[i - 8] += coeff[i];
            coeff[i - 4] += coeff[i];
        }
        reference_reduce(core::array::from_fn(|i| coeff[i]))
    }

    fn reference_reduce(mut low: [u128; 8]) -> Limbs {
        loop {
            for i in 0..7 {
                low[i + 1] += low[i] / u128::from(B);
                low[i] %= u128::from(B);
            }
            let carry = low[7] / u128::from(B);
            low[7] %= u128::from(B);
            if carry == 0 {
                break;
            }
            low[0] += carry;
            low[4] += carry;
        }

        let mut out = low.map(|x| x as u64);
        if out.iter().rev().cmp(MODULUS.iter().rev()).is_ge() {
            let mut borrow = 0;
            for (x, p) in out.iter_mut().zip(MODULUS) {
                let sub = p + borrow;
                borrow = u64::from(*x < sub);
                *x = *x + B * borrow - sub;
            }
        }
        out
    }

    fn radix_bytes(limbs: Limbs) -> [u8; 52] {
        let mut bytes = [0; 52];
        for (i, limb) in limbs.into_iter().enumerate() {
            for j in 0..52 {
                let bit = 52 * i + j;
                bytes[bit / 8] |= ((limb >> j) as u8 & 1) << (bit % 8);
            }
        }
        bytes
    }

    #[test]
    fn canonicalization_and_choices() {
        let zero = FeAsm::ZERO.0;
        let one = FeAsm::ONE.0;
        let minus_one = FeAsm::MINUS_ONE.0;
        let mut p_plus_one = MODULUS;
        p_plus_one[4] += 1;
        p_plus_one[..4].fill(0);

        for (input, expected, valid) in [
            (zero, zero, 1),
            (one, one, 1),
            (minus_one, minus_one, 1),
            (MODULUS, zero, 0),
            (p_plus_one, one, 0),
            ([MASK; 8], [0, 0, 0, 0, 1, 0, 0, 0], 0),
        ] {
            let encoded = radix_bytes(input);
            let x = FeAsm::from_bytes_mod_p(&encoded);
            assert_eq!(x.to_limbs(), expected);
            assert_eq!(x.to_bytes(), radix_bytes(expected));
            assert_eq!(x.ct_eq(&FeAsm(expected)), 1);
            assert_eq!(x.is_zero(), u64::from(expected == zero));
            assert_eq!(x.is_negative(), expected[0] & 1);
            let (parsed, canonical) = FeAsm::from_bytes_canonical(&encoded);
            assert_eq!(canonical, valid);
            assert_eq!(parsed.0, if valid == 1 { expected } else { zero });
        }

        let mut two_p_minus_one = TWO_P;
        two_p_minus_one[0] -= 1;
        assert_eq!(Loose(two_p_minus_one).weak_reduce().to_limbs(), minus_one);
        for a in CARRY_CASES {
            let reduced = Loose(a).weak_reduce();
            assert!(reduced.0.iter().all(|&x| x < WEAK_BOUND));
            assert_eq!(reduced.to_limbs(), reference_reduce(a.map(u128::from)));
            if a.iter().all(|&x| x < WEAK_BOUND) {
                assert_eq!(FeAsm(a).to_limbs(), reference_reduce(a.map(u128::from)));
            }

            for choice in [0, 1] {
                let mut a = reduced;
                let mut b = FeAsm::ONE;
                FeAsm::conditional_swap(&mut a, &mut b, choice);
                assert_eq!(a.0, FeAsm::select(&reduced, &FeAsm::ONE, choice).0);
                assert_eq!(b.0, FeAsm::select(&FeAsm::ONE, &reduced, choice).0);
                a.conditional_negate(choice);
                assert!(a.0.iter().all(|&x| x < WEAK_BOUND));
                assert_eq!(
                    a.to_limbs(),
                    if choice == 0 {
                        reduced.to_limbs()
                    } else {
                        minus_one
                    }
                );
            }
        }
    }

    #[test]
    fn field_entry_points_against_reference() {
        let Some(backend) = crate::require_test_asm() else {
            return;
        };
        let limbs = CARRY_CASES.map(|x| reference_reduce(x.map(u128::from)));
        for a in limbs {
            for b in limbs {
                assert_eq!(backend.field_mul_limbs(&a, &b), reference_mul(&a, &b));
            }
            assert_eq!(backend.field_square_limbs(&a), reference_mul(&a, &a));
            for c in SMALL_FACTORS {
                let c_limbs = FeAsm::from_u64(c.into()).0;
                assert_eq!(
                    backend.field_mul_small_limbs(&a, c),
                    reference_mul(&a, &c_limbs)
                );
            }
            let inv = backend.field_invert_limbs(&a);
            if a == FeAsm::ZERO.0 {
                assert_eq!(inv, a);
            } else {
                assert_eq!(reference_mul(&a, &inv), FeAsm::ONE.0);
            }
        }
    }

    #[test]
    fn bounded_kernels_against_reference() {
        if crate::require_test_asm().is_none() {
            return;
        }
        // SAFETY: The test checked BMI2 and ADX support above.
        #[expect(unsafe_code)]
        unsafe {
            loose_products_and_weak_bounds();
            square_depth_and_sqrt_ratio();
            inversion_matches_fermat();
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    fn inversion_matches_fermat() {
        let mut state = 0x7b35_ed6b_ff83_6466u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let weak_cases = CARRY_CASES.map(|limbs| Loose(limbs).weak_reduce());
        let random = (0..128).map(|_| FeAsm(core::array::from_fn(|_| next() & MASK)));
        for value in weak_cases.into_iter().chain([FeAsm(MODULUS)]).chain(random) {
            let value = &value;
            let fermat = value.pow_p_minus_3_div_4().square_n(2).mul(value);
            assert_eq!(value.invert().to_limbs(), fermat.to_limbs());
        }
        assert_eq!(FeAsm::ZERO.invert().to_bytes(), [0; 52]);
        assert_eq!(FeAsm(MODULUS).invert().to_bytes(), [0; 52]);
    }

    #[target_feature(enable = "bmi2,adx")]
    fn loose_products_and_weak_bounds() {
        fn check(result: FeAsm, expected: Limbs) {
            assert!(result.0.iter().all(|&x| x < WEAK_BOUND));
            assert_eq!(result.to_limbs(), expected);
        }

        for a in CARRY_CASES {
            let loose = Loose(a);
            for b in CARRY_CASES {
                check(loose.mul(&Loose(b)), reference_mul(&a, &b));
            }
            check(loose.square(), reference_mul(&a, &a));
            for c in SMALL_FACTORS {
                check(
                    loose.mul_small(c),
                    reference_mul(&a, &FeAsm::from_u64(c.into()).0),
                );
            }
        }

        let mut seed = 0x3972_b477_b28a_c88f_u64;
        let mut limb = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed & MAX_LOOSE
        };
        for _ in 0..128 {
            let a = core::array::from_fn(|_| limb());
            let b = core::array::from_fn(|_| limb());
            check(Loose(a).mul(&Loose(b)), reference_mul(&a, &b));
            check(Loose(a).square(), reference_mul(&a, &a));
            let c = limb() as u16;
            check(
                Loose(a).mul_small(c),
                reference_mul(&a, &FeAsm::from_u64(c.into()).0),
            );
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    fn square_depth_and_sqrt_ratio() {
        for limbs in CARRY_CASES {
            // Exercise loose first inputs directly at the kernel boundary.
            // At depth zero the weak wrapper must preserve its input exactly.
            let start = FeAsm(limbs);
            if limbs.iter().all(|&x| x < WEAK_BOUND) {
                assert_eq!(start.square_n(0).0, limbs);
            }
            let mut expected = reference_reduce(limbs.map(u128::from));
            for depth in 1..=207 {
                expected = reference_mul(&expected, &expected);
                if [1, 2, 3, 25, 103, 207].contains(&depth) {
                    let result = start.square_n(depth);
                    assert!(result.0.iter().all(|&x| x < WEAK_BOUND));
                    assert_eq!(result.to_limbs(), expected);
                }
            }
        }

        let four = FeAsm::from_u64(4);
        let nine = FeAsm::from_u64(9);
        for (u, v, expected, check_root) in [
            (nine, four, 1, true),
            (nine.neg().weak_reduce(), four, 0, true),
            (FeAsm::ZERO, FeAsm::ONE, 1, false),
            (FeAsm::ONE, FeAsm::ZERO, 0, false),
            (FeAsm::ZERO, FeAsm::ZERO, 0, false),
        ] {
            let (is_square, root) = FeAsm::sqrt_ratio_m1(&u, &v);
            assert_eq!(is_square, expected);
            assert!(root.0.iter().all(|&x| x < WEAK_BOUND));
            assert_eq!(root.is_negative(), 0);
            if check_root {
                let u = if expected == 1 {
                    u
                } else {
                    u.neg().weak_reduce()
                };
                let square = reference_mul(&root.0, &root.0);
                assert_eq!(reference_mul(&square, &v.0), u.to_limbs());
            } else {
                assert_eq!(root.to_limbs(), FeAsm::ZERO.0);
            }
        }
    }
}
