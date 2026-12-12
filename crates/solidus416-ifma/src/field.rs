//! Packed field arithmetic modulo `2^416 - 2^208 - 1`.

use subtle::{Choice, ConditionallySelectable};

use super::simd::{Vec4, Vec8};

pub(crate) const MASK: u64 = (1 << 52) - 1;
const MODULUS: Limbs = [MASK, MASK, MASK, MASK, MASK - 1, MASK, MASK, MASK];
pub(crate) type Limbs = [u64; 8];
pub(crate) const ZERO: Limbs = [0; 8];
pub(crate) const ONE: Limbs = [1, 0, 0, 0, 0, 0, 0, 0];

// One implementation of the field formulas, instantiated for each lane width.
macro_rules! field {
    ($name:ident, $vec:ident, $width:literal, $align:literal, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy)]
        #[repr(C, align($align))]
        pub struct $name([$vec; 8]);

        impl $name {
            with_features! {
                /// Packs lane-major radix-2^52 digits, using the low 52 bits of each digit.
                #[inline]
                pub fn pack(lanes: &[[u64; 8]; $width]) -> Self {
                    let mut result = Self::pack_limbs(lanes);
                    let mask = $vec::splat(MASK);
                    let mut i = 0;
                    while i < 8 {
                        result.0[i] = result.0[i].and(mask);
                        i += 1;
                    }
                    result
                }
            }

            // Internal callers supply limbs already below 2^52.
            with_features! {
                #[inline]
                pub(crate) fn pack_limbs(lanes: &[[u64; 8]; $width]) -> Self {
                    let mut limbs = [$vec::ZERO; 8];
                    let mut i = 0;
                    while i < 8 {
                        let mut column = [0; $width];
                        let mut lane = 0;
                        while lane < $width {
                            column[lane] = lanes[lane][i];
                            lane += 1;
                        }
                        limbs[i] = $vec::from_array(column);
                        i += 1;
                    }
                    Self(limbs)
                }
            }

            with_features! {
                /// Returns the lane-major radix-2^52 digits of the weakly reduced values.
                #[inline]
                pub fn unpack(&self) -> [[u64; 8]; $width] {
                    let mut lanes = [[0; 8]; $width];
                    let mut i = 0;
                    while i < 8 {
                        let column = self.0[i].to_array();
                        let mut lane = 0;
                        while lane < $width {
                            lanes[lane][i] = column[lane];
                            lane += 1;
                        }
                        i += 1;
                    }
                    lanes
                }
            }

            with_features! {
                /// Decodes one little-endian field element per lane.
                pub fn from_bytes_mod_p(bytes: &[[u8; 52]; $width]) -> Self {
                    let mut limbs = [ZERO; $width];
                    let mut lane = 0;
                    while lane < $width {
                        limbs[lane] = decode_limbs(&bytes[lane]);
                        lane += 1;
                    }
                    Self::pack_limbs(&limbs)
                }
            }

            with_features! {
                /// Encodes the canonical little-endian representative of each lane.
                pub fn to_bytes(&self) -> [[u8; 52]; $width] {
                    let limbs = self.unpack();
                    let mut bytes = [[0; 52]; $width];
                    let mut lane = 0;
                    while lane < $width {
                        bytes[lane] = encode_limbs(&canonical_limbs(&limbs[lane]));
                        lane += 1;
                    }
                    bytes
                }
            }

            with_features! {
                /// Returns the lane-wise sum modulo the field prime.
                #[inline]
                pub fn add(&self, rhs: &Self) -> Self {
                    let mut limbs = [$vec::ZERO; 8];
                    let mut i = 0;
                    while i < 8 {
                        limbs[i] = self.0[i].add(rhs.0[i]);
                        i += 1;
                    }
                    Self::carry_reduce_u64(limbs)
                }
            }

            with_features! {
                /// Returns the lane-wise difference modulo the field prime.
                #[inline]
                pub fn sub(&self, rhs: &Self) -> Self {
                    let mut limbs = [$vec::ZERO; 8];
                    let mut i = 0;
                    while i < 8 {
                        limbs[i] = self.0[i].add($vec::splat(2 * MODULUS[i])).sub(rhs.0[i]);
                        i += 1;
                    }
                    Self::carry_reduce_u64(limbs)
                }
            }

            with_features! {
                /// Doubles each lane modulo the field prime.
                #[inline]
                pub fn double(&self) -> Self {
                    self.add(self)
                }
            }

            with_features! {
                /// Negates each lane modulo the field prime.
                #[inline]
                pub fn neg(&self) -> Self {
                    Self([$vec::ZERO; 8]).sub(self)
                }
            }

            with_features! {
                /// Returns the lane-wise product modulo the field prime.
                #[inline(never)]
                pub fn mul(&self, rhs: &Self) -> Self {
                    let (sa, ca) = Self::sum_halves(&self.0);
                    let (sb, cb) = Self::sum_halves(&rhs.0);
                    let low = Self::mul4(&self.0, &rhs.0, 0);
                    let high = Self::mul4(&self.0, &rhs.0, 4);
                    let sum = Self::mul4(&sa, &sb, 0);
                    Self::karatsuba_reduce(&low, &high, sum, &sa, &sb, ca, cb)
                }
            }

            with_features! {
                /// Squares each lane modulo the field prime.
                #[inline(never)]
                pub fn square(&self) -> Self {
                    let (sa, ca) = Self::sum_halves(&self.0);
                    let low = Self::sqr4(&self.0, 0);
                    let high = Self::sqr4(&self.0, 4);
                    let sum = Self::sqr4(&sa, 0);
                    Self::karatsuba_reduce(&low, &high, sum, &sa, &sa, ca, ca)
                }
            }

            with_features! {
                /// Multiplies every lane by the same 32-bit unsigned integer.
                #[inline]
                pub fn mul_small(&self, k: u32) -> Self {
                    let k = $vec::splat(u64::from(k));
                    let mut limbs = [$vec::ZERO; 8];
                    let mut hi = $vec::ZERO;
                    let mut i = 0;
                    while i < 8 {
                        limbs[i] = $vec::madd52lo(hi, self.0[i], k);
                        hi = $vec::madd52hi($vec::ZERO, self.0[i], k);
                        i += 1;
                    }
                    // The last high half has weight B^8 = 1 + B^4 modulo p.
                    limbs[0] = limbs[0].add(hi);
                    limbs[4] = limbs[4].add(hi);
                    Self::carry_reduce_u64(limbs)
                }
            }

            with_features! {
                #[inline(always)]
                fn sum_halves(a: &[$vec; 8]) -> ([$vec; 4], $vec) {
                    let mask = $vec::splat(MASK);
                    let mut limbs = [$vec::ZERO; 4];
                    let mut carry = $vec::ZERO;
                    let mut i = 0;
                    while i < 4 {
                        let sum = a[i].add(a[i + 4]).add(carry);
                        limbs[i] = sum.and(mask);
                        carry = sum.shr52();
                        i += 1;
                    }
                    (limbs, carry)
                }
            }

            // Each column receives at most seven contributions below B.
            with_features! {
                #[inline(always)]
                fn mul4<const N: usize>(a: &[$vec; N], b: &[$vec; N], offset: usize) -> [$vec; 8] {
                    let mut columns = [$vec::ZERO; 8];
                    let mut i = 0;
                    while i < 4 {
                        let mut j = 0;
                        while j < 4 {
                            let x = a[offset + i];
                            let y = b[offset + j];
                            columns[i + j] = $vec::madd52lo(columns[i + j], x, y);
                            columns[i + j + 1] = $vec::madd52hi(columns[i + j + 1], x, y);
                            j += 1;
                        }
                        i += 1;
                    }
                    columns
                }
            }

            with_features! {
                #[inline(always)]
                fn sqr4<const N: usize>(a: &[$vec; N], offset: usize) -> [$vec; 8] {
                    let mut columns = [$vec::ZERO; 8];
                    let mut i = 0;
                    while i < 4 {
                        let mut j = i + 1;
                        while j < 4 {
                            let x = a[offset + i];
                            let y = a[offset + j];
                            columns[i + j] = $vec::madd52lo(columns[i + j], x, y);
                            columns[i + j + 1] = $vec::madd52hi(columns[i + j + 1], x, y);
                            j += 1;
                        }
                        i += 1;
                    }
                    i = 0;
                    while i < 8 {
                        columns[i] = columns[i].add(columns[i]);
                        i += 1;
                    }
                    i = 0;
                    while i < 4 {
                        let x = a[offset + i];
                        columns[2 * i] = $vec::madd52lo(columns[2 * i], x, x);
                        columns[2 * i + 1] = $vec::madd52hi(columns[2 * i + 1], x, x);
                        i += 1;
                    }
                    columns
                }
            }

            with_features! {
                #[inline(always)]
                fn karatsuba_reduce(
                    low: &[$vec; 8],
                    high: &[$vec; 8],
                    mut sum: [$vec; 8],
                    sa: &[$vec; 4],
                    sb: &[$vec; 4],
                    ca: $vec,
                    cb: $vec,
                ) -> Self {
                    let mask_a = $vec::mask_from_bit(ca);
                    let mask_b = $vec::mask_from_bit(cb);
                    let mut i = 0;
                    while i < 4 {
                        sum[i + 4] = sum[i + 4].add(mask_a.and(sb[i])).add(mask_b.and(sa[i]));
                        i += 1;
                    }

                    // L + H + B^4(S - L), with B^8 congruent to 1 + B^4.
                    // The biases 16p exceed each subtracted column. The
                    // upper half of L cancels at weights B^4 through B^7.
                    let mut limbs = [$vec::ZERO; 8];
                    i = 0;
                    while i < 4 {
                        limbs[i] = $vec::splat(16 * MODULUS[i])
                            .add(low[i])
                            .add(high[i])
                            .add(sum[i + 4])
                            .sub(low[i + 4]);
                        limbs[i + 4] = $vec::splat(16 * MODULUS[i + 4])
                            .add(high[i + 4])
                            .add(sum[i])
                            .add(sum[i + 4])
                            .sub(low[i]);
                        i += 1;
                    }

                    // The carry product has weight B^12 = 1 + 2*B^4 mod p.
                    // Every resulting column is below 44*B.
                    let s8 = ca.and(cb);
                    limbs[0] = limbs[0].add(s8);
                    limbs[4] = limbs[4].add(s8.add(s8));
                    Self::carry_reduce_u64(limbs)
                }
            }

            // The same two passes and pre-fold as Solidus416's u64 reducer.
            // For inputs below 2^60, the first pass carries out at most one
            // and the second pass cannot carry out.
            with_features! {
                #[inline(always)]
                fn carry_reduce_u64(mut limbs: [$vec; 8]) -> Self {
                    let mask = $vec::splat(MASK);
                    let top = limbs[7].shr52();
                    limbs[7] = limbs[7].and(mask);
                    limbs[0] = limbs[0].add(top);
                    limbs[4] = limbs[4].add(top);

                    let mut carry = $vec::ZERO;
                    let mut i = 0;
                    while i < 8 {
                        let wide = limbs[i].add(carry);
                        limbs[i] = wide.and(mask);
                        carry = wide.shr52();
                        i += 1;
                    }
                    limbs[0] = limbs[0].add(carry);
                    limbs[4] = limbs[4].add(carry);

                    carry = $vec::ZERO;
                    i = 0;
                    while i < 8 {
                        let wide = limbs[i].add(carry);
                        limbs[i] = wide.and(mask);
                        carry = wide.shr52();
                        i += 1;
                    }
                    Self(limbs)
                }
            }

            with_features! {
                fn square_n(&self, n: usize) -> Self {
                    let mut result = *self;
                    let mut i = 0;
                    while i < n {
                        result = result.square();
                        i += 1;
                    }
                    result
                }
            }

            with_features! {
                /// Raises each lane to `(p - 3) / 4 = 2^414 - 2^206 - 1`.
                pub(crate) fn pow_p_minus_3_div_4(&self) -> Self {
                    // xN = self^(2^N - 1). Appending M ones is xN^(2^M) * xM.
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
            }

            with_features! {
                /// Inverts each lane, mapping a zero lane to zero.
                pub fn invert(&self) -> Self {
                    self.pow_p_minus_3_div_4().square_n(2).mul(self)
                }
            }
        }
    };
}

field!(
    Fe4,
    Vec4,
    4,
    32,
    "Four field elements in radix-2^52 structure-of-arrays layout."
);
field!(
    Fe8,
    Vec8,
    8,
    64,
    "Eight field elements in radix-2^52 structure-of-arrays layout."
);

impl Fe8 {
    pub(crate) const ZERO: Self = Self([Vec8::ZERO; 8]);
    pub(crate) const ONE: Self = Self::splat(&ONE);

    pub(crate) const fn splat(limbs: &Limbs) -> Self {
        Self([
            Vec8::splat(limbs[0]),
            Vec8::splat(limbs[1]),
            Vec8::splat(limbs[2]),
            Vec8::splat(limbs[3]),
            Vec8::splat(limbs[4]),
            Vec8::splat(limbs[5]),
            Vec8::splat(limbs[6]),
            Vec8::splat(limbs[7]),
        ])
    }

    with_features! {
        #[inline]
        pub(crate) fn select(a: &Self, b: &Self, mask: Vec8) -> Self {
            let mut limbs = [Vec8::ZERO; 8];
            let mut i = 0;
            while i < 8 {
                limbs[i] = Vec8::select(a.0[i], b.0[i], mask);
                i += 1;
            }
            Self(limbs)
        }
    }

    with_features! {
        #[inline]
        pub(crate) fn conditional_swap(a: &mut Self, b: &mut Self, mask: Vec8) {
            let left = Self::select(a, b, mask);
            *b = Self::select(b, a, mask);
            *a = left;
        }
    }
}

// The scalar coordinates in the intra-point paths use the same limb invariant.
with_features! {
    #[inline]
    pub(crate) fn add_limbs(a: &Limbs, b: &Limbs) -> Limbs {
        let mut limbs = ZERO;
        let mut i = 0;
        while i < 8 {
            limbs[i] = a[i].wrapping_add(b[i]);
            i += 1;
        }
        carry_reduce_limbs(limbs)
    }
}
portable_only! {
with_features! {
    #[inline]
    pub(crate) fn sub_limbs(a: &Limbs, b: &Limbs) -> Limbs {
        let mut limbs = ZERO;
        let mut i = 0;
        while i < 8 {
            limbs[i] = a[i].wrapping_add(2 * MODULUS[i]).wrapping_sub(b[i]);
            i += 1;
        }
        carry_reduce_limbs(limbs)
    }
}
}
// Scalar-only small product for the intra-point formulas.
with_features! {
    #[inline]
    pub(crate) fn mul_small_limbs(a: &Limbs, k: u32) -> Limbs {
        let mut limbs = ZERO;
        let mut high = 0;
        let mut i = 0;
        while i < 8 {
            let product = u128::from(a[i]).wrapping_mul(u128::from(k));
            limbs[i] = (product as u64 & MASK).wrapping_add(high);
            high = (product >> 52) as u64;
            i += 1;
        }
        limbs[0] = limbs[0].wrapping_add(high);
        limbs[4] = limbs[4].wrapping_add(high);
        carry_reduce_limbs(limbs)
    }
}

with_features! {
    #[inline]
    fn carry_reduce_limbs(mut limbs: Limbs) -> Limbs {
        let top = limbs[7] >> 52;
        limbs[7] &= MASK;
        limbs[0] = limbs[0].wrapping_add(top);
        limbs[4] = limbs[4].wrapping_add(top);

        let mut carry = 0;
        let mut i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & MASK;
            carry = wide >> 52;
            i += 1;
        }
        limbs[0] = limbs[0].wrapping_add(carry);
        limbs[4] = limbs[4].wrapping_add(carry);

        carry = 0;
        i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & MASK;
            carry = wide >> 52;
            i += 1;
        }
        limbs
    }
}

with_features! {
    #[inline]
    pub(crate) fn select_limbs(a: &Limbs, b: &Limbs, choice: Choice) -> Limbs {
        let mut limbs = ZERO;
        let mut i = 0;
        while i < 8 {
            limbs[i] = u64::conditional_select(&a[i], &b[i], choice);
            i += 1;
        }
        limbs
    }
}

with_features! {
    fn canonical_limbs(limbs: &Limbs) -> Limbs {
        let mut difference = ZERO;
        let mut borrow = 0;
        let mut i = 0;
        while i < 8 {
            let limb = limbs[i].wrapping_sub(MODULUS[i].wrapping_add(borrow));
            borrow = limb >> 63;
            difference[i] = limb & MASK;
            i += 1;
        }
        select_limbs(&difference, limbs, Choice::from(borrow as u8))
    }
}

with_features! {
    #[inline]
    pub(crate) fn decode_limbs(bytes: &[u8; 52]) -> Limbs {
        let mut limbs = ZERO;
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
        limbs
    }
}

with_features! {
    #[inline]
    fn encode_limbs(limbs: &Limbs) -> [u8; 52] {
        let mut bytes = [0; 52];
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
}

with_features! {
    #[inline]
    pub(crate) fn invert_limbs(limbs: &Limbs) -> Limbs {
        Fe4::pack_limbs(&[*limbs, ZERO, ZERO, ZERO]).invert().unpack()[0]
    }
}

with_features! {
    #[inline]
    pub(crate) fn mul_limbs(a: &Limbs, b: &Limbs) -> Limbs {
        Fe4::pack_limbs(&[*a, ZERO, ZERO, ZERO])
            .mul(&Fe4::pack_limbs(&[*b, ZERO, ZERO, ZERO]))
            .unpack()[0]
    }
}

with_features! {
    #[inline]
    pub(crate) fn to_bytes(limbs: &Limbs) -> [u8; 52] {
        encode_limbs(&canonical_limbs(limbs))
    }
}

avx512_only! {
    include!("avx512/field_ext.rs");
}
