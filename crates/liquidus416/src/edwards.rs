//! Liquidus416 Edwards points, canonical encoding, and hash-to-curve.

use crate::{FieldElement, Scalar, shake256::expand_message_xof};
use core::{
    fmt,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

mod basepoint_tables;
use basepoint_tables::{BASEPOINT_COMB, BASEPOINT_ODD, GENERATOR, GENERATOR_T, ORDER_CHAIN};

const BYTE_LEN: usize = 52;
const SCALAR_BITS: usize = 412;
const WNAF_BITS: usize = SCALAR_BITS + 1;
const COMB_ROWS: usize = 14;
const COMB_TEETH: usize = 6;
const COMB_COUNT: usize = 5;
const COMB_STRIDE: usize = COMB_TEETH * COMB_ROWS;
const WINDOW_BITS: usize = 5;
const SCALAR_WINDOWS: usize = SCALAR_BITS.div_ceil(WINDOW_BITS);

const MONTGOMERY_NEG_A: FieldElement = FieldElement::from_limbs([
    0x532b_e2ed_b73a_8b03,
    0xc1f4_94ce_bad2_a98b,
    0xbeb9_638a_b8d6_3861,
    0x642a_1860_8eb1_ea10,
    0x7c99_df9d_b2d3_4efa,
    0xda43_d1f0_e5e6_098d,
    0x0000_0000_18ff_1baf,
]);

const MONTGOMERY_A_SQUARED: FieldElement = FieldElement::from_limbs([
    0x88e2_e642_7f4c_eae0,
    0xc244_205e_6bec_bb59,
    0xdefa_034e_babc_ecc8,
    0x4da4_4075_5b82_02e0,
    0x24c3_4d8a_85e9_6eac,
    0x6534_017d_f1ae_c63b,
    0x0000_0000_0a97_4bf9,
]);

const MONTGOMERY_B: FieldElement = FieldElement::from_limbs([
    0x532b_e2ed_b73a_8b01,
    0xc1f4_94ce_bad2_a98b,
    0xbeb9_638a_b8d6_3861,
    0x642a_1860_8eb1_ea10,
    0x7c99_df9d_b2d3_4efa,
    0xda43_d1f0_e5e6_098d,
    0x0000_0000_18ff_1baf,
]);

const SQRT_2_DIV_I: FieldElement = FieldElement::from_limbs([
    0x2e17_7c4b_f847_7426,
    0x6838_cd15_cefc_2245,
    0x913b_7e09_4899_7aec,
    0x0ef8_b1a1_f971_042d,
    0xe59f_a2ad_bc18_dab1,
    0xeaa9_9ac1_54f2_4cc3,
    0x0000_0000_0ca8_7ef1,
]);

/// An affine point on the Liquidus416 twisted Edwards curve.
#[derive(Clone, Copy, Debug)]
pub struct AffinePoint {
    x: FieldElement,
    y: FieldElement,
}

/// A point on `-x² + y² = 1 - 12918x²y²` in extended Edwards coordinates.
///
/// The affine coordinates are `(X/Z, Y/Z)`, with `Z` nonzero and `XY = ZT`.
#[derive(Clone, Copy)]
pub struct ExtendedPoint {
    x: FieldElement,
    y: FieldElement,
    z: FieldElement,
    t: FieldElement,
}

#[derive(Clone, Copy)]
struct AffineNiels {
    y_plus_x: FieldElement,
    y_minus_x: FieldElement,
    two_k_xy: FieldElement,
}

#[derive(Clone, Copy, Zeroize)]
struct ProjectiveNiels {
    y_plus_x: FieldElement,
    y_minus_x: FieldElement,
    z2: FieldElement,
    two_k_t: FieldElement,
}

#[derive(Clone, Copy, Zeroize)]
struct ProjectivePoint {
    x: FieldElement,
    y: FieldElement,
    z: FieldElement,
}

// The four factors shared by extended and projective formula outputs.
struct CompletedPoint {
    e: FieldElement,
    f: FieldElement,
    g: FieldElement,
    h: FieldElement,
}

/// A 52-byte encoding of an Edwards point.
///
/// The low 414 bits encode the little-endian affine y coordinate. Bit 414
/// must be zero, and bit 415 encodes the parity of the affine x coordinate.
#[derive(Clone, Copy, Debug, Zeroize)]
pub struct CompressedPoint(pub [u8; BYTE_LEN]);

/// A point in the prime-order subgroup of Liquidus416.
#[derive(Clone, Copy, Debug)]
pub struct SubgroupPoint(ExtendedPoint);

impl AffinePoint {
    /// The additive identity `(0, 1)`.
    pub const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
    };

    /// The specified generator of the prime-order subgroup.
    pub const GENERATOR: Self = GENERATOR;

    /// Returns the affine x coordinate.
    pub const fn x(&self) -> FieldElement {
        self.x
    }

    /// Returns the affine y coordinate.
    pub const fn y(&self) -> FieldElement {
        self.y
    }

    /// Converts this affine point to extended coordinates.
    pub fn to_extended(&self) -> ExtendedPoint {
        ExtendedPoint {
            x: self.x,
            y: self.y,
            z: FieldElement::ONE,
            t: self.x * self.y,
        }
    }

    /// Encodes this point in canonical compressed form.
    pub fn compress(&self) -> CompressedPoint {
        let mut bytes = self.y.to_bytes();
        bytes[BYTE_LEN - 1] |= self.x.is_negative().unwrap_u8() << 7;
        CompressedPoint(bytes)
    }
}

impl AffineNiels {
    const IDENTITY: Self = Self {
        y_plus_x: FieldElement::ONE,
        y_minus_x: FieldElement::ONE,
        two_k_xy: FieldElement::ZERO,
    };

    fn neg(&self) -> Self {
        Self {
            y_plus_x: self.y_minus_x,
            y_minus_x: self.y_plus_x,
            two_k_xy: -self.two_k_xy,
        }
    }

    fn select(table: &[Self; 32], digit: u8) -> Self {
        let mut point = Self::IDENTITY;
        let mut i = 0;
        while i < 32 {
            point.conditional_assign(&table[i], digit.ct_eq(&(i as u8)));
            i += 1;
        }
        point
    }
}

impl ConditionallySelectable for AffineNiels {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            y_plus_x: FieldElement::conditional_select(&a.y_plus_x, &b.y_plus_x, choice),
            y_minus_x: FieldElement::conditional_select(&a.y_minus_x, &b.y_minus_x, choice),
            two_k_xy: FieldElement::conditional_select(&a.two_k_xy, &b.two_k_xy, choice),
        }
    }
}

impl ProjectiveNiels {
    const IDENTITY: Self = Self {
        y_plus_x: FieldElement::ONE,
        y_minus_x: FieldElement::ONE,
        z2: FieldElement::from_u64(2),
        two_k_t: FieldElement::ZERO,
    };

    fn neg(&self) -> Self {
        Self {
            y_plus_x: self.y_minus_x,
            y_minus_x: self.y_plus_x,
            z2: self.z2,
            two_k_t: -self.two_k_t,
        }
    }
}

impl ConditionallySelectable for ProjectiveNiels {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            y_plus_x: FieldElement::conditional_select(&a.y_plus_x, &b.y_plus_x, choice),
            y_minus_x: FieldElement::conditional_select(&a.y_minus_x, &b.y_minus_x, choice),
            z2: FieldElement::conditional_select(&a.z2, &b.z2, choice),
            two_k_t: FieldElement::conditional_select(&a.two_k_t, &b.two_k_t, choice),
        }
    }
}

impl ProjectivePoint {
    const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        z: FieldElement::ONE,
    };

    fn double(&self) -> Self {
        self.double_factors().to_projective()
    }

    fn double_to_extended(&self) -> ExtendedPoint {
        self.double_factors().to_extended()
    }

    fn double_factors(&self) -> CompletedPoint {
        let x2 = self.x.square();
        let y2 = self.y.square();
        let g = y2 - x2;
        CompletedPoint {
            e: (self.x + self.y).square() - x2 - y2,
            f: g - self.z.square().double(),
            g,
            h: -x2 - y2,
        }
    }
}

impl CompletedPoint {
    fn to_projective(&self) -> ProjectivePoint {
        ProjectivePoint {
            x: self.e * self.f,
            y: self.g * self.h,
            z: self.f * self.g,
        }
    }

    fn to_extended(&self) -> ExtendedPoint {
        ExtendedPoint {
            x: self.e * self.f,
            y: self.g * self.h,
            z: self.f * self.g,
            t: self.e * self.h,
        }
    }
}

impl ExtendedPoint {
    /// The additive identity, represented by `(0, 1, 1, 0)`.
    pub const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        z: FieldElement::ONE,
        t: FieldElement::ZERO,
    };

    /// The specified generator of the prime-order subgroup.
    pub const GENERATOR: Self = Self {
        x: GENERATOR.x,
        y: GENERATOR.y,
        z: FieldElement::ONE,
        t: GENERATOR_T,
    };

    /// Adds two points using complete extended Edwards addition.
    pub fn add(&self, rhs: &Self) -> Self {
        self.add_factors(rhs).to_extended()
    }

    fn add_to_projective(&self, rhs: &ProjectiveNiels) -> ProjectivePoint {
        self.add_cached_factors(rhs).to_projective()
    }

    fn add_factors(&self, rhs: &Self) -> CompletedPoint {
        let a = (self.y - self.x) * (rhs.y - rhs.x);
        let b = (self.y + self.x) * (rhs.y + rhs.x);
        let c = (self.t * rhs.t).mul_small(25836);
        let d = (self.z * rhs.z).double();
        Self::finish_add(a, b, c, d)
    }

    #[inline(always)]
    fn add_cached(&self, rhs: &ProjectiveNiels) -> Self {
        self.add_cached_factors(rhs).to_extended()
    }

    #[inline(always)]
    fn add_cached_factors(&self, rhs: &ProjectiveNiels) -> CompletedPoint {
        let a = (self.y - self.x) * rhs.y_minus_x;
        let b = (self.y + self.x) * rhs.y_plus_x;
        let c = self.t * rhs.two_k_t;
        let d = self.z * rhs.z2;
        Self::finish_add(a, b, c, d)
    }

    #[inline(always)]
    fn cached(&self) -> ProjectiveNiels {
        ProjectiveNiels {
            y_plus_x: self.y + self.x,
            y_minus_x: self.y - self.x,
            z2: self.z.double(),
            two_k_t: self.t.mul_small(25836),
        }
    }

    /// Adds an affine point to this extended point.
    pub fn add_affine(&self, rhs: &AffinePoint) -> Self {
        let a = (self.y - self.x) * (rhs.y - rhs.x);
        let b = (self.y + self.x) * (rhs.y + rhs.x);
        let c = (self.t * (rhs.x * rhs.y)).mul_small(25836);
        let d = self.z.double();
        Self::finish_add(a, b, c, d).to_extended()
    }

    fn add_niels(&self, rhs: &AffineNiels) -> Self {
        self.add_niels_factors(rhs).to_extended()
    }

    fn add_niels_to_projective(&self, rhs: &AffineNiels) -> ProjectivePoint {
        self.add_niels_factors(rhs).to_projective()
    }

    fn add_niels_factors(&self, rhs: &AffineNiels) -> CompletedPoint {
        let a = (self.y - self.x) * rhs.y_minus_x;
        let b = (self.y + self.x) * rhs.y_plus_x;
        let c = self.t * rhs.two_k_xy;
        let d = self.z.double();
        Self::finish_add(a, b, c, d)
    }

    fn finish_add(
        a: FieldElement,
        b: FieldElement,
        c: FieldElement,
        d: FieldElement,
    ) -> CompletedPoint {
        CompletedPoint {
            e: b - a,
            f: d + c,
            g: d - c,
            h: b + a,
        }
    }

    /// Doubles this point using four multiplications and four squarings.
    pub fn double(&self) -> Self {
        self.projective().double_to_extended()
    }

    fn double_to_projective(&self) -> ProjectivePoint {
        self.projective().double()
    }

    fn projective(&self) -> ProjectivePoint {
        ProjectivePoint {
            x: self.x,
            y: self.y,
            z: self.z,
        }
    }

    /// Returns the additive inverse of this point.
    pub fn neg(&self) -> Self {
        Self {
            x: -self.x,
            y: self.y,
            z: self.z,
            t: -self.t,
        }
    }

    /// Subtracts `rhs` from this point.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self::add(self, &rhs.neg())
    }

    /// Multiplies this point by the cofactor, four.
    pub fn mul_by_cofactor(&self) -> SubgroupPoint {
        SubgroupPoint(self.double_to_projective().double_to_extended())
    }

    /// Returns whether this point belongs to the prime-order subgroup.
    #[inline(never)] // Keep the public addition-chain loops out of the branchless decoder.
    pub fn is_torsion_free(&self) -> Choice {
        let odd = self.odd_multiples::<8>();
        let mut acc = self.projective();
        let mut i = 0;
        while i < ORDER_CHAIN.len() {
            let (gap, digit) = ORDER_CHAIN[i];
            let mut j = 1;
            while j < usize::from(gap) {
                acc = acc.double();
                j += 1;
            }
            let multiple = Self::signed_multiple(&odd, digit);
            acc = acc.double_to_extended().add_to_projective(&multiple);
            i += 1;
        }
        acc.x.is_zero() & acc.y.ct_eq(&acc.z)
    }

    /// Multiplies this point by the canonical scalar in constant time.
    pub fn mul_scalar(&self, multiplier: &Scalar) -> Self {
        let odd = Zeroizing::new(self.odd_multiples::<16>());
        let bytes = Zeroizing::new(multiplier.to_bytes());
        let mut result = Zeroizing::new(Self::IDENTITY);
        let mut projective = Zeroizing::new(ProjectivePoint::IDENTITY);

        // Recode the scalar plus one if it is even. The 83 windows cover 415
        // bits. Each forces its low bit to one and subtracts 32 if the next
        // window's low bit is zero, canceling the one added at the next position.
        let mut window = SCALAR_WINDOWS;
        while window != 0 {
            window -= 1;
            let bit = window * WINDOW_BITS;
            let byte = bit >> 3;
            // All byte indices and the decision to load a second byte depend
            // only on the public window index.
            let mut chunk = u16::from(bytes[byte]);
            if byte + 1 < BYTE_LEN {
                chunk |= u16::from(bytes[byte + 1]) << 8;
            }
            let unsigned = ((chunk >> (bit & 7)) as u8) & 0x1f;
            let digit = if window == SCALAR_WINDOWS - 1 {
                unsigned | 1
            } else {
                let next = bit + WINDOW_BITS;
                let next_low = (bytes[next >> 3] >> (next & 7)) & 1;
                (unsigned | 1).wrapping_sub((next_low ^ 1) << WINDOW_BITS)
            };
            let sign = digit >> 7;
            let mask = 0u8.wrapping_sub(sign);
            let magnitude = (digit ^ mask).wrapping_add(sign);
            let mut multiple = ProjectiveNiels::IDENTITY;
            let mut i = 0usize;
            while i < 16 {
                multiple.conditional_assign(&odd[i], (magnitude >> 1).ct_eq(&(i as u8)));
                i += 1;
            }
            let negative = multiple.neg();
            multiple.conditional_assign(&negative, Choice::from(sign));
            if window == 0 {
                *result = result.add_cached(&multiple);
            } else {
                *projective = result.add_to_projective(&multiple);
                let mut i = 1;
                while i < WINDOW_BITS {
                    *projective = projective.double();
                    i += 1;
                }
                *result = projective.double_to_extended();
            }
        }

        let negative = -*self;
        let correction =
            Self::conditional_select(&Self::IDENTITY, &negative, Choice::from((bytes[0] & 1) ^ 1));
        Self::add(&result, &correction)
    }

    /// Multiplies the generator by `multiplier` in constant time.
    pub fn mul_base(multiplier: &Scalar) -> Self {
        let bytes = Zeroizing::new(multiplier.to_bytes());
        let mut result = Zeroizing::new(Self::IDENTITY);
        // In the 420-digit signed representation of the scalar forced odd,
        // digit i is positive when bit i+1 is one. The leading digit is
        // always positive. Subtract the generator if the low bit was forced.
        let mut row = COMB_ROWS;
        while row != 0 {
            row -= 1;
            let mut comb = 0;
            while comb < COMB_COUNT {
                let offset = row + COMB_STRIDE * comb + 1;
                let top = offset + (COMB_TEETH - 1) * COMB_ROWS;
                let top_bit = if top < BYTE_LEN * 8 {
                    (bytes[top >> 3] >> (top & 7)) & 1
                } else {
                    (top == COMB_STRIDE * COMB_COUNT) as u8
                };
                let sign = top_bit ^ 1;
                let mut digit = 0;
                let mut tooth = 0;
                while tooth < COMB_TEETH - 1 {
                    let bit = offset + COMB_ROWS * tooth;
                    digit |= (((bytes[bit >> 3] >> (bit & 7)) & 1) ^ sign) << tooth;
                    tooth += 1;
                }
                let mut multiple = AffineNiels::select(&BASEPOINT_COMB[comb], digit);
                let negative = multiple.neg();
                multiple.conditional_assign(&negative, Choice::from(sign));
                if row != 0 && comb == COMB_COUNT - 1 {
                    *result = result
                        .add_niels_to_projective(&multiple)
                        .double_to_extended();
                } else {
                    *result = result.add_niels(&multiple);
                }
                comb += 1;
            }
        }
        let correction = AffineNiels::conditional_select(
            &AffineNiels::IDENTITY,
            &BASEPOINT_ODD[0].neg(),
            Choice::from((bytes[0] & 1) ^ 1),
        );
        result.add_niels(&correction)
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time.
    ///
    /// Use this only with public scalars and points.
    pub fn vartime_double_scalar_mul_basepoint(a: &Scalar, a_point: &Self, b: &Scalar) -> Self {
        let (a_digits, a_len) = wnaf(a, 5);
        let (b_digits, b_len) = wnaf(b, 8);
        let a_odd = a_point.odd_multiples::<8>();
        let len = a_len.max(b_len);
        if len == 0 {
            return Self::IDENTITY;
        }

        let mut projective = ProjectivePoint::IDENTITY;
        let mut bit = len;
        while bit > 1 {
            bit -= 1;
            let a_digit = a_digits[bit];
            let b_digit = b_digits[bit];
            if a_digit == 0 && b_digit == 0 {
                projective = projective.double();
                continue;
            }
            let mut acc = if bit == len - 1 {
                Self::IDENTITY
            } else {
                projective.double_to_extended()
            };
            if b_digit == 0 {
                projective = acc.add_to_projective(&Self::signed_multiple(&a_odd, a_digit));
            } else {
                if a_digit != 0 {
                    acc = acc.add_signed(&a_odd, a_digit);
                }
                projective = acc.add_niels_to_projective(&signed_basepoint(b_digit));
            }
        }

        let mut acc = if len == 1 {
            Self::IDENTITY
        } else {
            projective.double_to_extended()
        };
        if a_digits[0] != 0 {
            acc = acc.add_signed(&a_odd, a_digits[0]);
        }
        if b_digits[0] != 0 {
            acc = acc.add_niels(&signed_basepoint(b_digits[0]));
        }
        acc
    }

    /// Computes the sum of `[scalars[i]]points[i]` in variable time.
    ///
    /// Returns `None` for unequal slice lengths and the identity for empty
    /// slices. Use this only with public scalars and points.
    pub fn vartime_multiscalar_mul(scalars: &[Scalar], points: &[Self]) -> Option<Self> {
        vartime_multiscalar_mul(scalars, points)
    }

    fn vartime_mul_scalar(&self, scalar: &Scalar) -> Self {
        let (digits, mut bit) = wnaf(scalar, 5);
        if bit == 0 {
            return Self::IDENTITY;
        }
        let odd = self.odd_multiples::<8>();
        bit -= 1;
        let top = Self::IDENTITY.add_cached(&odd[odd_index(digits[bit])]);
        if bit == 0 {
            return top;
        }
        let mut projective = top.projective();
        while bit > 1 {
            bit -= 1;
            let digit = digits[bit];
            if digit == 0 {
                projective = projective.double();
            } else {
                projective = projective
                    .double_to_extended()
                    .add_to_projective(&Self::signed_multiple(&odd, digit));
            }
        }
        let acc = projective.double_to_extended();
        if digits[0] == 0 {
            acc
        } else {
            acc.add_signed(&odd, digits[0])
        }
    }

    fn odd_multiples<const N: usize>(&self) -> [ProjectiveNiels; N] {
        let step = self.double();
        let mut odd = [self.cached(); N];
        let mut i = 1;
        while i < N {
            odd[i] = step.add_cached(&odd[i - 1]).cached();
            i += 1;
        }
        odd
    }

    fn add_signed(&self, odd: &[ProjectiveNiels], digit: i8) -> Self {
        self.add_cached(&Self::signed_multiple(odd, digit))
    }

    fn signed_multiple(odd: &[ProjectiveNiels], digit: i8) -> ProjectiveNiels {
        let point = odd[odd_index(digit)];
        if digit < 0 { point.neg() } else { point }
    }

    /// Converts this point to affine coordinates.
    pub fn to_affine(&self) -> AffinePoint {
        let z_inv = self.z.invert();
        AffinePoint {
            x: self.x * z_inv,
            y: self.y * z_inv,
        }
    }

    /// Encodes this point in canonical compressed form.
    pub fn compress(&self) -> CompressedPoint {
        self.to_affine().compress()
    }

    /// Maps a field element to the Edwards curve using Elligator 2.
    pub fn map_to_curve_elligator2(r: &FieldElement) -> Self {
        // Use u = U/D with D = 1 + 2r². Clearing D³ preserves the square ratio.
        let twice_r_squared = r.square().double();
        let denom = FieldElement::ONE + twice_r_squared;
        let denom_squared = denom.square();
        let g1 = MONTGOMERY_NEG_A * (denom_squared - MONTGOMERY_A_SQUARED * twice_r_squared);
        let g1_denom = MONTGOMERY_B * (denom_squared * denom);
        let (is_sq1, v1) = FieldElement::sqrt_ratio_i(&g1, &g1_denom);
        let u2 = MONTGOMERY_NEG_A * twice_r_squared;
        let v2 = -(v1 * *r * SQRT_2_DIV_I).ct_abs();
        let u = FieldElement::conditional_select(&u2, &MONTGOMERY_NEG_A, is_sq1);
        let v_scaled = FieldElement::conditional_select(&v2, &v1, is_sq1) * denom;
        let u_plus_denom = u + denom;
        let u_minus_denom = u - denom;
        // The Edwards chart is homogeneous of degree two in (U, vD, D).
        let point = Self {
            x: u * u_plus_denom,
            y: v_scaled * u_minus_denom,
            z: v_scaled * u_plus_denom,
            t: u * u_minus_denom,
        };
        let order_two = Self {
            x: FieldElement::ZERO,
            y: FieldElement::MINUS_ONE,
            z: FieldElement::ONE,
            t: FieldElement::ZERO,
        };
        Self::conditional_select(&point, &order_two, r.is_zero())
    }
}

impl CompressedPoint {
    /// Copies a 52-byte slice into an encoding without validating the point.
    pub fn from_slice(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != BYTE_LEN {
            return None;
        }
        let mut encoding = [0; BYTE_LEN];
        let mut i = 0;
        while i < BYTE_LEN {
            encoding[i] = bytes[i];
            i += 1;
        }
        Some(Self(encoding))
    }

    /// Borrows the encoding bytes.
    pub const fn as_bytes(&self) -> &[u8; BYTE_LEN] {
        &self.0
    }

    /// Returns the encoding bytes.
    pub const fn to_bytes(&self) -> [u8; BYTE_LEN] {
        self.0
    }

    /// Decodes a canonical point on the full Edwards curve in constant time.
    pub fn decompress(&self) -> CtOption<ExtendedPoint> {
        let mut y_bytes = self.0;
        let sign = Choice::from(y_bytes[BYTE_LEN - 1] >> 7);
        y_bytes[BYTE_LEN - 1] &= 0x7f;
        let decoded_y = FieldElement::from_bytes_canonical(&y_bytes);
        let canonical_y = decoded_y.is_some();
        let y = decoded_y.unwrap_or(FieldElement::ZERO);
        let y2 = y.square();
        let u = y2 - FieldElement::ONE;
        let v = FieldElement::ONE - y2.mul_small(12918);
        let (was_square, x_pos) = FieldElement::sqrt_ratio_i(&u, &v);
        let x_neg = -x_pos;
        let x = FieldElement::conditional_select(&x_pos, &x_neg, sign);
        let valid = canonical_y & was_square & !(x_pos.is_zero() & sign);
        let point = (AffinePoint { x, y }).to_extended();
        CtOption::new(
            ExtendedPoint::conditional_select(&ExtendedPoint::IDENTITY, &point, valid),
            valid,
        )
    }
}

impl SubgroupPoint {
    /// The additive identity of the prime-order subgroup.
    pub const IDENTITY: Self = Self(ExtendedPoint::IDENTITY);

    /// The specified generator of the prime-order subgroup.
    pub const GENERATOR: Self = Self(ExtendedPoint::GENERATOR);

    /// Decodes a canonical point and verifies prime-order subgroup membership.
    pub fn from_bytes(bytes: &[u8; BYTE_LEN]) -> CtOption<Self> {
        let decoded = CompressedPoint(*bytes).decompress();
        let valid = decoded.is_some();
        let point = decoded.unwrap_or(ExtendedPoint::IDENTITY);
        let ok = valid & point.is_torsion_free();
        CtOption::new(
            Self::conditional_select(&Self::IDENTITY, &Self(point), ok),
            ok,
        )
    }

    /// Returns the canonical encoding.
    pub fn to_bytes(&self) -> [u8; BYTE_LEN] {
        self.compress().to_bytes()
    }

    /// Encodes this point in canonical compressed form.
    pub fn compress(&self) -> CompressedPoint {
        self.0.compress()
    }

    /// Returns this point in the full Edwards group.
    pub const fn to_extended(&self) -> ExtendedPoint {
        self.0
    }

    /// Converts this point to affine coordinates.
    pub fn to_affine(&self) -> AffinePoint {
        self.0.to_affine()
    }

    /// Reduces two 52-byte halves, maps both to the curve, and clears the cofactor.
    pub fn from_uniform_bytes(bytes: &[u8; 2 * BYTE_LEN]) -> Self {
        let mut first = [0; BYTE_LEN];
        let mut second = [0; BYTE_LEN];
        let mut i = 0;
        while i < BYTE_LEN {
            first[i] = bytes[i];
            second[i] = bytes[i + BYTE_LEN];
            i += 1;
        }
        let r0 = FieldElement::from_bytes_mod_p(&first);
        let r1 = FieldElement::from_bytes_mod_p(&second);
        let p0 = ExtendedPoint::map_to_curve_elligator2(&r0);
        let p1 = ExtendedPoint::map_to_curve_elligator2(&r1);
        ExtendedPoint::add(&p0, &p1).mul_by_cofactor()
    }

    /// Hashes a message to the subgroup with SHAKE256 and the caller's domain tag.
    pub fn hash_to_curve(msg: &[u8], dst: &[u8]) -> Self {
        let mut uniform = [0; 2 * BYTE_LEN];
        expand_message_xof(msg, dst, &mut uniform);
        Self::from_uniform_bytes(&uniform)
    }

    /// Adds two subgroup points.
    pub fn add(&self, rhs: &Self) -> Self {
        Self(ExtendedPoint::add(&self.0, &rhs.0))
    }

    /// Doubles this subgroup point.
    pub fn double(&self) -> Self {
        Self(self.0.double())
    }

    /// Returns the additive inverse of this point.
    pub fn neg(&self) -> Self {
        Self(self.0.neg())
    }

    /// Subtracts `rhs` from this point.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(ExtendedPoint::sub(&self.0, &rhs.0))
    }

    /// Multiplies the generator by `multiplier` in constant time.
    pub fn mul_base(multiplier: &Scalar) -> Self {
        Self(ExtendedPoint::mul_base(multiplier))
    }

    /// Multiplies this point by `multiplier` in constant time.
    pub fn mul_scalar(&self, multiplier: &Scalar) -> Self {
        Self(self.0.mul_scalar(multiplier))
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time.
    ///
    /// Use this only with public scalars and points.
    pub fn vartime_double_scalar_mul_basepoint(a: &Scalar, a_point: &Self, b: &Scalar) -> Self {
        Self(ExtendedPoint::vartime_double_scalar_mul_basepoint(
            a, &a_point.0, b,
        ))
    }

    /// Computes the sum of `[scalars[i]]points[i]` in variable time.
    ///
    /// Returns `None` for unequal slice lengths and the identity for empty
    /// slices. Use this only with public scalars and points.
    #[allow(clippy::manual_map)]
    pub fn vartime_multiscalar_mul(scalars: &[Scalar], points: &[Self]) -> Option<Self> {
        match vartime_multiscalar_mul(scalars, points) {
            Some(point) => Some(Self(point)),
            None => None,
        }
    }
}

// Access the full-group representative through static dispatch.
trait EdwardsRepresentative {
    fn as_edwards(&self) -> &ExtendedPoint;
}

impl EdwardsRepresentative for ExtendedPoint {
    fn as_edwards(&self) -> &ExtendedPoint {
        self
    }
}

impl EdwardsRepresentative for SubgroupPoint {
    fn as_edwards(&self) -> &ExtendedPoint {
        &self.0
    }
}

fn unsigned_window(s: &Scalar, bit: usize, width: usize) -> u8 {
    let mut value = 0;
    let mut i = 0;
    while i < width {
        value |= s.bit(bit + i).unwrap_u8() << i;
        i += 1;
    }
    value
}

// Recode a public scalar's canonical integer. A carry can reach bit 412.
fn wnaf(scalar: &Scalar, width: usize) -> ([i8; WNAF_BITS], usize) {
    let mut digits = [0; WNAF_BITS];
    let mut len = 0;
    let mut carry = 0;
    let mut bit = 0;
    while bit < WNAF_BITS {
        let window = u16::from(unsigned_window(scalar, bit, width)) + carry;
        if window & 1 == 0 {
            bit += 1;
        } else {
            carry = window >> (width - 1);
            digits[bit] = (window as i16 - ((carry as i16) << width)) as i8;
            len = bit + 1;
            bit += width;
        }
    }
    (digits, len)
}

fn odd_index(digit: i8) -> usize {
    let abs = if digit < 0 { -digit } else { digit };
    usize::from((abs as u8) >> 1)
}

fn signed_basepoint(digit: i8) -> AffineNiels {
    let point = BASEPOINT_ODD[odd_index(digit)];
    if digit < 0 { point.neg() } else { point }
}

fn vartime_multiscalar_mul(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> Option<ExtendedPoint> {
    if scalars.len() != points.len() {
        return None;
    }
    Some(match scalars.len() {
        0 => ExtendedPoint::IDENTITY,
        1 => points[0].as_edwards().vartime_mul_scalar(&scalars[0]),
        2..=16 => straus(scalars, points),
        17..=48 => pippenger_signed::<4, 8>(scalars, points),
        49..=128 => pippenger_signed::<5, 16>(scalars, points),
        _ => pippenger_signed::<6, 32>(scalars, points),
    })
}

#[inline(never)]
fn straus(scalars: &[Scalar], points: &[impl EdwardsRepresentative]) -> ExtendedPoint {
    let mut odd = [[ProjectiveNiels::IDENTITY; 4]; 16];
    let mut digits = [[0; WNAF_BITS]; 16];
    let mut len = 0;
    let mut i = 0;
    while i < points.len() {
        let (point_digits, point_len) = wnaf(&scalars[i], 4);
        if point_len != 0 {
            odd[i] = points[i].as_edwards().odd_multiples::<4>();
            digits[i] = point_digits;
            len = len.max(point_len);
        }
        i += 1;
    }
    let mut acc = ExtendedPoint::IDENTITY;
    let mut bit = len;
    while bit != 0 {
        if bit != len {
            acc = acc.double();
        }
        bit -= 1;
        let mut i = 0;
        while i < points.len() {
            let digit = digits[i][bit];
            if digit != 0 {
                acc = acc.add_signed(&odd[i], digit);
            }
            i += 1;
        }
    }
    acc
}

#[inline(never)]
fn pippenger_signed<const WIDTH: usize, const BUCKETS: usize>(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> ExtendedPoint {
    // Cover at least one zero bit above the scalar so the top sign is zero.
    let windows = WNAF_BITS.div_ceil(WIDTH);
    let mut acc = ExtendedPoint::IDENTITY;
    let mut window = windows;
    while window != 0 {
        if window != windows {
            let mut i = 0;
            while i < WIDTH {
                acc = acc.double();
                i += 1;
            }
        }
        window -= 1;
        let bit = window * WIDTH;
        let mut buckets = [ExtendedPoint::IDENTITY; BUCKETS];
        let mut i = 0;
        while i < scalars.len() {
            let s = &scalars[i];
            let unsigned = unsigned_window(s, bit, WIDTH);
            let previous_sign = if bit == 0 {
                0
            } else {
                s.bit(bit - 1).unwrap_u8()
            };
            let sign = unsigned >> (WIDTH - 1);
            let digit = (unsigned + previous_sign) as i8 - ((sign as i8) << WIDTH);
            if digit != 0 {
                let abs = if digit < 0 { -digit } else { digit };
                let bucket = &mut buckets[usize::from(abs as u8) - 1];
                let point = points[i].as_edwards();
                *bucket = if digit < 0 {
                    ExtendedPoint::sub(bucket, point)
                } else {
                    ExtendedPoint::add(bucket, point)
                };
            }
            i += 1;
        }

        // Each bucket of magnitude j contributes to j running sums.
        let mut running = buckets[BUCKETS - 1];
        acc = ExtendedPoint::add(&acc, &running);
        let mut j = BUCKETS - 1;
        while j != 0 {
            j -= 1;
            running = ExtendedPoint::add(&running, &buckets[j]);
            acc = ExtendedPoint::add(&acc, &running);
        }
    }
    acc
}

impl fmt::Debug for ExtendedPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ExtendedPoint(..)")
    }
}

impl ConstantTimeEq for AffinePoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.x.ct_eq(&other.x) & self.y.ct_eq(&other.y)
    }
}

impl ConstantTimeEq for ExtendedPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        (self.x * other.z).ct_eq(&(other.x * self.z))
            & (self.y * other.z).ct_eq(&(other.y * self.z))
    }
}

impl ConstantTimeEq for CompressedPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConstantTimeEq for SubgroupPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for AffinePoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: FieldElement::conditional_select(&a.x, &b.x, choice),
            y: FieldElement::conditional_select(&a.y, &b.y, choice),
        }
    }
}

impl ConditionallySelectable for ExtendedPoint {
    #[inline(never)] // Keep the point selection visible to the constant-time audit.
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: FieldElement::conditional_select(&a.x, &b.x, choice),
            y: FieldElement::conditional_select(&a.y, &b.y, choice),
            z: FieldElement::conditional_select(&a.z, &b.z, choice),
            t: FieldElement::conditional_select(&a.t, &b.t, choice),
        }
    }
}

impl ConditionallySelectable for CompressedPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut bytes = [0; BYTE_LEN];
        let mut i = 0;
        while i < BYTE_LEN {
            bytes[i] = u8::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(bytes)
    }
}

impl ConditionallySelectable for SubgroupPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self(ExtendedPoint::conditional_select(&a.0, &b.0, choice))
    }
}

impl Zeroize for AffinePoint {
    fn zeroize(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.y = FieldElement::ONE;
    }
}

impl Zeroize for ExtendedPoint {
    fn zeroize(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
        self.t.zeroize();
        *self = Self::IDENTITY;
    }
}

impl Zeroize for SubgroupPoint {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl core::hash::Hash for CompressedPoint {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl AsRef<[u8]> for CompressedPoint {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

macro_rules! impl_eq {
    ($point:ty) => {
        impl PartialEq for $point {
            fn eq(&self, rhs: &Self) -> bool {
                bool::from(self.ct_eq(rhs))
            }
        }

        impl Eq for $point {}
    };
}

impl_eq!(AffinePoint);
impl_eq!(ExtendedPoint);
impl_eq!(CompressedPoint);
impl_eq!(SubgroupPoint);

macro_rules! impl_neg {
    ($point:ty) => {
        impl Neg for &$point {
            type Output = $point;

            fn neg(self) -> Self::Output {
                <$point>::neg(self)
            }
        }

        impl Neg for $point {
            type Output = Self;

            fn neg(self) -> Self::Output {
                Self::neg(&self)
            }
        }
    };
}

impl_neg!(ExtendedPoint);
impl_neg!(SubgroupPoint);

macro_rules! impl_binop {
    ($point:ty, $trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident, $rhs:ty, $operation:ident) => {
        impl $trait<&$rhs> for &$point {
            type Output = $point;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                <$point>::$operation(self, rhs)
            }
        }

        impl $trait<$rhs> for &$point {
            type Output = $point;

            fn $method(self, rhs: $rhs) -> Self::Output {
                <$point>::$operation(self, &rhs)
            }
        }

        impl $trait<&$rhs> for $point {
            type Output = Self;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                Self::$operation(&self, rhs)
            }
        }

        impl $trait<$rhs> for $point {
            type Output = Self;

            fn $method(self, rhs: $rhs) -> Self::Output {
                Self::$operation(&self, &rhs)
            }
        }

        impl $assign_trait<&$rhs> for $point {
            fn $assign_method(&mut self, rhs: &$rhs) {
                *self = Self::$operation(self, rhs);
            }
        }

        impl $assign_trait<$rhs> for $point {
            fn $assign_method(&mut self, rhs: $rhs) {
                *self = Self::$operation(self, &rhs);
            }
        }
    };
}

impl_binop!(
    ExtendedPoint,
    Add,
    add,
    AddAssign,
    add_assign,
    ExtendedPoint,
    add
);
impl_binop!(
    ExtendedPoint,
    Sub,
    sub,
    SubAssign,
    sub_assign,
    ExtendedPoint,
    sub
);
impl_binop!(
    ExtendedPoint,
    Mul,
    mul,
    MulAssign,
    mul_assign,
    Scalar,
    mul_scalar
);
impl_binop!(
    SubgroupPoint,
    Add,
    add,
    AddAssign,
    add_assign,
    SubgroupPoint,
    add
);
impl_binop!(
    SubgroupPoint,
    Sub,
    sub,
    SubAssign,
    sub_assign,
    SubgroupPoint,
    sub
);
impl_binop!(
    SubgroupPoint,
    Mul,
    mul,
    MulAssign,
    mul_assign,
    Scalar,
    mul_scalar
);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn niels_tables_match_generator_multiples() {
        let generator = ExtendedPoint::GENERATOR;
        let mut teeth = [generator; COMB_COUNT * COMB_TEETH];
        for index in 1..teeth.len() {
            let mut point = teeth[index - 1];
            for _ in 0..COMB_ROWS {
                point = point.double();
            }
            teeth[index] = point;
        }

        for (comb, table) in BASEPOINT_COMB.iter().enumerate() {
            let start = comb * COMB_TEETH;
            for (digit, niels) in table.iter().enumerate() {
                let mut expected = teeth[start + COMB_TEETH - 1];
                for tooth in 0..COMB_TEETH - 1 {
                    let term = teeth[start + tooth];
                    if digit & (1 << tooth) == 0 {
                        expected -= term;
                    } else {
                        expected += term;
                    }
                }
                assert_eq!(
                    generator.add_niels(niels),
                    generator + expected,
                    "comb {comb}, digit {digit}"
                );
            }
        }

        let step = generator.double();
        let mut expected = generator;
        for (index, niels) in BASEPOINT_ODD.iter().enumerate() {
            assert_eq!(
                generator.add_niels(niels),
                generator + expected,
                "odd table index {index}"
            );
            expected += step;
        }
    }

    #[test]
    fn width_eight_wnaf_extreme_digits_and_carry() {
        for (value, low, next) in [(127, 127, 0), (129, -127, 8), (0xffff, -1, 16)] {
            let scalar = Scalar::from_u64(value);
            let (digits, len) = wnaf(&scalar, 8);
            assert_eq!(digits[0], low);
            assert_eq!(len, next + 1);
            if next != 0 {
                assert_eq!(digits[next], 1);
            }
            assert_eq!(
                ExtendedPoint::vartime_double_scalar_mul_basepoint(
                    &Scalar::ZERO,
                    &ExtendedPoint::IDENTITY,
                    &scalar,
                ),
                ExtendedPoint::mul_base(&scalar)
            );
        }
    }
}
