//! Complete extended Edwards group arithmetic for Solidus416.

use crate::{FieldElement, Scalar};
use core::{
    fmt,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

mod basepoint_tables;
use basepoint_tables::{BASEPOINT_COMB, BASEPOINT_ODD};

// Width-5 nonadjacent form of n after the leading 1 at bit 414.
// Each pair gives the distance to the next digit and that digit.
const ORDER_CHAIN: [(u8, i8); 36] = [
    (207, -1),
    (5, 3),
    (6, -9),
    (5, 9),
    (11, 7),
    (5, 7),
    (5, -13),
    (8, 9),
    (5, 9),
    (5, -15),
    (5, 13),
    (5, 15),
    (5, 3),
    (5, 5),
    (6, -15),
    (5, -1),
    (5, 11),
    (7, 3),
    (11, 15),
    (5, -11),
    (5, -5),
    (5, 13),
    (6, -7),
    (8, 11),
    (6, -1),
    (5, 13),
    (5, -11),
    (5, 5),
    (5, 13),
    (5, -15),
    (6, 7),
    (5, -11),
    (9, 5),
    (5, -15),
    (7, -15),
    (6, 13),
];

#[derive(Clone, Copy)]
struct AffineNiels {
    x: FieldElement,
    y: FieldElement,
    k_xy: FieldElement,
}

impl AffineNiels {
    const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        k_xy: FieldElement::ZERO,
    };

    fn select(table: &[Self; 32], digit: u8) -> Self {
        let mut point = Self::IDENTITY;
        let mut i = 0usize;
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
            x: FieldElement::conditional_select(&a.x, &b.x, choice),
            y: FieldElement::conditional_select(&a.y, &b.y, choice),
            k_xy: FieldElement::conditional_select(&a.k_xy, &b.k_xy, choice),
        }
    }
}

impl Neg for AffineNiels {
    type Output = Self;

    fn neg(self) -> Self {
        Self {
            x: -self.x,
            y: self.y,
            k_xy: -self.k_xy,
        }
    }
}

#[derive(Clone, Copy, Zeroize)]
struct ProjectivePoint {
    x: FieldElement,
    y: FieldElement,
    z: FieldElement,
}

impl ProjectivePoint {
    fn double_factors(&self) -> (FieldElement, FieldElement, FieldElement, FieldElement) {
        let x2 = self.x.square();
        let y2 = self.y.square();
        let z2 = self.z.square();
        let xy2 = (self.x + self.y).square();
        let g = x2 + y2;
        let e = xy2 - g;
        let f = g - z2.double();
        let h = x2 - y2;
        (e, f, g, h)
    }

    fn double(&self) -> Self {
        let (e, f, g, h) = self.double_factors();
        Self {
            x: e * f,
            y: g * h,
            z: f * g,
        }
    }

    fn double_to_extended(&self) -> EdwardsPoint {
        let (e, f, g, h) = self.double_factors();
        EdwardsPoint {
            x: e * f,
            y: g * h,
            z: f * g,
            t: e * h,
        }
    }

    fn double_n_to_extended(&self, n: usize) -> EdwardsPoint {
        let mut point = *self;
        let mut i = 1usize;
        while i < n {
            point = point.double();
            i += 1;
        }
        point.double_to_extended()
    }
}

// Borrow an Edwards representative without copying a slice of wrapped points.
pub(crate) trait EdwardsRepresentative {
    fn as_edwards(&self) -> &EdwardsPoint;
}

/// A point on `x² + y² = 1 - 44875x²y²` in extended Edwards coordinates.
///
/// The affine coordinates are `(X/Z, Y/Z)`, with `Z` nonzero and `XY = ZT`.
#[derive(Clone, Copy)]
pub struct EdwardsPoint {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
    pub(crate) z: FieldElement,
    pub(crate) t: FieldElement,
}

impl EdwardsPoint {
    /// The Solidus416 identity `(0, 1)`.
    pub const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        z: FieldElement::ONE,
        t: FieldElement::ZERO,
    };

    /// The prime-order generator whose Montgomery image has `u = 2`.
    pub const GENERATOR: Self = Self {
        x: FieldElement([
            0x0_3bf0_e934_9249,
            0x3_b4ca_0685_9087,
            0x3_b2e4_35a0_6223,
            0x5_772f_6785_b965,
            0xe_cc91_0a1d_8636,
            0x0_e20a_6e20_c468,
            0x8_dae4_66a2_4623,
            0x5_cc0b_3c8b_0af8,
        ]),
        y: FieldElement([
            0xe_ec0b_7bd2_002e,
            0xe_e172_fc41_c76c,
            0xb_a2bf_7f4d_bf73,
            0x6_95d7_7c75_1bbd,
            0x7_5678_390d_dcda,
            0x8_6048_d78b_e02a,
            0x5_4651_e937_1b27,
            0xd_062b_e6a9_0ff5,
        ]),
        z: FieldElement::ONE,
        t: FieldElement([
            0xc_06f7_157c_6708,
            0x4_4916_13b6_50d7,
            0x9_dcc1_9f2a_b57e,
            0x5_671a_6806_2238,
            0x6_8da1_1f85_09bc,
            0xf_e8f3_203c_e057,
            0x5_2047_c2fc_5e45,
            0x9_5504_98d1_d09d,
        ]),
    };

    const GENERATOR_NIELS: AffineNiels = AffineNiels {
        x: Self::GENERATOR.x,
        y: Self::GENERATOR.y,
        k_xy: FieldElement([
            0x8_f213_55e1_0d95,
            0x7_80f1_67ad_2bc1,
            0xc_0887_d394_7cdd,
            0x0_41d8_ab30_ba74,
            0xc_a2c0_2da1_ff82,
            0x7_7244_0f31_7a48,
            0x1_8350_a461_7785,
            0xa_0cd0_3313_a928,
        ]),
    };

    /// Constructs an Edwards point if the affine coordinates satisfy the curve equation.
    pub fn from_affine(x: &FieldElement, y: &FieldElement) -> CtOption<Self> {
        let x_squared = x.square();
        let y_squared = y.square();
        let valid = (x_squared + y_squared)
            .ct_eq(&(FieldElement::ONE - (x_squared * y_squared).mul_small(44875)));
        let point = Self {
            x: *x,
            y: *y,
            z: FieldElement::ONE,
            t: *x * *y,
        };
        CtOption::new(
            Self::conditional_select(&Self::IDENTITY, &point, valid),
            valid,
        )
    }

    /// Returns the affine coordinates `(X/Z, Y/Z)`.
    pub fn to_affine(&self) -> (FieldElement, FieldElement) {
        let inverse_z = self.z.invert();
        (self.x * inverse_z, self.y * inverse_z)
    }

    // Use homogeneous ratios to evaluate the 4-isogeny with one inversion.
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_montgomery_affine(&self) -> (FieldElement, FieldElement) {
        let inverse_x = self.x.invert();
        let y_over_x = self.y * inverse_x;
        let z_over_x = self.z * inverse_x;
        let u = y_over_x.square();
        let v = y_over_x * (z_over_x.square().double() - FieldElement::ONE - u);
        (u, v)
    }

    /// Adds two points using complete extended Edwards addition.
    pub fn add(&self, rhs: &Self) -> Self {
        let (e, f, g, h) = self.add_factors(rhs);
        Self {
            x: e * g,
            y: f * h,
            z: f * g,
            t: e * h,
        }
    }

    fn add_to_projective(&self, rhs: &Self) -> ProjectivePoint {
        let (e, f, g, h) = self.add_factors(rhs);
        ProjectivePoint {
            x: e * g,
            y: f * h,
            z: f * g,
        }
    }

    fn add_factors(&self, rhs: &Self) -> (FieldElement, FieldElement, FieldElement, FieldElement) {
        let a = self.x * rhs.x;
        let b = self.y * rhs.y;
        let c = (self.t * rhs.t).mul_small(44875);
        let d = self.z * rhs.z;
        let e = (self.x + self.y) * (rhs.x + rhs.y) - a - b;
        let f = d - c;
        let g = d + c;
        let h = b - a;
        (e, f, g, h)
    }

    /// Subtracts `rhs` from this point.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self::add(self, &-rhs)
    }

    fn add_niels(&self, rhs: &AffineNiels) -> Self {
        let (e, f, g, h) = self.add_niels_factors(rhs);
        Self {
            x: e * g,
            y: f * h,
            z: f * g,
            t: e * h,
        }
    }

    fn add_niels_to_projective(&self, rhs: &AffineNiels) -> ProjectivePoint {
        let (e, f, g, h) = self.add_niels_factors(rhs);
        ProjectivePoint {
            x: e * g,
            y: f * h,
            z: f * g,
        }
    }

    fn add_niels_factors(
        &self,
        rhs: &AffineNiels,
    ) -> (FieldElement, FieldElement, FieldElement, FieldElement) {
        let a = self.x * rhs.x;
        let b = self.y * rhs.y;
        let c = self.t * rhs.k_xy;
        let e = (self.x + self.y) * (rhs.x + rhs.y) - a - b;
        let f = self.z - c;
        let g = self.z + c;
        let h = b - a;
        (e, f, g, h)
    }

    /// Doubles this point using complete extended Edwards doubling.
    pub fn double(&self) -> Self {
        self.projective().double_to_extended()
    }

    fn projective(&self) -> ProjectivePoint {
        ProjectivePoint {
            x: self.x,
            y: self.y,
            z: self.z,
        }
    }

    /// Returns the extended Edwards coordinates `(X, Y, Z, T)`.
    pub fn to_extended(&self) -> (FieldElement, FieldElement, FieldElement, FieldElement) {
        (self.x, self.y, self.z, self.t)
    }

    /// Constructs a point from valid extended Edwards coordinates.
    pub(crate) const fn from_extended(
        x: FieldElement,
        y: FieldElement,
        z: FieldElement,
        t: FieldElement,
    ) -> Self {
        Self { x, y, z, t }
    }

    /// Multiplies this point by the canonical integer represented by `multiplier`.
    pub fn mul_scalar(&self, multiplier: &Scalar) -> Self {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            let bytes = Zeroizing::new(multiplier.to_bytes());
            let point = solidus416_ifma::EdwardsPoint::from_extended_limbs(
                self.x.0, self.y.0, self.z.0, self.t.0,
            )
            .mul_scalar_bytes(&bytes);
            return ifma::from_ifma(point);
        }

        // Prefer AVX-512 IFMA, then BMI2+ADX+AVX2 assembly, then portable Rust.
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return asm::mul_scalar(backend, self, multiplier);
        }

        let odd = Zeroizing::new(self.odd_multiples::<16>());
        let bytes = Zeroizing::new(multiplier.to_bytes());

        let mut window = 82usize;
        let mut result =
            Zeroizing::new(Self::select_signed_window(&odd, &bytes, window).projective());
        while window > 1 {
            window -= 1;
            let multiple = Self::select_signed_window(&odd, &bytes, window);
            *result = result.double_n_to_extended(5).add_to_projective(&multiple);
        }

        // Finish in extended coordinates for the even-scalar correction.
        let multiple = Self::select_signed_window(&odd, &bytes, 0);
        let result = Zeroizing::new(Self::add(&result.double_n_to_extended(5), &multiple));
        let negative = -*self;
        let correction =
            Self::conditional_select(&Self::IDENTITY, &negative, Choice::from((bytes[0] & 1) ^ 1));
        Self::add(&result, &correction)
    }

    fn select_signed_window(odd: &[Self; 16], bytes: &[u8; 52], window: usize) -> Self {
        // The six extracted bits include the next window's low bit. The
        // public window index controls both byte accesses.
        let bit = 5 * window;
        let byte = bit >> 3;
        let shift = bit & 7;
        let mut bits = u16::from(bytes[byte]) >> shift;
        if shift > 2 {
            bits |= u16::from(bytes[byte + 1]) << (8 - shift);
        }
        let bits = bits as u8;
        // Force every digit to be odd. Subtract 32 if the next window's
        // low bit is zero, canceling the one added at the next position.
        // The top window has no correction.
        let next_low = ((bits >> 5) & 1) | (window == 82) as u8;
        let digit = ((bits & 31) | 1).wrapping_sub((next_low ^ 1) << 5);
        let sign = digit >> 7;
        let mask = 0u8.wrapping_sub(sign);
        let magnitude = (digit ^ mask).wrapping_add(sign);
        let mut multiple = Self::IDENTITY;
        let mut i = 0usize;
        while i < 16 {
            multiple.conditional_assign(&odd[i], (magnitude >> 1).ct_eq(&(i as u8)));
            i += 1;
        }
        let negative = -multiple;
        multiple.conditional_assign(&negative, Choice::from(sign));
        multiple
    }

    /// Multiplies the Solidus416 generator by `multiplier` in constant time.
    pub fn mul_base(multiplier: &Scalar) -> Self {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            let bytes = Zeroizing::new(multiplier.to_bytes());
            let point = solidus416_ifma::EdwardsPoint::mul_base_bytes(&bytes);
            return ifma::from_ifma(point);
        }

        // Prefer AVX-512 IFMA, then BMI2+ADX+AVX2 assembly, then portable Rust.
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return asm::mul_base(backend, multiplier);
        }

        let bytes = Zeroizing::new(multiplier.to_bytes());
        let mut result = Zeroizing::new(Self::IDENTITY);
        // Force the scalar's low bit to one. In its 420-digit signed binary
        // representation, digit i has the sign of bit i+1, with a positive
        // leading digit. The final correction cancels the forced low bit.
        let mut row = 14usize;
        while row != 0 {
            row -= 1;
            let mut comb = 0usize;
            while comb < 5 {
                let top = row + 84 * comb + 71;
                let top_bit = if top < 416 {
                    (bytes[top >> 3] >> (top & 7)) & 1
                } else {
                    (top == 420) as u8
                };
                let sign = top_bit ^ 1;
                let mut digit = 0;
                let mut tooth = 0usize;
                while tooth < 5 {
                    let bit = row + 84 * comb + 14 * tooth + 1;
                    digit |= (((bytes[bit >> 3] >> (bit & 7)) & 1) ^ sign) << tooth;
                    tooth += 1;
                }
                let mut multiple = AffineNiels::select(&BASEPOINT_COMB[comb], digit);
                let negative = -multiple;
                multiple.conditional_assign(&negative, Choice::from(sign));
                *result = if comb == 4 && row != 0 {
                    result
                        .add_niels_to_projective(&multiple)
                        .double_to_extended()
                } else {
                    result.add_niels(&multiple)
                };
                comb += 1;
            }
        }
        let even = Choice::from((bytes[0] & 1) ^ 1);
        let correction =
            AffineNiels::conditional_select(&AffineNiels::IDENTITY, &-Self::GENERATOR_NIELS, even);
        result.add_niels(&correction)
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time.
    ///
    /// Use this only with public scalars and points.
    pub fn vartime_double_scalar_mul_basepoint(a: &Scalar, a_point: &Self, b: &Scalar) -> Self {
        dispatch_hardware!(hw::double_scalar_mul_basepoint(a, a_point, b));
        let (a_digits, a_len) = wnaf(a, 5);
        let (b_digits, b_len) = wnaf(b, 8);
        let len = a_len.max(b_len);
        if len == 0 {
            return Self::IDENTITY;
        }
        let a_odd = a_point.odd_multiples::<8>();
        let mut acc = Self::IDENTITY;
        let mut bit = len - 1;
        // The first bit in each iteration has at least one nonzero digit.
        // Skip extended coordinates until the next addition or final bit.
        while bit != 0 {
            let a_digit = a_digits[bit];
            let b_digit = b_digits[bit];
            let mut projective = if b_digit != 0 {
                if a_digit != 0 {
                    acc = acc.add_signed(&a_odd, a_digit);
                }
                acc.add_niels_to_projective(&signed_basepoint_multiple(b_digit))
            } else {
                acc.add_signed_to_projective(&a_odd, a_digit)
            };
            bit -= 1;
            while bit != 0 && a_digits[bit] == 0 && b_digits[bit] == 0 {
                projective = projective.double();
                bit -= 1;
            }
            acc = projective.double_to_extended();
        }

        let a_digit = a_digits[0];
        let b_digit = b_digits[0];
        if a_digit != 0 {
            acc = acc.add_signed(&a_odd, a_digit);
        }
        if b_digit != 0 {
            acc = acc.add_niels(&signed_basepoint_multiple(b_digit));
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
        // The most significant wNAF digit of a positive scalar is positive.
        let leading = odd[odd_index(digits[bit])];
        if bit == 0 {
            return leading;
        }
        let mut acc = leading.projective();
        while bit > 1 {
            bit -= 1;
            let digit = digits[bit];
            acc = if digit == 0 {
                acc.double()
            } else {
                acc.double_to_extended()
                    .add_signed_to_projective(&odd, digit)
            };
        }
        let result = acc.double_to_extended();
        if digits[0] == 0 {
            result
        } else {
            result.add_signed(&odd, digits[0])
        }
    }

    // Callers use N = 4, 8, or 16, with [1, 3, ... 2*N-1]P in slot order.
    fn odd_multiples<const N: usize>(&self) -> [Self; N] {
        let step = self.double();
        let mut odd = [*self; N];
        let mut i = 1usize;
        while i < N {
            odd[i] = Self::add(&odd[i - 1], &step);
            i += 1;
        }
        odd
    }

    fn add_signed(&self, odd: &[Self], digit: i8) -> Self {
        let point = &odd[odd_index(digit)];
        if digit < 0 {
            Self::sub(self, point)
        } else {
            Self::add(self, point)
        }
    }

    fn add_signed_to_projective(&self, odd: &[Self], digit: i8) -> ProjectivePoint {
        let point = &odd[odd_index(digit)];
        if digit < 0 {
            self.add_to_projective(&-point)
        } else {
            self.add_to_projective(point)
        }
    }

    /// Multiplies this point by the Solidus416 cofactor, four.
    pub fn mul_by_cofactor(&self) -> Self {
        self.projective().double().double_to_extended()
    }

    /// Returns whether this point lies in the prime-order subgroup (`[n]P == O`).
    pub fn is_torsion_free(&self) -> Choice {
        let odd = self.odd_multiples::<8>();
        let mut acc = self.projective();
        let mut i = 0usize;
        while i < ORDER_CHAIN.len() {
            let (doublings, digit) = ORDER_CHAIN[i];
            acc = acc
                .double_n_to_extended(usize::from(doublings))
                .add_signed_to_projective(&odd, digit);
            i += 1;
        }
        acc.x.ct_eq(&FieldElement::ZERO) & acc.y.ct_eq(&acc.z)
    }
}

impl EdwardsRepresentative for EdwardsPoint {
    fn as_edwards(&self) -> &EdwardsPoint {
        self
    }
}

const SCALAR_BITS: usize = 414;
const WNAF_BITS: usize = SCALAR_BITS + 1;

// Extract a public scalar's unsigned window, zero-extending its upper bits.
fn unsigned_window(scalar: &Scalar, bit: usize, width: usize) -> u8 {
    let word = bit >> 6;
    let shift = bit & 63;
    let mut value = scalar.0[word] >> shift;
    if shift + width > 64 && word + 1 < scalar.0.len() {
        value |= scalar.0[word + 1] << (64 - shift);
    }
    (value & ((1 << width) - 1)) as u8
}

// Recode the canonical integer without reducing signed digits modulo n.
// A carry can set bit 414. Bits above it are always zero.
fn wnaf(scalar: &Scalar, width: usize) -> ([i8; WNAF_BITS], usize) {
    let mut digits = [0; WNAF_BITS];
    let mut len = 0;
    let mut carry = 0u16;
    let mut bit = 0;
    while bit < WNAF_BITS {
        let window = u16::from(unsigned_window(scalar, bit, width)) + carry;
        if window & 1 == 0 {
            // An even window already has a zero low digit. The carry into
            // the next bit is unchanged (bit + carry is either 0 or 2).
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

fn signed_basepoint_multiple(digit: i8) -> AffineNiels {
    let multiple = BASEPOINT_ODD[odd_index(digit)];
    if digit < 0 { -multiple } else { multiple }
}

pub(crate) fn vartime_multiscalar_mul(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> Option<EdwardsPoint> {
    if scalars.len() != points.len() {
        return None;
    }
    Some(vartime_multiscalar_mul_equal(scalars, points))
}

pub(crate) fn vartime_multiscalar_mul_equal(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> EdwardsPoint {
    debug_assert_eq!(scalars.len(), points.len());
    match dispatch_hardware!(hw::multiscalar_mul(scalars, points), scalars.len()) {
        0 => EdwardsPoint::IDENTITY,
        1 => points[0].as_edwards().vartime_mul_scalar(&scalars[0]),
        2..=16 => straus(scalars, points),
        17..=48 => pippenger_signed::<8, 4>(scalars, points),
        49..=128 => pippenger_signed::<16, 5>(scalars, points),
        _ => pippenger_signed::<32, 6>(scalars, points),
    }
}

// Keep the MSM workspaces out of the dispatcher's stack frame.
#[inline(never)]
fn straus(scalars: &[Scalar], points: &[impl EdwardsRepresentative]) -> EdwardsPoint {
    let mut odd = [[EdwardsPoint::IDENTITY; 4]; 16];
    let mut digits = [[0; WNAF_BITS]; 16];
    let mut len = 0;
    let mut i = 0usize;
    while i < points.len() {
        let (point_digits, point_len) = wnaf(&scalars[i], 4);
        if point_len != 0 {
            odd[i] = points[i].as_edwards().odd_multiples::<4>();
            digits[i] = point_digits;
            len = len.max(point_len);
        }
        i += 1;
    }
    let mut acc = EdwardsPoint::IDENTITY;
    let mut bit = len;
    while bit != 0 {
        if bit != len {
            acc = acc.double();
        }
        bit -= 1;
        let mut i = 0usize;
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
fn pippenger_signed<const BUCKETS: usize, const WIDTH: usize>(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> EdwardsPoint {
    let mut window = WNAF_BITS.div_ceil(WIDTH) - 1;
    let mut acc = pippenger_window::<BUCKETS, WIDTH>(scalars, points, window * WIDTH);
    while window != 0 {
        window -= 1;
        let sum = pippenger_window::<BUCKETS, WIDTH>(scalars, points, window * WIDTH);
        acc = merge_pippenger_window::<WIDTH>(&acc, &sum);
    }
    acc
}

// Width four keeps one shared sum for each signed window across all chunks.
const BATCH_WINDOWS: usize = WNAF_BITS.div_ceil(4);

pub(crate) struct PippengerAccumulator {
    sums: [EdwardsPoint; BATCH_WINDOWS],
}

impl PippengerAccumulator {
    pub(crate) const fn new() -> Self {
        Self {
            sums: [EdwardsPoint::IDENTITY; BATCH_WINDOWS],
        }
    }

    pub(crate) fn add_chunk(&mut self, scalars: &[Scalar], points: &[impl EdwardsRepresentative]) {
        debug_assert_eq!(scalars.len(), points.len());
        let mut window = 0usize;
        while window < BATCH_WINDOWS {
            let sum = pippenger_window::<8, 4>(scalars, points, window * 4);
            self.sums[window] += sum;
            window += 1;
        }
    }

    pub(crate) fn finish(self) -> EdwardsPoint {
        let mut window = BATCH_WINDOWS - 1;
        let mut acc = self.sums[window];
        while window != 0 {
            window -= 1;
            acc = merge_pippenger_window::<4>(&acc, &self.sums[window]);
        }
        acc
    }
}

fn merge_pippenger_window<const WIDTH: usize>(
    acc: &EdwardsPoint,
    sum: &EdwardsPoint,
) -> EdwardsPoint {
    let mut acc = *acc;
    let mut i = 0usize;
    while i < WIDTH {
        acc = acc.double();
        i += 1;
    }
    EdwardsPoint::add(&acc, sum)
}

fn pippenger_window<const BUCKETS: usize, const WIDTH: usize>(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
    bit: usize,
) -> EdwardsPoint {
    // BUCKETS = 2^(width-1), so a bucket represents each possible nonzero
    // digit magnitude. The caller uses widths 4, 5, and 6.
    let mut buckets = [EdwardsPoint::IDENTITY; BUCKETS];
    let mut i = 0usize;
    while i < scalars.len() {
        let scalar = &scalars[i];
        let unsigned = unsigned_window(scalar, bit, WIDTH);
        let previous_sign = if bit == 0 {
            0
        } else {
            unsigned_window(scalar, bit - 1, 1)
        };
        // The signed digit is u_w + b_(w-1) - 2^width * b_w, where b_w
        // is the top bit of u_w. The b terms telescope, and the top
        // sign bit is zero because the windows cover more than 414 bits.
        let sign = unsigned >> (WIDTH - 1);
        let digit = (unsigned + previous_sign) as i8 - ((sign as i8) << WIDTH);
        if digit != 0 {
            let abs = if digit < 0 { -digit } else { digit };
            let bucket = &mut buckets[usize::from(abs as u8) - 1];
            let point = points[i].as_edwards();
            *bucket = if digit < 0 {
                EdwardsPoint::sub(bucket, point)
            } else {
                EdwardsPoint::add(bucket, point)
            };
        }
        i += 1;
    }

    // Each bucket of magnitude j contributes to j running sums.
    let mut j = BUCKETS - 1;
    let mut running = buckets[j];
    let mut sum = running;
    while j != 0 {
        j -= 1;
        running += buckets[j];
        sum += running;
    }
    sum
}

impl fmt::Debug for EdwardsPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("EdwardsPoint(..)")
    }
}

impl Zeroize for EdwardsPoint {
    fn zeroize(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
        self.t.zeroize();
        // Keep the cleared point valid with a nonzero projective Z.
        *self = Self::IDENTITY;
    }
}

impl ConditionallySelectable for EdwardsPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: FieldElement::conditional_select(&a.x, &b.x, choice),
            y: FieldElement::conditional_select(&a.y, &b.y, choice),
            z: FieldElement::conditional_select(&a.z, &b.z, choice),
            t: FieldElement::conditional_select(&a.t, &b.t, choice),
        }
    }
}

impl ConstantTimeEq for EdwardsPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        (self.x * other.z).ct_eq(&(other.x * self.z))
            & (self.y * other.z).ct_eq(&(other.y * self.z))
    }
}

impl PartialEq for EdwardsPoint {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for EdwardsPoint {}

impl Neg for &EdwardsPoint {
    type Output = EdwardsPoint;

    fn neg(self) -> Self::Output {
        EdwardsPoint {
            x: -self.x,
            y: self.y,
            z: self.z,
            t: -self.t,
        }
    }
}

impl Neg for EdwardsPoint {
    type Output = Self;

    fn neg(self) -> Self::Output {
        <&Self as Neg>::neg(&self)
    }
}

macro_rules! impl_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident, $rhs:ty, $operation:path) => {
        impl $trait<&$rhs> for &EdwardsPoint {
            type Output = EdwardsPoint;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                $operation(self, rhs)
            }
        }

        impl $trait<$rhs> for EdwardsPoint {
            type Output = Self;

            fn $method(self, rhs: $rhs) -> Self::Output {
                <&Self as $trait<&$rhs>>::$method(&self, &rhs)
            }
        }

        impl $trait<&$rhs> for EdwardsPoint {
            type Output = Self;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                <&Self as $trait<&$rhs>>::$method(&self, rhs)
            }
        }

        impl $trait<$rhs> for &EdwardsPoint {
            type Output = EdwardsPoint;

            fn $method(self, rhs: $rhs) -> Self::Output {
                <Self as $trait<&$rhs>>::$method(self, &rhs)
            }
        }

        impl $assign_trait<$rhs> for EdwardsPoint {
            fn $assign_method(&mut self, rhs: $rhs) {
                *self = $operation(self, &rhs);
            }
        }

        impl $assign_trait<&$rhs> for EdwardsPoint {
            fn $assign_method(&mut self, rhs: &$rhs) {
                *self = $operation(self, rhs);
            }
        }
    };
}

impl_binop!(
    Add,
    add,
    AddAssign,
    add_assign,
    EdwardsPoint,
    EdwardsPoint::add
);
impl_binop!(
    Sub,
    sub,
    SubAssign,
    sub_assign,
    EdwardsPoint,
    EdwardsPoint::sub
);
impl_binop!(
    Mul,
    mul,
    MulAssign,
    mul_assign,
    Scalar,
    EdwardsPoint::mul_scalar
);

// Keep the source spans of the portable MIR roots stable across hardware backends.
macro_rules! dispatch_hardware {
    ($hardware:expr) => {
        #[cfg(any(feature = "ifma", feature = "asm"))]
        if let Some(value) = $hardware {
            return value;
        }
    };
    ($hardware:expr, $fallback:expr) => {{
        dispatch_hardware!($hardware);
        $fallback
    }};
}
pub(crate) use dispatch_hardware;

#[cfg(any(feature = "ifma", feature = "asm"))]
mod hw {
    use super::*;

    pub(super) fn double_scalar_mul_basepoint(
        a: &Scalar,
        a_point: &EdwardsPoint,
        b: &Scalar,
    ) -> Option<EdwardsPoint> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(ifma::double_scalar_mul_basepoint(a, a_point, b));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(asm::double_scalar_mul_basepoint(backend, a, a_point, b));
        }
        let _ = (a, a_point, b);
        None
    }

    pub(super) fn multiscalar_mul(
        scalars: &[Scalar],
        points: &[impl EdwardsRepresentative],
    ) -> Option<EdwardsPoint> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(ifma::multiscalar_mul(scalars, points));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(asm::multiscalar_mul(backend, scalars, points));
        }
        let _ = (scalars, points);
        None
    }
}

#[cfg(feature = "ifma")]
pub(crate) mod ifma;

#[cfg(feature = "asm")]
pub(crate) mod asm;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn niels_tables_match_generator_multiples() {
        let generator = EdwardsPoint::GENERATOR;
        let mut teeth = [generator; 30];
        for i in 1..teeth.len() {
            let mut point = teeth[i - 1];
            for _ in 0..14 {
                point = point.double();
            }
            teeth[i] = point;
        }
        for (comb, table) in BASEPOINT_COMB.iter().enumerate() {
            let offset = 6 * comb;
            for (digit, niels) in table.iter().enumerate() {
                let mut expected = teeth[offset + 5];
                for tooth in 0..5 {
                    let point = teeth[offset + tooth];
                    expected += if digit & (1 << tooth) == 0 {
                        -point
                    } else {
                        point
                    };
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
        for (i, niels) in BASEPOINT_ODD.iter().enumerate() {
            assert_eq!(
                generator.add_niels(niels),
                generator + expected,
                "odd entry {i}"
            );
            expected += step;
        }
    }

    #[test]
    fn width_eight_wnaf_boundary_digits() {
        for (value, low, high_bit) in [(127, 127, 0), (129, -127, 8), (0xffff, -1, 16)] {
            let (digits, len) = wnaf(&Scalar::from_u64(value), 8);
            let mut expected = [0; WNAF_BITS];
            expected[0] = low;
            if high_bit != 0 {
                expected[high_bit] = 1;
            }
            assert_eq!(len, high_bit + 1);
            assert_eq!(digits, expected);
        }

        let point = EdwardsPoint::GENERATOR.double();
        let a = Scalar::from_u64(19);
        let b = Scalar::from_u64(129);
        assert_eq!(
            EdwardsPoint::vartime_double_scalar_mul_basepoint(&a, &point, &b),
            point.mul_scalar(&a) + EdwardsPoint::mul_base(&b)
        );
    }
}
