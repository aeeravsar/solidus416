//! Arithmetic modulo the 414-bit Liquidus416 field prime.

use core::{fmt, ops};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

use crate::arithmetic;

const P: [u64; 7] = [
    0xb2a5_6446_a812_1c4d,
    0x3eb0_603a_9b67_215f,
    0x8073_4c25_116b_c64c,
    0xffff_ffff_ffff_8b74,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_3fff_ffff,
];
const P_MINUS_ONE: [u64; 7] = {
    let mut limbs = P;
    limbs[0] -= 1;
    limbs
};
const P_MINUS_5_DIV_8: [u64; 7] = [
    0xf654_ac88_d502_4389,
    0x87d6_0c07_536c_e42b,
    0x900e_6984_a22d_78c9,
    0xffff_ffff_ffff_f16e,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_07ff_ffff,
];
const C: [u64; 4] = [
    0x4d5a_9bb9_57ed_e3b3,
    0xc14f_9fc5_6498_dea0,
    0x7f8c_b3da_ee94_39b3,
    0x0000_0000_0000_748b,
];
// 2^448 mod p = 2^34 * (2^414 - p).
const WIDE_C: [u64; 4] = [
    0x5fb7_8ecc_0000_0000,
    0x9263_7a81_356a_6ee5,
    0xba50_e6cf_053e_7f15,
    0x0001_d22d_fe32_cf6b,
];
const TOP_BITS: usize = 30;

/// A canonical integer in `[0, p)` stored as seven little-endian limbs.
#[derive(Clone, Copy, Default, Zeroize)]
pub struct FieldElement([u64; 7]);

impl FieldElement {
    /// The additive identity `0`.
    pub const ZERO: Self = Self::from_u64(0);
    /// The multiplicative identity `1`.
    pub const ONE: Self = Self::from_u64(1);
    /// The field element `-1 mod p`.
    pub const MINUS_ONE: Self = Self(P_MINUS_ONE);
    /// The even square root of `-1 mod p`.
    pub const SQRT_M1: Self = Self([
        0x848d_e7fa_afca_a828,
        0xd677_9324_cc6a_ff1a,
        0xef37_ce1b_c8d2_4b5f,
        0xf107_4e5e_068e_8746,
        0x1a60_5d52_43e7_254e,
        0x1556_653e_ab0d_b33c,
        0x0000_0000_3357_810e,
    ]);

    pub(crate) const fn from_limbs(limbs: [u64; 7]) -> Self {
        Self(limbs)
    }

    /// Constructs a field element from a 64-bit unsigned integer.
    pub const fn from_u64(value: u64) -> Self {
        Self::from_limbs([value, 0, 0, 0, 0, 0, 0])
    }

    /// Encodes the canonical representative as 52 little-endian bytes.
    pub fn to_bytes(&self) -> [u8; 52] {
        arithmetic::encode(&self.0)
    }

    /// Decodes a 52-byte little-endian integer if it is below `p`.
    pub fn from_bytes_canonical(bytes: &[u8; 52]) -> CtOption<Self> {
        let (limbs, valid) = arithmetic::decode_canonical(bytes, &P);
        CtOption::new(Self(limbs), valid)
    }

    /// Reduces a 52-byte little-endian integer modulo `p`.
    pub fn from_bytes_mod_p(bytes: &[u8; 52]) -> Self {
        let limbs = arithmetic::decode(bytes);
        Self(arithmetic::reduce_narrow::<TOP_BITS>(&limbs, &C, &P))
    }

    /// Reduces a 104-byte little-endian integer modulo `p`.
    pub fn from_bytes_mod_p_wide(bytes: &[u8; 104]) -> Self {
        let limbs = arithmetic::decode_wide(bytes);
        Self::reduce_wide(&limbs)
    }

    /// Returns `self + rhs mod p`.
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        Self(arithmetic::add(&self.0, &rhs.0, &P))
    }

    /// Returns `self - rhs mod p`.
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(arithmetic::sub(&self.0, &rhs.0, &P))
    }

    /// Returns `self * rhs mod p`.
    pub fn mul(&self, rhs: &Self) -> Self {
        let product = arithmetic::mul(&self.0, &rhs.0);
        Self::reduce_wide(&product)
    }

    /// Returns `self^2 mod p`.
    pub fn square(&self) -> Self {
        let product = arithmetic::square(&self.0);
        Self::reduce_wide(&product)
    }

    /// Returns `self * k mod p` for a 32-bit unsigned integer `k`.
    pub fn mul_small(&self, k: u32) -> Self {
        let product = arithmetic::mul_small(&self.0, k);
        Self(arithmetic::reduce_narrow::<TOP_BITS>(&product, &C, &P))
    }

    /// Returns `-self mod p`.
    #[inline]
    pub fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Returns `2 * self mod p`.
    #[inline]
    pub fn double(&self) -> Self {
        self.add(self)
    }

    /// Returns the multiplicative inverse, with zero mapped to zero.
    pub fn invert(&self) -> Self {
        // 8 * ((p - 5) / 8) + 3 = p - 2.
        let square = self.square();
        let cube = square.mul(self);
        let mut inverse = self.pow_p_minus_5_div_8();
        let mut i = 0;
        while i < 3 {
            inverse = inverse.square();
            i += 1;
        }
        inverse.mul(&cube)
    }

    /// Replaces each element with its multiplicative inverse, preserving zeros.
    ///
    /// Uses one inversion per chunk of up to 64 elements. The slice length is public.
    pub fn batch_invert(mut inputs: &mut [Self]) {
        let mut prefixes = Zeroizing::new([Self::ONE; 64]);
        while !inputs.is_empty() {
            let len = inputs.len().min(prefixes.len());
            let (chunk, rest) = inputs.split_at_mut(len);
            let mut product = Self::ONE;
            let mut i = 0;
            while i < len {
                prefixes[i] = product;
                let element = Self::conditional_select(&chunk[i], &Self::ONE, chunk[i].is_zero());
                product = product.mul(&element);
                i += 1;
            }
            let mut inverse = product.invert();
            while i != 0 {
                i -= 1;
                let zero = chunk[i].is_zero();
                let element = Self::conditional_select(&chunk[i], &Self::ONE, zero);
                let value = inverse.mul(&prefixes[i]);
                chunk[i] = Self::conditional_select(&value, &Self::ZERO, zero);
                inverse = inverse.mul(&element);
            }
            inputs = rest;
        }
    }

    /// Returns whether this field element equals zero.
    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Returns the least significant bit of the canonical representative.
    pub fn is_negative(&self) -> Choice {
        Choice::from((self.0[0] & 1) as u8)
    }

    /// Returns the even representative in `{self, -self}`.
    pub fn ct_abs(&self) -> Self {
        let negative = self.neg();
        Self::conditional_select(self, &negative, self.is_negative())
    }

    #[inline(always)]
    fn square_n(&self, n: usize) -> Self {
        let mut result = *self;
        let mut i = 0;
        while i < n {
            result = result.square();
            i += 1;
        }
        result
    }

    /// Raises this element to `(p - 5) / 8`.
    pub fn pow_p_minus_5_div_8(&self) -> Self {
        // Append a block of b ones to a block of a ones by raising the
        // latter to 2^b and multiplying by the power for b ones.
        let ones2 = self.square().mul(self);
        let ones3 = ones2.square().mul(self);
        let ones5 = ones3.square_n(2).mul(&ones2);
        let ones10 = ones5.square_n(5).mul(&ones5);
        let ones20 = ones10.square_n(10).mul(&ones10);
        let ones25 = ones20.square_n(5).mul(&ones5);
        let ones50 = ones25.square_n(25).mul(&ones25);
        let ones100 = ones50.square_n(50).mul(&ones50);
        let ones200 = ones100.square_n(100).mul(&ones100);
        let mut result = ones200.square_n(3).mul(&ones3);

        let mut powers = [Self::ONE; 16];
        powers[1] = *self;
        let mut i = 2;
        while i < 16 {
            powers[i] = powers[i - 1].mul(self);
            i += 1;
        }

        // Process the remaining 208 bits in four-bit windows. The table index is public.
        i = 208;
        while i != 0 {
            i -= 4;
            result = result.square_n(4);
            let nibble = ((P_MINUS_5_DIV_8[i >> 6] >> (i & 63)) & 15) as usize;
            result = result.mul(&powers[nibble]);
        }
        result
    }

    /// Returns the square flag and an even root for the ratio `u/v`.
    ///
    /// For nonzero `v`, the root is of `u/v` if the flag is set and of
    /// `SQRT_M1 * u/v` otherwise. A zero denominator returns `(0, 0)`.
    pub fn sqrt_ratio_i(u: &Self, v: &Self) -> (Choice, Self) {
        let v2 = v.square();
        let v3 = v2.mul(v);
        let v4 = v2.square();
        let v7 = v3.mul(&v4);
        let base = u.mul(&v7);
        let power = base.pow_p_minus_5_div_8();
        let uv3 = u.mul(&v3);
        let root = uv3.mul(&power);
        let root_squared = root.square();
        let check = v.mul(&root_squared);

        let minus_u = u.neg();
        let minus_ui = minus_u.mul(&Self::SQRT_M1);
        let is_u = check.ct_eq(u);
        let is_minus_u = check.ct_eq(&minus_u);
        let rotate = is_minus_u | check.ct_eq(&minus_ui);
        let rotated = root.mul(&Self::SQRT_M1);
        let selected = Self::conditional_select(&root, &rotated, rotate);
        let even = selected.ct_abs();
        let nonzero_denominator = !v.is_zero();
        (
            (is_u | is_minus_u) & nonzero_denominator,
            Self::conditional_select(&Self::ZERO, &even, nonzero_denominator),
        )
    }

    #[inline]
    fn reduce_wide(limbs: &[u64; 14]) -> Self {
        Self(arithmetic::reduce_wide::<TOP_BITS>(limbs, &C, &WIDE_C, &P))
    }
}

impl fmt::Debug for FieldElement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("FieldElement(..)")
    }
}

impl ConstantTimeEq for FieldElement {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for FieldElement {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self(arithmetic::select(&a.0, &b.0, choice))
    }
}

impl PartialEq for FieldElement {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for FieldElement {}

macro_rules! impl_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident) => {
        impl ops::$trait for &FieldElement {
            type Output = FieldElement;

            fn $method(self, rhs: Self) -> FieldElement {
                FieldElement::$method(self, rhs)
            }
        }

        impl ops::$trait for FieldElement {
            type Output = Self;

            fn $method(self, rhs: Self) -> Self {
                Self::$method(&self, &rhs)
            }
        }

        impl ops::$trait<&FieldElement> for FieldElement {
            type Output = Self;

            fn $method(self, rhs: &Self) -> Self {
                Self::$method(&self, rhs)
            }
        }

        impl ops::$trait<FieldElement> for &FieldElement {
            type Output = FieldElement;

            fn $method(self, rhs: FieldElement) -> FieldElement {
                FieldElement::$method(self, &rhs)
            }
        }

        impl ops::$assign_trait for FieldElement {
            fn $assign_method(&mut self, rhs: Self) {
                *self = Self::$method(self, &rhs);
            }
        }

        impl ops::$assign_trait<&FieldElement> for FieldElement {
            fn $assign_method(&mut self, rhs: &Self) {
                *self = Self::$method(self, rhs);
            }
        }
    };
}

impl_binop!(Add, add, AddAssign, add_assign);
impl_binop!(Sub, sub, SubAssign, sub_assign);
impl_binop!(Mul, mul, MulAssign, mul_assign);

impl ops::Neg for FieldElement {
    type Output = Self;

    fn neg(self) -> Self {
        Self::neg(&self)
    }
}

impl ops::Neg for &FieldElement {
    type Output = FieldElement;

    fn neg(self) -> FieldElement {
        FieldElement::neg(self)
    }
}
