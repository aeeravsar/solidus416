//! Arithmetic modulo the 412-bit Liquidus416 subgroup order.

use core::{fmt, ops};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

use crate::arithmetic;

const N: [u64; 7] = [
    0x2f57_e705_4011_6f6d,
    0xdb8e_d9a6_89fc_060b,
    0x2c1c_a548_d70c_89b9,
    0xffff_ffff_ffff_d321,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_0fff_ffff,
];
const N_MINUS_ONE: [u64; 7] = {
    let mut limbs = N;
    limbs[0] -= 1;
    limbs
};
const N_MINUS_TWO: [u64; 7] = {
    let mut limbs = N;
    limbs[0] -= 2;
    limbs
};
const C: [u64; 4] = [
    0xd0a8_18fa_bfee_9093,
    0x2471_2659_7603_f9f4,
    0xd3e3_5ab7_28f3_7646,
    0x0000_0000_0000_2cde,
];
// 2^448 mod n = 2^36 * (2^412 - n).
const WIDE_C: [u64; 4] = [
    0xfee9_0930_0000_0000,
    0x603f_9f4d_0a81_8fab,
    0x8f37_6462_4712_6597,
    0x0002_cded_3e35_ab72,
];
const TOP_BITS: usize = 28;
const BITS: usize = 384 + TOP_BITS;

/// A canonical integer in `[0, n)` stored as seven little-endian limbs.
#[derive(Clone, Copy, Default, Zeroize)]
pub struct Scalar([u64; 7]);

impl Scalar {
    /// The additive identity `0`.
    pub const ZERO: Self = Self::from_u64(0);
    /// The multiplicative identity `1`.
    pub const ONE: Self = Self::from_u64(1);
    /// The scalar `-1 mod n`.
    pub const MINUS_ONE: Self = Self(N_MINUS_ONE);

    /// Constructs a scalar from a 64-bit unsigned integer.
    pub const fn from_u64(value: u64) -> Self {
        Self([value, 0, 0, 0, 0, 0, 0])
    }

    /// Encodes the canonical representative as 52 little-endian bytes.
    pub fn to_bytes(&self) -> [u8; 52] {
        arithmetic::encode(&self.0)
    }

    /// Decodes a 52-byte little-endian integer if it is below `n`.
    pub fn from_canonical_bytes(bytes: &[u8; 52]) -> CtOption<Self> {
        let (limbs, valid) = arithmetic::decode_canonical(bytes, &N);
        CtOption::new(Self(limbs), valid)
    }

    /// Reduces a 52-byte little-endian integer modulo `n`.
    pub fn from_bytes_mod_order(bytes: &[u8; 52]) -> Self {
        let limbs = arithmetic::decode(bytes);
        Self(arithmetic::reduce_narrow::<TOP_BITS>(&limbs, &C, &N))
    }

    /// Reduces a 104-byte little-endian integer modulo `n`.
    pub fn from_bytes_mod_order_wide(bytes: &[u8; 104]) -> Self {
        let limbs = arithmetic::decode_wide(bytes);
        Self::reduce_wide(&limbs)
    }

    /// Returns `self + rhs mod n`.
    pub fn add(&self, rhs: &Self) -> Self {
        Self(arithmetic::add(&self.0, &rhs.0, &N))
    }

    /// Returns `2 * self mod n`.
    #[inline]
    pub fn double(&self) -> Self {
        self.add(self)
    }

    /// Returns `self - rhs mod n`.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(arithmetic::sub(&self.0, &rhs.0, &N))
    }

    /// Returns `self * rhs mod n`.
    pub fn mul(&self, rhs: &Self) -> Self {
        let product = arithmetic::mul(&self.0, &rhs.0);
        Self::reduce_wide(&product)
    }

    /// Returns `self^2 mod n`.
    pub fn square(&self) -> Self {
        self.mul(self)
    }

    /// Returns `-self mod n`.
    pub fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Returns the multiplicative inverse, with zero mapped to zero.
    pub fn invert(&self) -> Self {
        let mut result = Zeroizing::new(*self);
        let mut i = BITS - 1;
        while i != 0 {
            i -= 1;
            let square = arithmetic::square(&result.0);
            *result = Self::reduce_wide(&square);
            // The exponent and bit index are public constants.
            if (N_MINUS_TWO[i >> 6] >> (i & 63)) & 1 == 1 {
                *result = result.mul(self);
            }
        }
        *result
    }

    /// Replaces each scalar with its multiplicative inverse, preserving zeros.
    ///
    /// Uses one inversion per chunk of at most 64 scalars and runs in constant
    /// time with respect to the scalars. The slice length is public.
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

    /// Returns whether this scalar equals zero.
    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Returns the bit at public index `i`, starting from the least significant.
    /// Indices at or above 412 return zero.
    #[inline]
    pub fn bit(&self, i: usize) -> Choice {
        let limb = if i < BITS { self.0[i >> 6] } else { 0 };
        Choice::from(((limb >> (i & 63)) & 1) as u8)
    }

    fn reduce_wide(limbs: &[u64; 14]) -> Self {
        Self(arithmetic::reduce_wide::<TOP_BITS>(limbs, &C, &WIDE_C, &N))
    }
}

impl fmt::Debug for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Scalar(..)")
    }
}

impl ConstantTimeEq for Scalar {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for Scalar {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self(arithmetic::select(&a.0, &b.0, choice))
    }
}

impl PartialEq for Scalar {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for Scalar {}

macro_rules! impl_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident) => {
        impl ops::$trait for &Scalar {
            type Output = Scalar;

            fn $method(self, rhs: Self) -> Scalar {
                Scalar::$method(self, rhs)
            }
        }

        impl ops::$trait for Scalar {
            type Output = Self;

            fn $method(self, rhs: Self) -> Self {
                Self::$method(&self, &rhs)
            }
        }

        impl ops::$trait<&Scalar> for Scalar {
            type Output = Self;

            fn $method(self, rhs: &Self) -> Self {
                Self::$method(&self, rhs)
            }
        }

        impl ops::$trait<Scalar> for &Scalar {
            type Output = Scalar;

            fn $method(self, rhs: Scalar) -> Scalar {
                Scalar::$method(self, &rhs)
            }
        }

        impl ops::$assign_trait for Scalar {
            fn $assign_method(&mut self, rhs: Self) {
                *self = Self::$method(self, &rhs);
            }
        }

        impl ops::$assign_trait<&Scalar> for Scalar {
            fn $assign_method(&mut self, rhs: &Self) {
                *self = Self::$method(self, rhs);
            }
        }
    };
}

impl_binop!(Add, add, AddAssign, add_assign);
impl_binop!(Sub, sub, SubAssign, sub_assign);
impl_binop!(Mul, mul, MulAssign, mul_assign);

impl ops::Neg for Scalar {
    type Output = Self;

    fn neg(self) -> Self {
        Self::neg(&self)
    }
}

impl ops::Neg for &Scalar {
    type Output = Scalar;

    fn neg(self) -> Scalar {
        Scalar::neg(self)
    }
}
