//! Arithmetic modulo the Solidus416 prime subgroup order.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

const ORDER: [u64; 7] = [
    0xb2a5_6446_a812_1c4d,
    0x3eb0_603a_9b67_215f,
    0x8073_4c25_116b_c64c,
    0xffff_ffff_ffff_8b74,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_3fff_ffff,
];
const ORDER_MINUS_ONE: [u64; 7] = {
    let mut limbs = ORDER;
    limbs[0] -= 1;
    limbs
};
const ORDER_MINUS_TWO: [u64; 7] = {
    let mut limbs = ORDER;
    limbs[0] -= 2;
    limbs
};
// n = 2^414 - c, so 2^448 = 2^34 * c mod n.
const C: [u64; 7] = [
    0x4d5a_9bb9_57ed_e3b3,
    0xc14f_9fc5_6498_dea0,
    0x7f8c_b3da_ee94_39b3,
    0x0000_0000_0000_748b,
    0,
    0,
    0,
];
const SCALED_C: [u64; 4] = [
    0x5fb7_8ecc_0000_0000,
    0x9263_7a81_356a_6ee5,
    0xba50_e6cf_053e_7f15,
    0x0001_d22d_fe32_cf6b,
];
const MASK_30: u64 = (1 << 30) - 1;

/// A canonical integer in `[0, n)` stored as seven little-endian limbs.
#[derive(Clone, Copy, Zeroize)]
pub struct Scalar(pub(crate) [u64; 7]);

impl Scalar {
    /// The additive identity `0`.
    pub const ZERO: Self = Self::from_u64(0);
    /// The multiplicative identity `1`.
    pub const ONE: Self = Self::from_u64(1);
    /// The scalar `-1 mod n` (`n - 1`).
    pub const MINUS_ONE: Self = Self(ORDER_MINUS_ONE);

    /// Constructs a canonical scalar from a 64-bit unsigned integer.
    pub const fn from_u64(value: u64) -> Self {
        Self([value, 0, 0, 0, 0, 0, 0])
    }

    /// Encodes the canonical value as 52 little-endian bytes.
    pub fn to_bytes(&self) -> [u8; 52] {
        let mut bytes = [0; 52];
        let mut i = 0usize;
        while i < 52 {
            bytes[i] = (self.0[i >> 3] >> (8 * (i & 7))) as u8;
            i += 1;
        }
        bytes
    }

    /// Decodes a 52-byte little-endian integer if its value is below `n`.
    pub fn from_canonical_bytes(bytes: &[u8; 52]) -> CtOption<Self> {
        let decoded = Self(unpack_52(bytes));
        let (mut difference, valid) = sub_limbs(&decoded.0, &ORDER);
        difference.zeroize();
        CtOption::new(
            Self::conditional_select(&Self::ZERO, &decoded, valid),
            valid,
        )
    }

    /// Reduces a 52-byte little-endian integer modulo `n`.
    pub fn from_bytes_mod_order(bytes: &[u8; 52]) -> Self {
        let mut wide = [0; 14];
        let limbs = unpack_52(bytes);
        let mut i = 0;
        while i < 7 {
            wide[i] = limbs[i];
            i += 1;
        }
        reduce_wide(&wide)
    }

    /// Reduces a 104-byte little-endian integer modulo `n`.
    pub fn from_bytes_mod_order_wide(bytes: &[u8; 104]) -> Self {
        let limbs = unpack_104(bytes);
        reduce_wide(&limbs)
    }

    /// Returns `self + rhs mod n`.
    pub fn add(&self, rhs: &Self) -> Self {
        // The sum is below 2n, so it fits in seven limbs.
        let sum = add_limbs(&self.0, &rhs.0);
        Self(subtract_order(&sum))
    }

    /// Returns `2 * self mod n`.
    #[inline]
    pub fn double(&self) -> Self {
        self.add(self)
    }

    /// Returns `self - rhs mod n`.
    pub fn sub(&self, rhs: &Self) -> Self {
        let (mut difference, borrow) = sub_limbs(&self.0, &rhs.0);
        let mut carry = 0;
        let mut i = 0usize;
        // On borrow the correction wraps away the implicit 2^448.
        while i < 7 {
            let correction = u64::conditional_select(&0, &ORDER[i], borrow);
            difference[i] = adc(difference[i], correction, &mut carry);
            i += 1;
        }
        Self(difference)
    }

    /// Returns `self * rhs mod n`.
    pub fn mul(&self, rhs: &Self) -> Self {
        // The product of two 414-bit scalars has a zero fourteenth limb.
        let product = schoolbook_mul::<7, 7, 14, 0, 7>(&self.0, &rhs.0);
        reduce_wide(&product)
    }

    /// Returns `self^2 mod n`.
    pub fn square(&self) -> Self {
        self.mul(self)
    }

    /// Returns `-self mod n`.
    pub fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Computes `self^(n - 2) mod n`, with zero mapping to zero.
    pub fn invert(&self) -> Self {
        let mut result = Zeroizing::new(Self::ONE);
        let mut i = 414usize;
        while i != 0 {
            i -= 1;
            *result = Scalar::mul(&result, &result);
            // The exponent and bit index are public constants.
            if (ORDER_MINUS_TWO[i >> 6] >> (i & 63)) & 1 == 1 {
                *result = Scalar::mul(&result, self);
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
                product *= element;
                i += 1;
            }

            let mut inverse = product.invert();
            while i > 0 {
                i -= 1;
                let zero = chunk[i].is_zero();
                let element = Self::conditional_select(&chunk[i], &Self::ONE, zero);
                chunk[i] = Self::conditional_select(&(inverse * prefixes[i]), &Self::ZERO, zero);
                inverse *= element;
            }
            inputs = rest;
        }
    }

    /// Returns whether this scalar equals zero.
    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Returns the bit at public index `i`, with bit zero the least significant.
    /// Indices at or above 414 return zero.
    pub fn bit(&self, i: usize) -> Choice {
        let limb = if i < 414 { self.0[i >> 6] } else { 0 };
        Choice::from(((limb >> (i & 63)) & 1) as u8)
    }
}

fn unpack_words<const N: usize, const WORDS: usize, const BYTES: usize>(
    bytes: &[u8; BYTES],
) -> [u64; N] {
    let mut limbs = [0; N];
    let mut i = 0usize;
    while i < WORDS {
        let j = 8 * i;
        limbs[i] = u64::from_le_bytes([
            bytes[j],
            bytes[j + 1],
            bytes[j + 2],
            bytes[j + 3],
            bytes[j + 4],
            bytes[j + 5],
            bytes[j + 6],
            bytes[j + 7],
        ]);
        i += 1;
    }
    limbs
}

fn unpack_52(bytes: &[u8; 52]) -> [u64; 7] {
    let mut limbs = unpack_words::<7, 6, 52>(bytes);
    limbs[6] = u64::from(u32::from_le_bytes([
        bytes[48], bytes[49], bytes[50], bytes[51],
    ]));
    limbs
}

fn unpack_104(bytes: &[u8; 104]) -> [u64; 14] {
    unpack_words::<14, 13, 104>(bytes)
}

fn adc(a: u64, b: u64, carry: &mut u64) -> u64 {
    let sum = u128::from(a)
        .wrapping_add(u128::from(b))
        .wrapping_add(u128::from(*carry));
    *carry = (sum >> 64) as u64;
    sum as u64
}

fn add_limbs(a: &[u64; 7], b: &[u64; 7]) -> [u64; 7] {
    let mut carry = 0;
    let mut sum = [0; 7];
    let mut i = 0usize;
    while i < 7 {
        sum[i] = adc(a[i], b[i], &mut carry);
        i += 1;
    }
    sum
}

fn sub_limbs(a: &[u64; 7], b: &[u64; 7]) -> ([u64; 7], Choice) {
    let mut borrow = false;
    let mut difference = [0; 7];
    let mut i = 0usize;
    while i < 7 {
        let (limb, borrow_b) = a[i].overflowing_sub(b[i]);
        let (limb, borrow_in) = limb.overflowing_sub(u64::from(borrow));
        borrow = borrow_b | borrow_in;
        difference[i] = limb;
        i += 1;
    }
    (difference, Choice::from(u8::from(borrow)))
}

// For an input below 2n, return its canonical representative.
fn subtract_order(limbs: &[u64; 7]) -> [u64; 7] {
    let (mut difference, borrow) = sub_limbs(limbs, &ORDER);
    let mut reduced = [0; 7];
    let mut i = 0usize;
    while i < 7 {
        reduced[i] = u64::conditional_select(&difference[i], &limbs[i], borrow);
        i += 1;
    }
    difference.zeroize();
    reduced
}

// Multiply the limbs of a in START..END, treating a[START] as the low limb.
fn schoolbook_mul<
    const A: usize,
    const B: usize,
    const N: usize,
    const START: usize,
    const END: usize,
>(
    a: &[u64; A],
    b: &[u64; B],
) -> [u64; N] {
    let mut product = [0; N];
    let mut i = 0usize;
    while i < END - START {
        let a_limb = a[START + i];
        let mut carry = 0;
        let mut j = 0usize;
        while j < B {
            // A limb product plus two limbs is at most 2^128 - 1.
            let word = u128::from(a_limb)
                .wrapping_mul(u128::from(b[j]))
                .wrapping_add(u128::from(product[i + j]))
                .wrapping_add(u128::from(carry));
            product[i + j] = word as u64;
            carry = (word >> 64) as u64;
            j += 1;
        }
        product[i + B] = carry;
        i += 1;
    }
    product
}

fn fold_448<const A: usize, const END: usize, const N: usize>(limbs: &[u64; A]) -> [u64; N] {
    // Replace low + 2^448 * high with low + (2^34 * c) * high.
    let mut folded = schoolbook_mul::<A, 4, N, 7, END>(limbs, &SCALED_C);
    let mut carry = 0;
    let mut i = 0usize;
    while i < 7 {
        folded[i] = adc(folded[i], limbs[i], &mut carry);
        i += 1;
    }
    while i < N {
        folded[i] = adc(folded[i], 0, &mut carry);
        i += 1;
    }
    folded
}

// The input is below 2^832, so the fourteenth limb is zero.
fn reduce_wide(limbs: &[u64; 14]) -> Scalar {
    // Since 2^34 * c < 2^241, the first fold is below 2^448 + 2^625 < 2^626.
    let first = fold_448::<14, 13, 10>(limbs);
    // The next fold is below 2^448 + 2^419 < 2^449.
    let second = fold_448::<10, 10, 8>(&first);
    // Split at bit 414 and replace the high part (below 2^35) with high * c.
    let high = (second[6] >> 30) | (second[7] << 34);
    let mut folded = [
        second[0],
        second[1],
        second[2],
        second[3],
        second[4],
        second[5],
        second[6] & MASK_30,
    ];
    let mut carry = 0;
    let mut i = 0usize;
    while i < 7 {
        let word = u128::from(high)
            .wrapping_mul(u128::from(C[i]))
            .wrapping_add(u128::from(folded[i]))
            .wrapping_add(u128::from(carry));
        carry = (word >> 64) as u64;
        folded[i] = word as u64;
        i += 1;
    }
    // This last fold is below 2^414 + 2^35 * c < 2n.
    Scalar(subtract_order(&folded))
}

impl fmt::Debug for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Scalar(..)")
    }
}

impl Default for Scalar {
    fn default() -> Self {
        Self::ZERO
    }
}

impl ConstantTimeEq for Scalar {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for Scalar {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut limbs = [0; 7];
        let mut i = 0usize;
        while i < 7 {
            limbs[i] = u64::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(limbs)
    }
}

impl PartialEq for Scalar {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for Scalar {}

macro_rules! impl_binop {
    ($trait:ident, $op:ident, $assign_trait:ident, $assign:ident) => {
        impl $trait<&Scalar> for &Scalar {
            type Output = Scalar;

            fn $op(self, rhs: &Scalar) -> Scalar {
                Scalar::$op(self, rhs)
            }
        }

        impl $trait for Scalar {
            type Output = Scalar;

            fn $op(self, rhs: Scalar) -> Scalar {
                Scalar::$op(&self, &rhs)
            }
        }

        impl $trait<&Scalar> for Scalar {
            type Output = Scalar;

            fn $op(self, rhs: &Scalar) -> Scalar {
                Scalar::$op(&self, rhs)
            }
        }

        impl $trait<Scalar> for &Scalar {
            type Output = Scalar;

            fn $op(self, rhs: Scalar) -> Scalar {
                Scalar::$op(self, &rhs)
            }
        }

        impl $assign_trait for Scalar {
            fn $assign(&mut self, rhs: Scalar) {
                *self = Scalar::$op(self, &rhs);
            }
        }

        impl $assign_trait<&Scalar> for Scalar {
            fn $assign(&mut self, rhs: &Scalar) {
                *self = Scalar::$op(self, rhs);
            }
        }
    };
}

impl_binop!(Add, add, AddAssign, add_assign);
impl_binop!(Sub, sub, SubAssign, sub_assign);
impl_binop!(Mul, mul, MulAssign, mul_assign);

impl Neg for Scalar {
    type Output = Scalar;

    fn neg(self) -> Scalar {
        Scalar::neg(&self)
    }
}

impl Neg for &Scalar {
    type Output = Scalar;

    fn neg(self) -> Scalar {
        Scalar::neg(self)
    }
}
