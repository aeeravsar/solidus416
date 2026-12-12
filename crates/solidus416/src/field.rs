//! Solidus416 field arithmetic modulo `2^416 - 2^208 - 1`.

use core::{fmt, ops};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::Zeroize;

const LIMB_BITS: usize = 52;
const MASK: u64 = (1 << LIMB_BITS) - 1;
const MODULUS: [u64; 8] = [MASK, MASK, MASK, MASK, MASK - 1, MASK, MASK, MASK];

/// A field element stored as eight little-endian radix-2^52 limbs.
///
/// Each limb is below `2^52`. A representative can be as large as `2^416 - 1`.
/// Encoding, equality, and sign use the canonical representative modulo `p`.
#[derive(Clone, Copy, Default, Zeroize)]
pub struct FieldElement(pub(crate) [u64; 8]);

impl FieldElement {
    /// The additive identity `0`.
    pub const ZERO: Self = Self([0; 8]);
    /// The multiplicative identity `1`.
    pub const ONE: Self = Self::from_u64(1);
    /// The field element `-1 mod p`.
    pub const MINUS_ONE: Self = Self([MASK - 1, MASK, MASK, MASK, MASK - 1, MASK, MASK, MASK]);

    /// Constructs a field element from a 64-bit unsigned integer.
    pub const fn from_u64(v: u64) -> Self {
        Self([v & MASK, v >> LIMB_BITS, 0, 0, 0, 0, 0, 0])
    }

    /// Decodes a little-endian integer modulo `p`, accepting all 52-byte inputs.
    pub fn from_bytes_mod_p(bytes: &[u8; 52]) -> Self {
        let mut limbs = [0; 8];
        // Each pair of 52-bit limbs occupies 13 bytes and shares byte 6.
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
    pub fn from_bytes_canonical(bytes: &[u8; 52]) -> CtOption<Self> {
        let value = Self::from_bytes_mod_p(bytes);
        let (_, borrowed) = value.subtract_modulus();
        CtOption::new(
            Self::conditional_select(&Self::ZERO, &value, borrowed),
            borrowed,
        )
    }

    /// Encodes the canonical representative as 52 little-endian bytes.
    pub fn to_bytes(&self) -> [u8; 52] {
        let limbs = self.canonical().0;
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

    fn subtract_modulus(&self) -> (Self, Choice) {
        let mut borrow = 0;
        let mut difference = [0; 8];
        let mut i = 0;
        while i < 8 {
            // Each difference is in [-2^52, 2^52 - 1], so its top bit is the borrow.
            let limb = self.0[i].wrapping_sub(MODULUS[i].wrapping_add(borrow));
            borrow = limb >> 63;
            difference[i] = limb & MASK;
            i += 1;
        }
        (Self(difference), Choice::from(borrow as u8))
    }

    fn canonical(&self) -> Self {
        let (difference, borrowed) = self.subtract_modulus();
        Self::conditional_select(&difference, self, borrowed)
    }

    /// Returns `self + rhs mod p`.
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        let mut sum = [0; 8];
        let mut i = 0;
        while i < 8 {
            sum[i] = self.0[i].wrapping_add(rhs.0[i]);
            i += 1;
        }
        Self::carry_reduce_u64(sum)
    }

    /// Returns `self - rhs mod p`.
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        // Add 2p limbwise so that subtracting any weakly reduced limb is safe.
        let mut difference = [0; 8];
        let mut i = 0;
        while i < 8 {
            difference[i] = self.0[i]
                .wrapping_add(MODULUS[i] << 1)
                .wrapping_sub(rhs.0[i]);
            i += 1;
        }
        Self::carry_reduce_u64(difference)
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

    /// Returns `self * rhs mod p`.
    ///
    /// Goldilocks Karatsuba uses three four-by-four products, for 48 limb
    /// multiplications. The reduction uses additions and shifts.
    pub fn mul(&self, rhs: &Self) -> Self {
        let a = &self.0;
        let b = &rhs.0;
        let a_sum = Self::sum_halves(a);
        let b_sum = Self::sum_halves(b);
        let low = Self::mul_four(a, b, 0);
        let high = Self::mul_four(a, b, 4);
        let sum = Self::mul_four(&a_sum, &b_sum, 0);

        Self::karatsuba_reduce(&low, &high, &sum)
    }

    #[inline]
    fn karatsuba_reduce(low: &[u128; 7], high: &[u128; 7], sum: &[u128; 7]) -> Self {
        // In base T = 2^208, use T^2 = T + 1 to write the product as
        // (low + high) + (sum - low)T. Each coefficient of sum contains the
        // corresponding coefficient of low, so the differences are unsigned.
        let mut columns = [0; 8];
        let mut i = 0;
        while i < 4 {
            columns[i] = low[i].wrapping_add(high[i]);
            columns[i + 4] = sum[i].wrapping_sub(low[i]);
            i += 1;
        }
        // The last three coefficients of (sum - low)T contribute to both
        // halves via T^2 = T + 1. In the high half, low[i + 4] cancels.
        i = 0;
        while i < 3 {
            columns[i] = columns[i].wrapping_add(sum[i + 4].wrapping_sub(low[i + 4]));
            columns[i + 4] = columns[i + 4]
                .wrapping_add(high[i + 4])
                .wrapping_add(sum[i + 4]);
            i += 1;
        }
        Self::carry_reduce(columns)
    }

    #[inline]
    fn sum_halves(a: &[u64; 8]) -> [u64; 4] {
        [
            a[0].wrapping_add(a[4]),
            a[1].wrapping_add(a[5]),
            a[2].wrapping_add(a[6]),
            a[3].wrapping_add(a[7]),
        ]
    }

    #[inline]
    fn mul_four<const N: usize>(a: &[u64; N], b: &[u64; N], offset: usize) -> [u128; 7] {
        let mut product = [0u128; 7];
        let mut i = 0;
        while i < 4 {
            let mut j = 0;
            while j < 4 {
                let term = u128::from(a[offset + i]).wrapping_mul(u128::from(b[offset + j]));
                product[i + j] = product[i + j].wrapping_add(term);
                j += 1;
            }
            i += 1;
        }
        product
    }

    #[inline]
    fn square_four<const N: usize>(a: &[u64; N], offset: usize) -> [u128; 7] {
        let mut product = [0u128; 7];
        let mut i = 0;
        while i < 4 {
            let limb = u128::from(a[offset + i]);
            product[2 * i] = product[2 * i].wrapping_add(limb.wrapping_mul(limb));
            // Each limb is below 2^53, so the doubled operand still fits in u64.
            let doubled = u128::from(a[offset + i] << 1);
            let mut j = i + 1;
            while j < 4 {
                let term = doubled.wrapping_mul(u128::from(a[offset + j]));
                product[i + j] = product[i + j].wrapping_add(term);
                j += 1;
            }
            i += 1;
        }
        product
    }

    // Input coefficients are below 3 * 2^109, so the wide pass carries out
    // less than 2^59 and the folded digits fit within the u64 reducer's bound.
    #[inline]
    fn carry_reduce(mut limbs: [u128; 8]) -> Self {
        let mut carry = 0;
        let mut i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & u128::from(MASK);
            carry = wide >> LIMB_BITS;
            i += 1;
        }
        let mut u64_limbs = [
            limbs[0] as u64,
            limbs[1] as u64,
            limbs[2] as u64,
            limbs[3] as u64,
            limbs[4] as u64,
            limbs[5] as u64,
            limbs[6] as u64,
            limbs[7] as u64,
        ];
        u64_limbs[0] = u64_limbs[0].wrapping_add(carry as u64);
        u64_limbs[4] = u64_limbs[4].wrapping_add(carry as u64);
        Self::carry_reduce_u64(u64_limbs)
    }

    // Inputs are below 2^60. Pre-folding the top digit leaves at most one
    // carry out of the first pass. If it is one, the remaining value is
    // small enough that the second pass cannot carry out.
    #[inline]
    fn carry_reduce_u64(mut limbs: [u64; 8]) -> Self {
        let c = limbs[7] >> LIMB_BITS;
        limbs[7] &= MASK;
        limbs[0] = limbs[0].wrapping_add(c);
        limbs[4] = limbs[4].wrapping_add(c);

        let mut carry = 0;
        let mut i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & MASK;
            carry = wide >> LIMB_BITS;
            i += 1;
        }
        limbs[0] = limbs[0].wrapping_add(carry);
        limbs[4] = limbs[4].wrapping_add(carry);

        carry = 0;
        i = 0;
        while i < 8 {
            let wide = limbs[i].wrapping_add(carry);
            limbs[i] = wide & MASK;
            carry = wide >> LIMB_BITS;
            i += 1;
        }
        Self(limbs)
    }

    /// Returns `self^2 mod p`.
    ///
    /// Each of the three half-squares uses ten limb multiplications.
    pub fn square(&self) -> Self {
        let a = &self.0;
        let a_sum = Self::sum_halves(a);
        let low = Self::square_four(a, 0);
        let high = Self::square_four(a, 4);
        let sum = Self::square_four(&a_sum, 0);
        Self::karatsuba_reduce(&low, &high, &sum)
    }

    /// Returns `self * k mod p` for a 32-bit unsigned integer `k`.
    pub fn mul_small(&self, k: u32) -> Self {
        let mut product = [0; 8];
        let mut i = 0;
        while i < 8 {
            product[i] = u128::from(self.0[i]).wrapping_mul(u128::from(k));
            i += 1;
        }
        Self::carry_reduce(product)
    }

    /// Returns whether this field element equals zero modulo `p`.
    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Returns the least significant bit of the canonical representative.
    pub fn is_negative(&self) -> Choice {
        Choice::from((self.canonical().0[0] & 1) as u8)
    }

    /// Returns the unique non-negative representative in `{self, -self}`.
    pub fn ct_abs(&self) -> Self {
        Self::conditional_select(self, &self.neg(), self.is_negative())
    }

    fn square_n(&self, n: usize) -> Self {
        let mut result = *self;
        let mut i = 0;
        while i < n {
            result = result.square();
            i += 1;
        }
        result
    }

    /// Raises this element to `(p - 3) / 4 = 2^414 - 2^206 - 1`.
    pub fn pow_p_minus_3_div_4(&self) -> Self {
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

        // The exponent has 207 ones, one zero, and 206 ones in binary.
        // The chain uses 413 squarings and 12 multiplications.
        x207.square_n(207).mul(&x206)
    }
    #[cfg_attr(feature = "asm", rustfmt::skip)] /* Preserve Aeneas source spans. */
    /// Returns the multiplicative inverse, with zero mapped to zero.
    pub fn invert(&self) -> Self { #[cfg(feature = "asm")] if let Some(backend) = solidus416_asm::AsmBackend::detect() { return Self(backend.field_invert_limbs(&self.0)); }
        self.pow_p_minus_3_div_4().square_n(2).mul(self)
    }

    /// Replaces each element with its multiplicative inverse, preserving zeros.
    ///
    /// Uses one inversion per chunk of at most 64 elements and runs in constant
    /// time with respect to the elements. The slice length is public.
    pub fn batch_invert(mut inputs: &mut [Self]) {
        let mut prefixes = [Self::ONE; 64];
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
        prefixes.zeroize();
    }

    /// Returns the square flag and a nonnegative root.
    ///
    /// For nonzero inputs, the root is of `u/v` if the flag is set, and of
    /// `-u/v` otherwise. A zero denominator returns `(0, 0)`. A zero numerator
    /// with a nonzero denominator returns `(1, 0)`.
    pub fn sqrt_ratio_m1(u: &Self, v: &Self) -> (Choice, Self) {
        let r = u.mul(&u.mul(v).pow_p_minus_3_div_4());
        let check = v.mul(&r.square());
        (check.ct_eq(u) & !v.is_zero(), r.ct_abs())
    }
}

impl fmt::Debug for FieldElement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Keep formatting independent of the field element's value.
        f.write_str("FieldElement(..)")
    }
}

impl ConstantTimeEq for FieldElement {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.canonical().0.ct_eq(&other.canonical().0)
    }
}

impl ConditionallySelectable for FieldElement {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut limbs = [0; 8];
        let mut i = 0;
        while i < 8 {
            limbs[i] = u64::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(limbs)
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

#[cfg(test)]
mod tests {
    use super::FieldElement;

    const BYTE_LEN: usize = 52;
    type Bytes = [u8; BYTE_LEN];

    fn python_integer(encoded: &str) -> Bytes {
        assert_eq!(encoded.len(), 2 * BYTE_LEN);
        core::array::from_fn(|i| {
            let end = encoded.len() - 2 * i;
            u8::from_str_radix(&encoded[end - 2..end], 16).unwrap()
        })
    }

    fn inputs() -> (FieldElement, FieldElement) {
        let a = core::array::from_fn(|i| (43 * i + 185) as u8);
        let b = core::array::from_fn(|i| (197 * i + 92) as u8);
        (
            FieldElement::from_bytes_canonical(&a).unwrap(),
            FieldElement::from_bytes_canonical(&b).unwrap(),
        )
    }

    #[test]
    fn python_reference_arithmetic() {
        let (a, b) = inputs();
        // Expected integers computed by Python using exact integer arithmetic.
        for (actual, expected) in [
            (
                a + b,
                "e5f606162636455666768595a5b6c5d5e5f606162636465565768695a5b5c5d6e5f606162536465665758596a6b5c5d5e5f60615",
            ),
            (
                a - b,
                "ae49e37d16b04ae57f18b34ce6811bb54ee8821db750ea851eb852ed8720ba54ef8922bc56f18b24bf58f28d26c15af48e29c35c",
            ),
            (
                -a,
                "b5e00b36618cb7e20d38638eb9e40f3a6590bbe6113c6792bde7133e6994bfea15406b96c1ec17426d98c3ee19446f9ac5f01b46",
            ),
            (
                a * b,
                "d4f51da9b45849f3b23db1d90b047cdbe0a7e4515750588d51018bd904ec9e2696f311a0af439dc96d3050dce47226dea893a922",
            ),
            (
                a.square(),
                "f4c08666e07c45d9be155c1a5cc0cba1bda669a5df3c35509cb82242fcaa87d448b3e331db1eb56f180b84c3808cb34f9cdac224",
            ),
            (
                a.mul_small(u32::MAX),
                "545353545454545353545454545353545454545353549e74491c5354545454535354545454535354545454535354545410101010",
            ),
            (
                a.pow_p_minus_3_div_4(),
                "b83a57cd6bfc3e625e0886594f9cc1cead0f444cd27fd37f3c1b3b2e98941bf23f42df75f41e40421412216690b39fd106bace6f",
            ),
            (
                a.invert(),
                "65036445be59640814916c7688c48c11da4bf60b772c6b2a99e6f937880bf05ca3c10e5ef9b8d9740e8b6f70b335aecd0f605d6e",
            ),
        ] {
            assert_eq!(actual.to_bytes(), python_integer(expected));
        }
        assert_eq!(a.square(), a * a);
        assert_eq!(a.double(), a + a);
        assert_eq!(a * a.invert(), FieldElement::ONE);
        assert_eq!(FieldElement::ZERO.invert(), FieldElement::ZERO);
    }

    #[test]
    fn all_encoding_bits_and_modulus_boundaries() {
        for bit in 0..8 * BYTE_LEN {
            let mut bytes = [0; BYTE_LEN];
            bytes[bit / 8] = 1 << (bit % 8);
            let value = FieldElement::from_bytes_canonical(&bytes).unwrap();
            assert_eq!(value.to_bytes(), bytes);
            assert_eq!(bool::from(value.is_negative()), bit == 0);
        }

        let below = python_integer(
            "fffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffe",
        );
        let modulus = python_integer(
            "fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff",
        );
        let above = python_integer(
            "ffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000",
        );
        let max = [0xff; BYTE_LEN];
        assert_eq!(
            FieldElement::from_bytes_canonical(&below).unwrap(),
            FieldElement::MINUS_ONE
        );
        assert_eq!(FieldElement::MINUS_ONE, -FieldElement::ONE);
        assert_eq!(FieldElement::MINUS_ONE.to_bytes(), below);
        assert_eq!(FieldElement::ONE.ct_abs(), FieldElement::MINUS_ONE);
        assert!(!bool::from(FieldElement::MINUS_ONE.is_negative()));
        for bytes in [modulus, above, max] {
            assert!(bool::from(
                FieldElement::from_bytes_canonical(&bytes).is_none()
            ));
        }
        assert!(bool::from(
            FieldElement::from_bytes_mod_p(&modulus).is_zero()
        ));
        assert_eq!(FieldElement::from_bytes_mod_p(&above), FieldElement::ONE);

        let largest = FieldElement::from_bytes_mod_p(&max);
        assert_eq!(
            largest.to_bytes(),
            python_integer(
                "00000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000"
            )
        );
        assert_eq!(
            largest.square().to_bytes(),
            python_integer(
                "00000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001"
            )
        );
        assert_eq!(largest * largest, largest.square());
        let mut phi = [0; BYTE_LEN];
        phi[26] = 1;
        let phi = FieldElement::from_bytes_canonical(&phi).unwrap();
        assert_eq!(phi.square(), phi + FieldElement::ONE);
        assert_eq!(
            largest + FieldElement::MINUS_ONE,
            largest - FieldElement::ONE
        );
    }

    #[test]
    fn square_and_nonsquare_ratios() {
        let zero = FieldElement::ZERO;
        let one = FieldElement::ONE;
        let two = FieldElement::from_u64(2);
        let four = two.square();
        let (a, b) = inputs();
        let python_root = FieldElement::from_bytes_canonical(&python_integer("a4f7e791d8be254e5a2bb6bf25481d65df678d3dc11039dae533f0f8ff992ae405a13cabc37ad7b7c6270e81332425ee4ff82ae2")).unwrap();
        for (u, v, expected_flag, expected_root) in [
            (zero, zero, false, zero),
            (one, zero, false, zero),
            (zero, one, true, zero),
            (four, one, true, two),
            (-four, one, false, two),
            (a, b, false, python_root),
            (-a, b, true, python_root),
        ] {
            let (flag, root) = FieldElement::sqrt_ratio_m1(&u, &v);
            assert_eq!(bool::from(flag), expected_flag);
            assert_eq!(root, expected_root);
            assert!(!bool::from(root.is_negative()));
        }
    }

    #[test]
    fn batch_inverse_preserves_zeros_across_chunk_boundaries() {
        let zero = FieldElement::ZERO;
        let (a, b) = inputs();
        let noncanonical_zero = FieldElement::from_bytes_mod_p(&python_integer(
            "fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff",
        ));
        let a_inverse = FieldElement::from_bytes_canonical(&python_integer("65036445be59640814916c7688c48c11da4bf60b772c6b2a99e6f937880bf05ca3c10e5ef9b8d9740e8b6f70b335aecd0f605d6e")).unwrap();
        let b_inverse = FieldElement::from_bytes_canonical(&python_integer("f429534f3f3aa58866df28f16770344d38cc5ca314d62ceb24a9789cbab940877ad12d5a56b047029433792e858bfabd1cfb0bf2")).unwrap();
        let mut values = core::array::from_fn::<_, 193, _>(|i| match i % 5 {
            0 => noncanonical_zero,
            1 | 2 => a,
            3 => b,
            _ => zero,
        });
        FieldElement::batch_invert(&mut []);
        let mut zeros = [noncanonical_zero; 64];
        FieldElement::batch_invert(&mut zeros);
        assert_eq!(zeros, [zero; 64]);
        FieldElement::batch_invert(&mut values);
        for (i, actual) in values.into_iter().enumerate() {
            let expected = match i % 5 {
                1 | 2 => a_inverse,
                3 => b_inverse,
                _ => zero,
            };
            assert_eq!(actual, expected, "batch position {i}");
        }
    }
}
