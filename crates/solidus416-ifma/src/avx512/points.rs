// Included by edwards.rs so the scalar recodings and public MSM are shared.

use super::simd::Vec4;
#[cfg(test)]
use crate::basepoint_table::{GENERATOR_T, GENERATOR_X, GENERATOR_Y};

/// Extended coordinates of a single point, transposed into SIMD lanes.
#[derive(Clone, Copy)]
pub struct EdwardsPoint(pub(crate) Fe4);

// Immediate lane selectors, applied independently to each group of four lanes.
const fn lanes(a: i32, b: i32, c: i32, d: i32) -> i32 {
    a | (b << 2) | (c << 4) | (d << 6)
}

const fn lane_mask(lane: usize, bits: u8) -> u64 {
    0u64.wrapping_sub(((bits >> (lane % 4)) & 1) as u64)
}

const fn mask4(bits: u8) -> Vec4 {
    Vec4::from_array([
        lane_mask(0, bits),
        lane_mask(1, bits),
        lane_mask(2, bits),
        lane_mask(3, bits),
    ])
}

const fn mask8(bits: u8) -> Vec8 {
    Vec8::from_array([
        lane_mask(0, bits),
        lane_mask(1, bits),
        lane_mask(2, bits),
        lane_mask(3, bits),
        lane_mask(4, bits),
        lane_mask(5, bits),
        lane_mask(6, bits),
        lane_mask(7, bits),
    ])
}

// The same complete formulas work with one point in Fe4 or two in Fe8.
macro_rules! coordinate_arithmetic {
    ($module:ident, $field:ident, $mask:ident) => {
        mod $module {
            use super::{lanes, $field, $mask};

            with_features! {
                #[inline]
                fn with_xy_sum<const MASK: u8>(point: &$field) -> $field {
                    let sum = point.add(&point.permute::<{ lanes(1, 0, 2, 3) }>());
                    $field::select(point, &sum.permute::<0>(), $mask(MASK))
                }

                #[inline]
                pub(super) fn double(point: &$field) -> $field {
                    // Square [X, Y, Z, X+Y], then compute [E,G,F,H] in parallel.
                    let squares = with_xy_sum::<0b1000>(point).square();
                    let g_and_2zz = squares.add(&squares.permute::<{ lanes(1, 0, 2, 3) }>());
                    let left = $field::select(
                        &squares.permute::<{ lanes(3, 0, 0, 0) }>(),
                        &g_and_2zz.permute::<0>(),
                        $mask(0b0110),
                    );
                    let right = $field::select(
                        &$field::select(&g_and_2zz, &$field::ZERO, $mask(0b0010)),
                        &squares.permute::<{ lanes(1, 1, 1, 1) }>(),
                        $mask(0b1000),
                    );
                    let egfh = left.sub(&right);
                    egfh.permute::<{ lanes(0, 1, 2, 0) }>()
                        .mul(&egfh.permute::<{ lanes(2, 3, 1, 3) }>())
                }

                #[inline]
                pub(super) fn add_inputs(point: &$field) -> $field {
                    // [X, Y, X+Y, T]
                    with_xy_sum::<0b0100>(point)
                }

                #[inline]
                pub(super) fn finish_add(products: &$field, zz: &$field) -> $field {
                    // Products contain [A,B,(X1+Y1)(X2+Y2),C]. Select
                    // [XY,B,D,D] and [A+B,A,C,C] to form [E,H,F,G].
                    let ab = products.add(&products.permute::<{ lanes(1, 0, 2, 3) }>());
                    let left = $field::select(
                        &products.permute::<{ lanes(2, 1, 0, 0) }>(),
                        zz,
                        $mask(0b1100),
                    );
                    let right = $field::select(
                        &ab,
                        &products.permute::<{ lanes(0, 0, 3, 3) }>(),
                        $mask(0b1110),
                    );
                    let ehfg = left.add_sub(&right, $mask(0b0111));
                    ehfg.permute::<{ lanes(0, 2, 2, 0) }>()
                        .mul(&ehfg.permute::<{ lanes(3, 1, 3, 1) }>())
                }

                #[inline]
                pub(super) fn neg(point: &$field) -> $field {
                    $field::select(point, &point.neg(), $mask(0b1001))
                }
            }
        }
    };
}

coordinate_arithmetic!(single, Fe4, mask4);

// Radix-2^64 limbs of the odd subgroup order n.
const ORDER: [u64; 7] = [
    0xb2a5_6446_a812_1c4d,
    0x3eb0_603a_9b67_215f,
    0x8073_4c25_116b_c64c,
    0xffff_ffff_ffff_8b74,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_3fff_ffff,
];

with_features! {
    #[inline]
    fn div4_mod_n(bytes: &[u8; 52]) -> [u8; 52] {
        // n = 1 mod 4. Add the unique multiple k*n for k in 0..=3 that
        // makes the integer divisible by four, then shift. The result is
        // below 2*n even if the input uses all 416 bits.
        let k = u128::from(bytes[0].wrapping_neg() & 3);
        let mut input = Zeroizing::new([0u8; 56]);
        input[..52].copy_from_slice(bytes);
        let mut limbs = Zeroizing::new([0u64; 7]);
        let mut carry = 0;
        for (i, chunk) in input.as_chunks::<8>().0.iter().enumerate() {
            let word = u64::from_le_bytes(*chunk);
            let sum = u128::from(word) + k * u128::from(ORDER[i]) + carry;
            limbs[i] = sum as u64;
            carry = sum >> 64;
        }
        for i in 0..6 {
            limbs[i] = (limbs[i] >> 2) | (limbs[i + 1] << 62);
        }
        limbs[6] >>= 2;

        let mut difference = Zeroizing::new([0u64; 7]);
        let mut borrow = false;
        for i in 0..7 {
            let (digit, first) = limbs[i].overflowing_sub(ORDER[i]);
            let (digit, second) = digit.overflowing_sub(u64::from(borrow));
            difference[i] = digit;
            borrow = first | second;
        }
        let mask = core::hint::black_box(u64::from(borrow).wrapping_neg());
        for i in 0..7 {
            let limb = (limbs[i] & mask) | (difference[i] & !mask);
            input[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        input[..52].try_into().unwrap()
    }
}

// Each four-lane group uses [X,Y,Z,T] or cached [Y-X,Y+X,2*(-d')*T,2Z].
macro_rules! twisted_arithmetic {
    ($module:ident, $field:ident, $vec:ident, $mask:ident, $width:literal, { $($extra:item)* }) => {
        mod $module {
            use super::{lanes, $field, $mask, $vec};

            with_features! {
                #[inline]
                fn doubling_terms<const TWISTED: bool>(point: &$field) -> $field {
                    let xy = point.add(&point.permute::<{ lanes(1, 0, 2, 3) }>());
                    let squares = $field::select(point, &xy.permute::<0>(), $mask(0b1000)).square();
                    let a_plus_b = squares.add(&squares.permute::<{ lanes(1, 0, 2, 3) }>());
                    let left = squares.permute::<{ lanes(1, 1, 3, 2) }>();
                    let right = $field::select(
                        &squares.permute::<{ lanes(0, 0, 0, 2) }>(),
                        &a_plus_b.permute::<0>(),
                        $mask(0b0100),
                    );
                    // [D1, K, E, C], where E = (X+Y)^2 - A - B = 2*T*Z.
                    left.add_sub(&right, $mask(if TWISTED { 0b0110 } else { 0b0101 }))
                }

                #[inline]
                pub(super) fn isogeny<const TWISTED: bool>(point: &$field) -> $field {
                    let terms = doubling_terms::<TWISTED>(point);
                    let d2 = terms.sub(&terms.permute::<{ lanes(1, 1, 1, 1) }>());
                    let terms = $field::select(&terms, &d2, $mask(0b1000));
                    // [E*D2, K*D1, D1*D2, E*K]
                    terms.permute::<{ lanes(2, 1, 0, 2) }>()
                        .mul(&terms.permute::<{ lanes(3, 0, 3, 1) }>())
                }

                #[inline]
                fn finish(factors: &$field) -> $field {
                    // [E,H,F,G] -> [E*F, H*G, F*G, E*H]
                    factors.permute::<{ lanes(0, 1, 2, 0) }>()
                        .mul(&factors.permute::<{ lanes(2, 3, 3, 1) }>())
                }

                #[inline]
                fn add_inputs(point: &$field) -> $field {
                    let left = point.permute::<{ lanes(1, 1, 3, 2) }>();
                    let xy = left.add_sub(&point.permute::<0>(), $mask(0b0001));
                    $field::select(&left, &xy, $mask(0b0011))
                }

                #[inline]
                pub(super) fn cached(point: &$field) -> $field {
                    const FACTORS: [u64; $width] = {
                        let mut factors = [1; $width];
                        let mut i = 0;
                        while i < $width {
                            factors[i + 2] = 2 * 44876;
                            factors[i + 3] = 2;
                            i += 4;
                        }
                        factors
                    };
                    add_inputs(point).mul_small_lanes($vec::from_array(FACTORS))
                }

                #[inline]
                pub(super) fn add(point: &$field, cached: &$field) -> $field {
                    let products = add_inputs(point).mul(cached);
                    // [A,B,C,D] -> [B-A,B+A,D+C,D-C].
                    let ehfg = products.permute::<{ lanes(1, 1, 3, 3) }>()
                        .add_sub(&products.permute::<{ lanes(0, 0, 2, 2) }>(), $mask(0b1001));
                    finish(&ehfg)
                }

                #[inline]
                pub(super) fn neg_cached(cached: &$field) -> $field {
                    $field::select(
                        &cached.permute::<{ lanes(1, 0, 2, 3) }>(),
                        &cached.neg(),
                        $mask(0b0100),
                    )
                }

                $($extra)*
            }
        }
    };
}

twisted_arithmetic!(twisted_single, Fe4, Vec4, mask4, 4, {
    #[inline]
    pub(super) fn double(point: &Fe4) -> Fe4 {
        // [B-A, B+A, E, C] -> [E, B+A, C-(B-A), B-A].
        let terms = doubling_terms::<false>(point);
        let f = terms
            .permute::<{ lanes(3, 3, 3, 3) }>()
            .sub(&terms.permute::<0>());
        finish(&Fe4::select(
            &terms.permute::<{ lanes(2, 1, 3, 0) }>(),
            &f,
            mask4(0b0100),
        ))
    }

    #[inline]
    pub(super) fn odd_multiples<const N: usize>(point: &Fe4) -> [Fe4; N] {
        let mut odd = [cached(point); N];
        let step = cached(&double(point));
        let mut multiple = *point;
        for entry in &mut odd[1..] {
            multiple = add(&multiple, &step);
            *entry = cached(&multiple);
        }
        odd
    }
});
twisted_arithmetic!(twisted_pair, Fe8, Vec8, mask8, 8, {});

mod twisted_basepoint_table {
    use super::{Fe4, Limbs, TWO};

    const fn cached(y_minus_x: Limbs, y_plus_x: Limbs, k2_t: Limbs) -> Fe4 {
        Fe4::from_lanes(&[y_minus_x, y_plus_x, k2_t, TWO])
    }

    include!("twisted_basepoint_table.rs");
}

use twisted_basepoint_table::{PACKED_COMB, PACKED_ODD};

const TWO: Limbs = [2, 0, 0, 0, 0, 0, 0, 0];
const TWISTED_IDENTITY_CACHED: Fe4 = Fe4::from_lanes(&[ONE, ONE, ZERO, TWO]);

impl EdwardsPoint {
    pub(crate) const IDENTITY: Self = Self::from_extended_limbs(ZERO, ONE, ONE, ZERO);
    #[cfg(test)]
    const GENERATOR: Self = Self::from_extended_limbs(GENERATOR_X, GENERATOR_Y, ONE, GENERATOR_T);

    pub(crate) const fn from_extended_limbs(x: Limbs, y: Limbs, z: Limbs, t: Limbs) -> Self {
        Self(Fe4::from_lanes(&[x, y, z, t]))
    }

    with_features! {
        pub(crate) fn to_extended_limbs(&self) -> (Limbs, Limbs, Limbs, Limbs) {
            let [x, y, z, t] = self.0.unpack();
            (x, y, z, t)
        }

        pub(crate) fn from_affine_bytes(x: &[u8; 52], y: &[u8; 52]) -> (Self, Choice) {
            let (point, valid) = Self::decode_affine(x, y);
            (Self::select(&Self::IDENTITY, &point, valid), valid)
        }

        fn decode_affine(x: &[u8; 52], y: &[u8; 52]) -> (Self, Choice) {
            let x = decode_limbs(x);
            let y = decode_limbs(y);
            let [xx, yy, t, _] = Fe4::from_lanes(&[x, y, x, ZERO])
                .mul(&Fe4::from_lanes(&[x, y, y, ZERO]))
                .unpack();
            let tt = mul_limbs(&t, &t);
            let lhs = add_limbs(&add_limbs(&xx, &yy), &mul_small_limbs(&tt, MINUS_D));
            (
                Self::from_extended_limbs(x, y, ONE, t),
                to_bytes(&lhs).ct_eq(&to_bytes(&ONE)),
            )
        }

        pub(crate) fn to_affine_bytes(&self) -> ([u8; 52], [u8; 52]) {
            let inv_z = Fe4::splat(&invert_limbs(&self.0.lane::<2>()));
            let [x, y, ..] = self.0.mul(&inv_z).to_bytes();
            (x, y)
        }

        pub(crate) fn to_montgomery_u_bytes(&self) -> [u8; 52] {
            let inv_x = Fe4::splat(&invert_limbs(&self.0.lane::<0>()));
            let y = self.0.permute::<{ lanes(1, 1, 1, 1) }>();
            to_bytes(&y.mul(&inv_x).square().lane::<0>())
        }

        #[inline]
        pub fn double(&self) -> Self {
            Self(single::double(&self.0))
        }

        /// Complete addition with five independent products in the first stage.
        #[inline]
        pub fn add(&self, rhs: &Self) -> Self {
            let left = single::add_inputs(&self.0).join(&self.0);
            let right = single::add_inputs(&rhs.0).join(&rhs.0);
            let products = left.mul(&right);
            let abxc = products.low().mul_small_lanes(Vec4::from_array([1, 1, 1, MINUS_D as u64]));
            let d = products.high().permute::<{ lanes(2, 2, 2, 2) }>();
            Self(single::finish_add(&abxc, &d))
        }

        #[inline]
        fn cached(&self) -> Self {
            Self(self.0.mul_small_lanes(Vec4::from_array([1, 1, 1, MINUS_D as u64])))
        }

        #[inline]
        fn add_cached(&self, rhs: &Self) -> Self {
            let left = single::add_inputs(&self.0).join(&self.0);
            let right = single::add_inputs(&rhs.0).join(&rhs.0);
            let products = left.mul(&right);
            let d = products.high().permute::<{ lanes(2, 2, 2, 2) }>();
            Self(single::finish_add(&products.low(), &d))
        }

        pub(crate) fn add_affine_bytes(&self, x: &[u8; 52], y: &[u8; 52]) -> (Self, Choice) {
            let (point, valid) = Self::decode_affine(x, y);
            let affine = point.0.mul_small_lanes(Vec4::from_array([1, 1, 1, MINUS_D as u64]));
            let rhs = Fe4::select(&Self::IDENTITY.0, &affine, choice_mask(valid));
            (self.add_niels(&rhs), valid)
        }

        #[inline]
        fn add_niels(&self, rhs: &Fe4) -> Self {
            let products = single::add_inputs(&self.0).mul(&single::add_inputs(rhs));
            let d = self.0.permute::<{ lanes(2, 2, 2, 2) }>();
            Self(single::finish_add(&products, &d))
        }

        #[inline]
        fn neg(&self) -> Self {
            Self(single::neg(&self.0))
        }

        #[inline]
        fn select(a: &Self, b: &Self, choice: Choice) -> Self {
            Self(Fe4::select(&a.0, &b.0, choice_mask(choice)))
        }

        /// Multiplies this point by the canonical scalar in constant time.
        pub fn mul_scalar_bytes(&self, bytes: &[u8; 52]) -> Self {
            let odd = self.odd_multiples::<16>().map(|point| point.cached());
            self.mul_with_odd(bytes, &odd)
        }

        #[inline]
        fn select_window(odd: &[Self; 16], chunk: u8, next_low: &mut u8) -> Self {
            let (index, sign) = signed_digit::<5>(chunk, next_low);
            let mut multiple = Self::IDENTITY;
            for (i, entry) in odd.iter().enumerate() {
                multiple = Self::select(&multiple, entry, index.ct_eq(&(i as u8)));
            }
            Self::select(&multiple, &multiple.neg(), Choice::from(sign))
        }

        fn mul_with_odd(&self, bytes: &[u8; 52], odd: &[Self; 16]) -> Self {
            let mut result = Self::IDENTITY;
            let mut next_low = Zeroizing::new(1);
            for window in (0..83).rev() {
                if window != 82 {
                    for _ in 0..5 {
                        result = result.double();
                    }
                }
                let multiple = Self::select_window(odd, five_bit_window(bytes, window), &mut next_low);
                result = result.add_cached(&multiple);
            }
            result.add_cached(&Self::select(
                &Self::IDENTITY,
                &self.neg().cached(),
                Choice::from(*next_low ^ 1),
            ))
        }

        /// Multiplies the generator using its pretransposed comb table.
        pub fn mul_base_bytes(bytes: &[u8; 52]) -> Self {
            let first = comb_multiple(bytes, 13, 0);
            let xy = first.permute::<{ lanes(1, 1, 3, 1) }>()
                .add_sub(&first.permute::<{ lanes(0, 0, 3, 0) }>(), mask4(0b0001));
            // The first affine cached multiple gives [2x, 2y, 4, 2y].
            // Initialize extended coordinates [4x, 4y, 4, 4xy].
            let lhs = Fe4::select_lanes(&xy, &Fe4::splat(&ONE), 0b0100);
            let rhs = Fe4::select_lanes(&Fe4::splat(&TWO), &xy.permute::<0>(), 0b1000);
            let mut result = lhs.mul(&Fe4::select_lanes(&rhs, &xy, 0b0100));
            for row in (0..14).rev() {
                let start = if row == 13 { 1 } else { 0 };
                for comb in start..PACKED_COMB.len() {
                    result = twisted_single::add(&result, &comb_multiple(bytes, row, comb));
                }
                if row != 0 {
                    result = twisted_single::double(&result);
                }
            }
            let correction = Fe4::select(
                &TWISTED_IDENTITY_CACHED,
                &twisted_single::neg_cached(&PACKED_ODD[0]),
                Vec4::broadcast_bit_mask((bytes[0] & 1) ^ 1),
            );
            Self(twisted_single::isogeny::<true>(&twisted_single::add(&result, &correction)))
        }

        pub(crate) fn solidus_vartime_double_scalar_mul_basepoint_bytes(
            a: &[u8; 52],
            a_point: &Self,
            b: &[u8; 52],
        ) -> Self {
            let (a_digits, a_len) = wnaf(&div4_mod_n(a), 5);
            let (b_digits, b_len) = wnaf(b, 8);
            let len = a_len.max(b_len);
            if len == 0 {
                return Self::IDENTITY;
            }
            let a_odd = if a_len == 0 {
                [TWISTED_IDENTITY_CACHED; 8]
            } else {
                // The return isogeny composed with the forward isogeny is [4].
                twisted_single::odd_multiples::<8>(&twisted_single::isogeny::<false>(&a_point.0))
            };
            let mut acc = Self::IDENTITY.0;
            for bit in (0..len).rev() {
                if bit + 1 != len {
                    acc = twisted_single::double(&acc);
                }
                if a_digits[bit] != 0 {
                    acc = twisted_single::add(&acc, &signed_twisted(&a_odd, a_digits[bit]));
                }
                if b_digits[bit] != 0 {
                    // PACKED_ODD stores odd multiples of the twisted point mapping to G.
                    acc = twisted_single::add(&acc, &signed_twisted(&PACKED_ODD, b_digits[bit]));
                }
            }
            Self(twisted_single::isogeny::<true>(&acc))
        }

        pub(crate) fn solidus_vartime_multiscalar_mul_bytes(
            scalars: &[[u8; 52]],
            points: &[Self],
        ) -> Option<Self> {
            if scalars.len() != points.len() {
                return None;
            }
            Some(match scalars.len() {
                0 => Self::IDENTITY,
                1..=16 => solidus_straus(scalars, points),
                _ => {
                    let mut acc = SolidusPippengerAccumulator::for_len(scalars.len());
                    acc.add_chunk_bytes(scalars, points);
                    acc.finish()
                }
            })
        }
    }
}

with_features! {
    #[inline]
    fn choice_mask(choice: Choice) -> Vec4 {
        Vec4::broadcast_bit_mask(choice.unwrap_u8())
    }

    #[inline]
    fn select_twisted<const N: usize>(table: &[Fe4; N], digit: u8, sign: u8) -> Fe4 {
        let mut selected = TWISTED_IDENTITY_CACHED;
        for (index, entry) in table.iter().enumerate() {
            let mask = choice_mask(digit.ct_eq(&(index as u8)));
            selected = Fe4::select(&selected, entry, mask);
        }
        Fe4::select(&selected, &twisted_single::neg_cached(&selected), Vec4::broadcast_bit_mask(sign))
    }

    #[inline]
    fn comb_multiple(bytes: &[u8; 52], row: usize, comb: usize) -> Fe4 {
        let (digit, sign) = comb_digit(bytes, row, comb);
        select_twisted(&PACKED_COMB[comb], digit, sign)
    }

    fn signed_twisted(table: &[Fe4], digit: i8) -> Fe4 {
        if digit == 0 {
            return TWISTED_IDENTITY_CACHED;
        }
        let point = table[odd_index(digit)];
        if digit < 0 { twisted_single::neg_cached(&point) } else { point }
    }

    #[inline(never)]
    fn solidus_straus(scalars: &[[u8; 52]], points: &[EdwardsPoint]) -> EdwardsPoint {
        let mut odd = [[TWISTED_IDENTITY_CACHED; 4]; 16];
        let mut digits = [[0; WNAF_BITS]; 16];
        let mut len = 0;
        for (i, (scalar, point)) in scalars.iter().zip(points).enumerate() {
            let (recoded, scalar_len) = wnaf(&div4_mod_n(scalar), 4);
            if scalar_len != 0 {
                let twisted = twisted_single::isogeny::<false>(&point.0);
                odd[i] = twisted_single::odd_multiples::<4>(&twisted);
                digits[i] = recoded;
                len = len.max(scalar_len);
            }
        }
        let mut acc = EdwardsPoint::IDENTITY.0;
        for bit in (0..len).rev() {
            if bit + 1 != len {
                acc = twisted_single::double(&acc);
            }
            for (digits, table) in digits[..points.len()].iter().zip(&odd) {
                let digit = digits[bit];
                if digit != 0 {
                    acc = twisted_single::add(&acc, &signed_twisted(table, digit));
                }
            }
        }
        EdwardsPoint(twisted_single::isogeny::<true>(&acc))
    }
}

const SOLIDUS_MSM_CHUNK_SIZE: usize = 64;
const SOLIDUS_WINDOW_PAIRS: usize = WNAF_BITS.div_ceil(8);

pub(crate) struct SolidusPippengerAccumulator {
    width: usize,
    // Bit i records whether sums[i] holds a pair of valid points.
    occupied: u64,
    sums: [Fe8; SOLIDUS_WINDOW_PAIRS],
}

impl SolidusPippengerAccumulator {
    pub(crate) const fn new() -> Self {
        Self {
            width: 4,
            occupied: 0,
            sums: [Fe8::ZERO; SOLIDUS_WINDOW_PAIRS],
        }
    }

    pub(crate) const fn for_len(len: usize) -> Self {
        let width = match len {
            0..=48 => 4,
            49..=128 => 5,
            _ => 6,
        };
        Self {
            width,
            ..Self::new()
        }
    }

    with_features! {
        pub(crate) fn add_chunk_bytes(&mut self, scalars: &[[u8; 52]], points: &[EdwardsPoint]) {
            debug_assert_eq!(scalars.len(), points.len());
            let mut prepared = [SolidusPippengerPoint::IDENTITY; SOLIDUS_MSM_CHUNK_SIZE];
            let mut scaled = [[0; 52]; SOLIDUS_MSM_CHUNK_SIZE];
            let pairs = WNAF_BITS.div_ceil(2 * self.width);
            for (scalars, points) in scalars.chunks(SOLIDUS_MSM_CHUNK_SIZE)
                .zip(points.chunks(SOLIDUS_MSM_CHUNK_SIZE))
            {
                let prepared = &mut prepared[..points.len()];
                let scaled = &mut scaled[..scalars.len()];
                for (out, scalar) in scaled.iter_mut().zip(scalars) {
                    *out = div4_mod_n(scalar);
                }
                // The isogeny clears torsion and composing with the return map gives [4].
                // Dividing each scalar by 4 modulo n therefore preserves its quotient action.
                for (out, points) in prepared.chunks_mut(2).zip(points.chunks(2)) {
                    let left = &points[0].0;
                    let right = &points.get(1).unwrap_or(&EdwardsPoint::IDENTITY).0;
                    let point = twisted_pair::isogeny::<false>(&left.join(right));
                    let cached = twisted_pair::cached(&point);
                    let neg_cached = twisted_pair::neg_cached(&cached);
                    out[0] = SolidusPippengerPoint::new(point.low(), cached.low(), neg_cached.low());
                    if let Some(out) = out.get_mut(1) {
                        *out = SolidusPippengerPoint::new(point.high(), cached.high(), neg_cached.high());
                    }
                }

                for (pair, sum) in self.sums[..pairs].iter_mut().enumerate() {
                    if let Some(chunk_sum) = solidus_pippenger_windows(
                        scaled, prepared, 2 * pair * self.width, self.width,
                    ) {
                        let bit = 1 << pair;
                        *sum = if self.occupied & bit == 0 {
                            chunk_sum
                        } else {
                            twisted_pair::add(sum, &twisted_pair::cached(&chunk_sum))
                        };
                        self.occupied |= bit;
                    }
                }
            }
        }

        pub(crate) fn finish(self) -> EdwardsPoint {
            let Some(top) = self.occupied.checked_ilog2() else {
                return EdwardsPoint::IDENTITY;
            };
            let top = top as usize;
            let leading = self.sums[top];
            let mut acc = leading.high();
            for _ in 0..self.width {
                acc = twisted_single::double(&acc);
            }
            acc = twisted_single::add(&acc, &twisted_single::cached(&leading.low()));
            for (index, pair) in self.sums[..top].iter().enumerate().rev() {
                let has_pair = self.occupied & (1 << index) != 0;
                for _ in 0..self.width {
                    acc = twisted_single::double(&acc);
                }
                if has_pair {
                    acc = twisted_single::add(&acc, &twisted_single::cached(&pair.high()));
                }
                for _ in 0..self.width {
                    acc = twisted_single::double(&acc);
                }
                if has_pair {
                    acc = twisted_single::add(&acc, &twisted_single::cached(&pair.low()));
                }
            }
            EdwardsPoint(twisted_single::isogeny::<true>(&acc))
        }
    }
}

#[derive(Clone, Copy)]
struct SolidusPippengerPoint {
    points: [Fe4; 2],
    cached: [Fe4; 2],
}

impl SolidusPippengerPoint {
    const IDENTITY: Self = Self {
        points: [EdwardsPoint::IDENTITY.0; 2],
        cached: [TWISTED_IDENTITY_CACHED; 2],
    };

    with_features! {
        #[inline]
        fn new(point: Fe4, cached: Fe4, neg_cached: Fe4) -> Self {
            Self { points: [point, single::neg(&point)], cached: [cached, neg_cached] }
        }

        #[inline]
        fn occupied_bucket<'a>(
            &self,
            buckets: &'a mut [Option<Fe4>],
            digit: i8,
        ) -> Option<&'a mut Fe4> {
            if digit == 0 {
                return None;
            }
            let bucket = &mut buckets[usize::from(digit.unsigned_abs()) - 1];
            if bucket.is_none() {
                *bucket = Some(self.points[usize::from(digit < 0)]);
                return None;
            }
            bucket.as_mut()
        }
    }
}

with_features! {
    #[inline(never)]
    fn solidus_pippenger_windows(
        scalars: &[[u8; 52]],
        points: &[SolidusPippengerPoint],
        bit: usize,
        width: usize,
    ) -> Option<Fe8> {
        let mut low = [None; 32];
        let mut high = [None; 32];
        let buckets = 1 << (width - 1);
        let low = &mut low[..buckets];
        let high = &mut high[..buckets];
        let previous = usize::from(bit != 0);
        let first = bit - previous;
        let byte = (first / 8).min(48);
        let shift = first - 8 * byte;
        let mask = (1 << width) - 1;
        // Each Fe8 addition advances two independent windows. The first point in each
        // bucket can be copied directly, and an unpaired collision uses a Fe4 addition.
        for (scalar, point) in scalars.iter().zip(points) {
            // One word covers both adjacent windows and the incoming carry bit.
            // The low window's top bit is the carry into the high window.
            let word = u32::from_le_bytes(scalar[byte..byte + 4].try_into().unwrap()) >> shift;
            let carry = word as i8 & previous as i8;
            let windows = word >> previous;
            let l = (windows & mask) as i8;
            let h = ((windows >> width) & mask) as i8;
            let l_sign = l >> (width - 1);
            let h_sign = h >> (width - 1);
            let l = l + carry - (l_sign << width);
            let h = h + l_sign - (h_sign << width);
            let l_bucket = point.occupied_bucket(low, l);
            let h_bucket = point.occupied_bucket(high, h);
            match (l_bucket, h_bucket) {
                (Some(left), Some(right)) => {
                    let cached = point.cached[usize::from(l < 0)].join(&point.cached[usize::from(h < 0)]);
                    let pair = twisted_pair::add(&left.join(right), &cached);
                    *left = pair.low();
                    *right = pair.high();
                }
                (Some(left), None) => {
                    *left = twisted_single::add(left, &point.cached[usize::from(l < 0)]);
                }
                (None, Some(right)) => {
                    *right = twisted_single::add(right, &point.cached[usize::from(h < 0)]);
                }
                (None, None) => {}
            }
        }

        let top = low.iter().zip(high.iter()).rposition(|(a, b)| a.is_some() || b.is_some())?;
        let identity = EdwardsPoint::IDENTITY.0;
        let mut sum = low[top].as_ref().unwrap_or(&identity).join(high[top].as_ref().unwrap_or(&identity));
        let mut running = twisted_pair::cached(&sum);
        for (left, right) in low[..top].iter().zip(&high[..top]).rev() {
            if left.is_some() || right.is_some() {
                let point = left.as_ref().unwrap_or(&identity).join(right.as_ref().unwrap_or(&identity));
                running = twisted_pair::cached(&twisted_pair::add(&point, &running));
            }
            sum = twisted_pair::add(&sum, &running);
        }
        Some(sum)
    }
}

const fn pack_niels(point: &AffineNiels) -> Fe4 {
    Fe4::from_lanes(&[point.x, point.y, ONE, point.k_xy])
}

static UNTWISTED_ODD: [Fe4; BASEPOINT_ODD.len()] = {
    let mut table = [Fe4::ZERO; BASEPOINT_ODD.len()];
    let mut digit = 0;
    while digit < table.len() {
        table[digit] = pack_niels(&BASEPOINT_ODD[digit]);
        digit += 1;
    }
    table
};

with_features! {
    fn signed_basepoint_multiple(digit: i8) -> Fe4 {
        let point = UNTWISTED_ODD[odd_index(digit)];
        if digit < 0 { single::neg(&point) } else { point }
    }
}

#[cfg(test)]
mod torsion_tests {
    use super::*;
    use crate::portable::edwards::EdwardsPoint as PortablePoint;

    #[target_feature(enable = "avx512ifma,avx512vl")]
    fn check_isogenies_and_torsion() {
        let g = EdwardsPoint::GENERATOR;
        let torsion = EdwardsPoint::from_extended_limbs(ONE, ZERO, ONE, ZERO);
        let mut three = [0; 52];
        let mut five = [0; 52];
        three[0] = 3;
        five[0] = 5;
        for torsion in [
            EdwardsPoint::IDENTITY,
            torsion,
            torsion.double(),
            torsion.neg(),
        ] {
            let point = g.add(&torsion);
            let (x, y, z, t) = torsion.to_extended_limbs();
            let portable_torsion = PortablePoint { x, y, z, t };
            let (x, y, z, t) = g.to_extended_limbs();
            let portable = PortablePoint { x, y, z, t }.add(&portable_torsion);
            assert_eq!(point.to_affine_bytes(), portable.to_affine_bytes());
            assert_eq!(
                point.mul_scalar_bytes(&three).to_affine_bytes(),
                portable.mul_scalar_bytes(&three).to_affine_bytes()
            );
            assert_eq!(
                EdwardsPoint::vartime_double_scalar_mul_basepoint_bytes(&three, &point, &five)
                    .to_affine_bytes(),
                PortablePoint::vartime_double_scalar_mul_basepoint_bytes(&three, &portable, &five)
                    .to_affine_bytes(),
            );
            assert_eq!(
                EdwardsPoint::vartime_multiscalar_mul_bytes(&[three, five], &[point, torsion])
                    .unwrap()
                    .to_affine_bytes(),
                PortablePoint::vartime_multiscalar_mul_bytes(
                    &[three, five],
                    &[portable, portable_torsion]
                )
                .unwrap()
                .to_affine_bytes(),
            );

            let roundtrip =
                EdwardsPoint(twisted_single::isogeny::<true>(&twisted_single::isogeny::<
                    false,
                >(&point.0)));
            assert_eq!(
                roundtrip.to_affine_bytes(),
                point.double().double().to_affine_bytes()
            );
        }
    }

    #[test]
    fn twisted_isogenies_and_generic_torsion_agree_with_untwisted() {
        if !crate::require_test_ifma() {
            return;
        }
        // SAFETY: The test checks that all required target features are available.
        #[allow(unsafe_code)]
        unsafe {
            check_isogenies_and_torsion();
        }
    }
}

impl EdwardsPoint8 {
    with_features! {
        /// Packs eight points in lane order.
        pub fn pack(points: &[EdwardsPoint; 8]) -> Self {
            let mut coords = [[ZERO; 8]; 4];
            for (lane, point) in points.iter().enumerate() {
                let lanes = point.0.unpack();
                for (column, value) in coords.iter_mut().zip(lanes) {
                    column[lane] = value;
                }
            }
            Self {
                x: Fe8::pack_limbs(&coords[0]),
                y: Fe8::pack_limbs(&coords[1]),
                z: Fe8::pack_limbs(&coords[2]),
                t: Fe8::pack_limbs(&coords[3]),
            }
        }

        /// Unpacks the eight points in lane order.
        pub fn unpack(&self) -> [EdwardsPoint; 8] {
            let x = self.x.unpack();
            let y = self.y.unpack();
            let z = self.z.unpack();
            let t = self.t.unpack();
            let mut points = [EdwardsPoint::IDENTITY; 8];
            for (i, point) in points.iter_mut().enumerate() {
                *point = EdwardsPoint::from_extended_limbs(x[i], y[i], z[i], t[i]);
            }
            points
        }

        pub fn double(&self) -> Self {
            ProjectivePoint8::from_extended(self).double_extended()
        }

        #[inline]
        fn double_window(&self) -> Self {
            ProjectivePoint8::from_extended(self)
                .double().double().double().double_extended()
        }
    }
}

struct ProjectivePoint8 {
    x: Fe8,
    y: Fe8,
    z: Fe8,
}

impl ProjectivePoint8 {
    fn from_extended(point: &EdwardsPoint8) -> Self {
        Self {
            x: point.x,
            y: point.y,
            z: point.z,
        }
    }

    with_features! {
        #[inline]
        fn double_factors(&self) -> (Fe8, Fe8, Fe8, Fe8) {
            let x2 = self.x.square();
            let y2 = self.y.square();
            let z2 = self.z.square();
            let xy2 = self.x.add(&self.y).square();
            let g = x2.add(&y2);
            let e = xy2.sub(&g);
            let f = g.sub(&z2.double());
            let h = x2.sub(&y2);
            (e, f, g, h)
        }

        #[inline]
        fn double(&self) -> Self {
            let (e, f, g, h) = self.double_factors();
            Self { x: e.mul(&f), y: g.mul(&h), z: f.mul(&g) }
        }

        #[inline]
        fn double_extended(&self) -> EdwardsPoint8 {
            let (e, f, g, h) = self.double_factors();
            EdwardsPoint8 { x: e.mul(&f), y: g.mul(&h), z: f.mul(&g), t: e.mul(&h) }
        }
    }
}

#[cfg(test)]
mod resident_tests {
    use core::array::from_fn;

    use crate::portable::edwards::EdwardsPoint as PortablePoint;
    use crate::{edwards::EdwardsPoint as Point, require_test_ifma};

    #[test]
    fn resident_single_point_matches_portable() {
        if !require_test_ifma() {
            return;
        }
        let mut state = 0x9285_d541_ee16_f4a3u64;
        let mut random_scalar = || {
            let mut bytes = from_fn::<_, 52, _>(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            });
            bytes[51] &= 0x1f;
            bytes
        };
        let mut one = [0; 52];
        one[0] = 1;
        for left_scalar in [[0; 52], one, random_scalar(), random_scalar()] {
            let right_scalar = random_scalar();
            let left = Point::mul_base_bytes(&left_scalar);
            let right = Point::mul_base_bytes(&right_scalar);
            let reference_left = PortablePoint::mul_base_bytes(&left_scalar);
            let reference_right = PortablePoint::mul_base_bytes(&right_scalar);
            assert_eq!(left.to_affine_bytes(), reference_left.to_affine_bytes());
            assert_eq!(
                left.double().to_affine_bytes(),
                reference_left.double().to_affine_bytes()
            );
            assert_eq!(
                left.add(&right).to_affine_bytes(),
                reference_left.add(&reference_right).to_affine_bytes(),
            );
            assert_eq!(
                left.mul_scalar_bytes(&right_scalar).to_affine_bytes(),
                reference_left
                    .mul_scalar_bytes(&right_scalar)
                    .to_affine_bytes(),
            );
        }
    }
}
