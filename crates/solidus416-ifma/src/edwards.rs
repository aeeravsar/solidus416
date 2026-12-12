//! Complete extended Solidus416 arithmetic for single points and batches of eight.

use super::field::{
    Fe4, Fe8, Limbs, ONE, ZERO, add_limbs, decode_limbs, invert_limbs, mul_limbs, mul_small_limbs,
    to_bytes,
};
portable_only! { use super::field::{select_limbs, sub_limbs}; }
use super::simd::Vec8;
use crate::basepoint_table::{AffineNiels, BASEPOINT_COMB, BASEPOINT_ODD};
use subtle::{Choice, ConstantTimeEq};
use zeroize::Zeroizing;

const MINUS_D: u32 = 44875;
#[rustfmt::skip] portable_only! {
/// A point on `x² + y² = 1 - 44875 x² y²` with affine coordinates `(X/Z, Y/Z)`.
///
/// The extended coordinate `T` satisfies `X * Y = Z * T`.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct EdwardsPoint {
    pub(crate) x: Limbs,
    pub(crate) y: Limbs,
    pub(crate) z: Limbs,
    pub(crate) t: Limbs,
}
}
impl EdwardsPoint {
    portable_only! { /// The Solidus416 identity `(0, 1)`.
    pub const IDENTITY: Self = Self {
        x: ZERO,
        y: ONE,
        z: ONE,
        t: ZERO,
    };
    }
    portable_only! {
        pub(crate) fn from_affine_bytes(x: &[u8; 52], y: &[u8; 52]) -> (Self, Choice) {
            let (point, valid) = Self::decode_affine(x, y);
            (Self::select(&Self::IDENTITY, &point, valid), valid)
        }
    }

    portable_only! {
        fn decode_affine(x: &[u8; 52], y: &[u8; 52]) -> (Self, Choice) {
            let x = decode_limbs(x);
            let y = decode_limbs(y);
            let [xx, yy, t, _] = Fe4::pack_limbs(&[x, y, x, ZERO])
                .mul(&Fe4::pack_limbs(&[x, y, y, ZERO]))
                .unpack();
            let tt = mul_limbs(&t, &t);
            let lhs = add_limbs(&add_limbs(&xx, &yy), &mul_small_limbs(&tt, MINUS_D));
            (Self { x, y, z: ONE, t }, to_bytes(&lhs).ct_eq(&to_bytes(&ONE)))
        }
    }

    portable_only! {
        pub(crate) fn to_affine_bytes(&self) -> ([u8; 52], [u8; 52]) {
            let inv_z = invert_limbs(&self.z);
            let [x, y, _, _] = Fe4::pack_limbs(&[self.x, self.y, ZERO, ZERO])
                .mul(&Fe4::pack_limbs(&[inv_z, inv_z, ZERO, ZERO]))
                .to_bytes();
            (x, y)
        }
    }

    // The 4-isogeny has u = (Y/X)^2. Inversion maps zero to zero.
    portable_only! {
        #[allow(clippy::wrong_self_convention)]
        pub(crate) fn to_montgomery_u_bytes(&self) -> [u8; 52] {
            let ratio = mul_limbs(&self.y, &invert_limbs(&self.x));
            to_bytes(&mul_limbs(&ratio, &ratio))
        }
    }

    portable_only! {
        /// Doubles a point using the complete untwisted Edwards formulas.
        pub fn double(&self) -> Self {
            let xy = add_limbs(&self.x, &self.y);
            let [x2, y2, z2, xy2] = Fe4::pack_limbs(&[self.x, self.y, self.z, xy])
                .square()
                .unpack();
            let g = add_limbs(&x2, &y2);
            let e = sub_limbs(&xy2, &g);
            let f = sub_limbs(&g, &add_limbs(&z2, &z2));
            let h = sub_limbs(&x2, &y2);
            let [x, y, z, t] = Fe4::pack_limbs(&[e, g, f, e])
                .mul(&Fe4::pack_limbs(&[f, h, g, h]))
                .unpack();
            Self { x, y, z, t }
        }
    }

    portable_only! {
        /// Adds two points using the complete untwisted Edwards formulas.
        pub fn add(&self, rhs: &Self) -> Self {
            let left_xy = add_limbs(&self.x, &self.y);
            let right_xy = add_limbs(&rhs.x, &rhs.y);
            let [a, b, xy, tt] = Fe4::pack_limbs(&[self.x, self.y, left_xy, self.t])
                .mul(&Fe4::pack_limbs(&[rhs.x, rhs.y, right_xy, rhs.t]))
                .unpack();
            let c = mul_small_limbs(&tt, MINUS_D);
            let [d, _, _, _] = Fe4::pack_limbs(&[self.z, ZERO, ZERO, ZERO])
                .mul(&Fe4::pack_limbs(&[rhs.z, ZERO, ZERO, ZERO]))
                .unpack();
            Self::finish_add(a, b, c, d, xy)
        }
    }

    portable_only! {
        pub(crate) fn add_affine_bytes(&self, x: &[u8; 52], y: &[u8; 52]) -> (Self, Choice) {
            let (point, valid) = Self::decode_affine(x, y);
            let affine = AffineNiels {
                x: point.x,
                y: point.y,
                k_xy: mul_small_limbs(&point.t, MINUS_D),
            };
            let rhs = AffineNiels::conditional_select(&AffineNiels::IDENTITY, &affine, valid);
            (self.add_niels(&rhs), valid)
        }
    }

    portable_only! {
        #[inline(never)]
        fn add_niels(&self, rhs: &AffineNiels) -> Self {
            let left_xy = add_limbs(&self.x, &self.y);
            let right_xy = add_limbs(&rhs.x, &rhs.y);
            let [a, b, xy, c] = Fe4::pack_limbs(&[self.x, self.y, left_xy, self.t])
                .mul(&Fe4::pack_limbs(&[rhs.x, rhs.y, right_xy, rhs.k_xy]))
                .unpack();
            Self::finish_add(a, b, c, self.z, xy)
        }
    }

    portable_only! {
        #[inline(always)]
        fn finish_add(a: Limbs, b: Limbs, c: Limbs, d: Limbs, xy: Limbs) -> Self {
            let e = sub_limbs(&sub_limbs(&xy, &a), &b);
            let f = sub_limbs(&d, &c);
            let g = add_limbs(&d, &c);
            let h = sub_limbs(&b, &a);
            let [x, y, z, t] = Fe4::pack_limbs(&[e, f, f, e])
                .mul(&Fe4::pack_limbs(&[g, h, g, h]))
                .unpack();
            Self { x, y, z, t }
        }
    }

    portable_only! {
        /// Multiplies this point by the canonical scalar in constant time.
        pub fn mul_scalar_bytes(&self, bytes: &[u8; 52]) -> Self {
            let odd = self.odd_multiples::<16>();
            let mut result = Self::IDENTITY;
            let mut next_low = Zeroizing::new(1);
            let mut window = 83;
            while window != 0 {
                window -= 1;
                if window != 82 {
                    let mut i = 0;
                    while i < 5 {
                        result = result.double();
                        i += 1;
                    }
                }
                let (index, sign) = signed_digit::<5>(five_bit_window(bytes, window), &mut next_low);
                let mut multiple = Self::IDENTITY;
                let mut i = 0;
                while i < 16 {
                    multiple = Self::select(&multiple, &odd[i], index.ct_eq(&(i as u8)));
                    i += 1;
                }
                multiple = Self::select(&multiple, &multiple.neg(), Choice::from(sign));
                result = result.add(&multiple);
            }
            // Recoding adds one to an even scalar.
            result.add(&Self::select(
                &Self::IDENTITY,
                &self.neg(),
                Choice::from(*next_low ^ 1),
            ))
        }
    }

    with_features! {
        fn odd_multiples<const N: usize>(&self) -> [Self; N] {
            let step = self.double();
            let mut odd = [*self; N];
            let mut i = 1;
            while i < N {
                odd[i] = odd[i - 1].add(&step);
                i += 1;
            }
            odd
        }
    }

    portable_only! {
        /// Multiplies the generator by the canonical scalar using the Solidus416 comb table.
        pub fn mul_base_bytes(bytes: &[u8; 52]) -> Self {
            let mut result = Self::IDENTITY;
            let mut row = 14;
            while row != 0 {
                row -= 1;
                if row != 13 {
                    result = result.double();
                }
                let mut comb = 0;
                while comb < 5 {
                    let (digit, sign) = comb_digit(bytes, row, comb);
                    let niels = AffineNiels::select(&BASEPOINT_COMB[comb], digit);
                    let niels =
                        AffineNiels::conditional_select(&niels, &niels.neg(), Choice::from(sign));
                    result = result.add_niels(&niels);
                    comb += 1;
                }
            }
            let correction = AffineNiels::conditional_select(
                &AffineNiels::IDENTITY,
                &AffineNiels::GENERATOR.neg(),
                Choice::from((bytes[0] & 1) ^ 1),
            );
            result.add_niels(&correction)
        }
    }

    with_features! {
        /// Computes `[a]a_point + [b]GENERATOR` using public canonical scalars.
        pub fn vartime_double_scalar_mul_basepoint_bytes(
            a: &[u8; 52],
            a_point: &Self,
            b: &[u8; 52],
        ) -> Self {
            let (a_digits, a_len) = wnaf(a, 5);
            let (b_digits, b_len) = wnaf(b, 8);
            let len = a_len.max(b_len);
            if len == 0 {
                return Self::IDENTITY;
            }

            let a_odd = a_point.odd_multiples::<8>();
            let mut acc = Self::IDENTITY;
            let mut bit = len;
            while bit != 0 {
                if bit != len {
                    acc = acc.double();
                }
                bit -= 1;
                let a_digit = a_digits[bit];
                let b_digit = b_digits[bit];
                if a_digit != 0 {
                    acc = acc.add_signed(&a_odd, a_digit);
                }
                if b_digit != 0 {
                    acc = acc.add_niels(&signed_basepoint_multiple(b_digit));
                }
            }
            acc
        }
    }

    with_features! {
        /// Computes a multiscalar multiplication using public canonical scalars.
        pub fn vartime_multiscalar_mul_bytes(
            scalars: &[[u8; 52]],
            points: &[impl EdwardsRepresentative],
        ) -> Option<Self> {
            if scalars.len() != points.len() {
                return None;
            }
            Some(match scalars.len() {
                0 => Self::IDENTITY,
                1..=16 => straus(scalars, points),
                17..=48 => pippenger_signed::<8, 4>(scalars, points),
                49..=128 => pippenger_signed::<16, 5>(scalars, points),
                _ => pippenger_signed::<32, 6>(scalars, points),
            })
        }
    }

    with_features! {
        fn add_signed<const N: usize>(&self, odd: &[Self; N], digit: i8) -> Self {
            let multiple = odd[odd_index(digit)];
            if digit < 0 {
                self.add(&multiple.neg())
            } else {
                self.add(&multiple)
            }
        }
    }

    portable_only! {
        fn neg(&self) -> Self {
            Self {
                x: sub_limbs(&ZERO, &self.x),
                y: self.y,
                z: self.z,
                t: sub_limbs(&ZERO, &self.t),
            }
        }
    }

    portable_only! {
        fn select(a: &Self, b: &Self, choice: Choice) -> Self {
            Self {
                x: select_limbs(&a.x, &b.x, choice),
                y: select_limbs(&a.y, &b.y, choice),
                z: select_limbs(&a.z, &b.z, choice),
                t: select_limbs(&a.t, &b.t, choice),
            }
        }
    }
}

// Let the dispatch layer borrow a point in either backend without copying the slice.
pub(crate) trait EdwardsRepresentative {
    fn as_edwards(&self) -> &EdwardsPoint;
}

impl EdwardsRepresentative for EdwardsPoint {
    fn as_edwards(&self) -> &EdwardsPoint {
        self
    }
}

const SCALAR_BITS: usize = 414;
const WNAF_BITS: usize = SCALAR_BITS + 1;

with_features! {
    // Extract a public scalar's unsigned window, zero-extending its upper bits.
    fn unsigned_window(bytes: &[u8; 52], bit: usize, width: usize) -> u8 {
        let byte = (bit >> 3).min(50);
        let word = u16::from(bytes[byte]) | (u16::from(bytes[byte + 1]) << 8);
        ((word >> (bit - 8 * byte)) & ((1 << width) - 1)) as u8
    }
}

with_features! {
    // Recode the canonical integer without reducing signed digits modulo n.
    // A carry can set bit 414. Bits above it are always zero.
    fn wnaf(bytes: &[u8; 52], width: usize) -> ([i8; WNAF_BITS], usize) {
        let mut digits = [0; WNAF_BITS];
        let mut len = 0;
        let mut carry = 0u16;
        let mut bit = 0;
        while bit < WNAF_BITS {
            let window = u16::from(unsigned_window(bytes, bit, width)) + carry;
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
}

with_features! {
    fn odd_index(digit: i8) -> usize {
        let abs = if digit < 0 { -digit } else { digit };
        usize::from((abs as u8) >> 1)
    }
}

portable_only! {
    fn signed_basepoint_multiple(digit: i8) -> AffineNiels {
        let multiple = BASEPOINT_ODD[odd_index(digit)];
        if digit < 0 { multiple.neg() } else { multiple }
    }
}

// Keep the MSM workspaces out of the dispatcher's stack frame.
with_features! {
    #[inline(never)]
    fn straus(scalars: &[[u8; 52]], points: &[impl EdwardsRepresentative]) -> EdwardsPoint {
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
}

with_features! {
    #[inline(never)]
    fn pippenger_signed<const BUCKETS: usize, const WIDTH: usize>(
        scalars: &[[u8; 52]],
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

    with_features! {
        pub(crate) fn add_chunk_bytes(
            &mut self,
            scalars: &[[u8; 52]],
            points: &[impl EdwardsRepresentative],
        ) {
            debug_assert_eq!(scalars.len(), points.len());
            let mut window = 0usize;
            while window < BATCH_WINDOWS {
                let sum = pippenger_window::<8, 4>(scalars, points, window * 4);
                self.sums[window] = self.sums[window].add(&sum);
                window += 1;
            }
        }
    }

    with_features! {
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
}

with_features! {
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
}

with_features! {
    fn pippenger_window<const BUCKETS: usize, const WIDTH: usize>(
        scalars: &[[u8; 52]],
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
                    bucket.add(&point.neg())
                } else {
                    bucket.add(point)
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
            running = running.add(&buckets[j]);
            sum = sum.add(&running);
        }
        sum
    }
}

/// Eight independent Solidus416 points in packed extended coordinates.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct EdwardsPoint8 {
    x: Fe8,
    y: Fe8,
    z: Fe8,
    t: Fe8,
}

impl EdwardsPoint8 {
    /// Eight copies of the Solidus416 identity.
    pub const IDENTITY: Self = Self {
        x: Fe8::ZERO,
        y: Fe8::ONE,
        z: Fe8::ONE,
        t: Fe8::ZERO,
    };

    portable_only! {
        /// Packs eight points in lane order.
        pub fn pack(points: &[EdwardsPoint; 8]) -> Self {
            let mut x = [ZERO; 8];
            let mut y = [ZERO; 8];
            let mut z = [ZERO; 8];
            let mut t = [ZERO; 8];
            let mut lane = 0;
            while lane < 8 {
                x[lane] = points[lane].x;
                y[lane] = points[lane].y;
                z[lane] = points[lane].z;
                t[lane] = points[lane].t;
                lane += 1;
            }
            Self {
                x: Fe8::pack_limbs(&x),
                y: Fe8::pack_limbs(&y),
                z: Fe8::pack_limbs(&z),
                t: Fe8::pack_limbs(&t),
            }
        }
    }

    portable_only! {
        /// Unpacks the eight points in lane order.
        pub fn unpack(&self) -> [EdwardsPoint; 8] {
            let x = self.x.unpack();
            let y = self.y.unpack();
            let z = self.z.unpack();
            let t = self.t.unpack();
            let mut points = [EdwardsPoint::IDENTITY; 8];
            let mut lane = 0;
            while lane < 8 {
                points[lane] = EdwardsPoint {
                    x: x[lane],
                    y: y[lane],
                    z: z[lane],
                    t: t[lane],
                };
                lane += 1;
            }
            points
        }
    }

    portable_only! {
        /// Doubles each point independently.
        pub fn double(&self) -> Self {
            let x2 = self.x.square();
            let y2 = self.y.square();
            let z2 = self.z.square();
            let xy2 = self.x.add(&self.y).square();
            let g = x2.add(&y2);
            let e = xy2.sub(&g);
            let f = g.sub(&z2.double());
            let h = x2.sub(&y2);
            Self {
                x: e.mul(&f),
                y: g.mul(&h),
                z: f.mul(&g),
                t: e.mul(&h),
            }
        }
    }

    with_features! {
        /// Adds the corresponding points in the two batches.
        pub fn add(&self, rhs: &Self) -> Self {
            let c = self.t.mul(&rhs.t).mul_small(MINUS_D);
            let d = self.z.mul(&rhs.z);
            self.finish_add(&rhs.x, &rhs.y, &c, &d)
        }
    }

    with_features! {
        #[inline(never)]
        fn add_niels(&self, rhs: &AffineNiels8) -> Self {
            let c = self.t.mul(&rhs.k_xy);
            self.finish_add(&rhs.x, &rhs.y, &c, &self.z)
        }
    }

    with_features! {
        #[inline(always)]
        fn finish_add(&self, rhs_x: &Fe8, rhs_y: &Fe8, c: &Fe8, d: &Fe8) -> Self {
            let a = self.x.mul(rhs_x);
            let b = self.y.mul(rhs_y);
            let e = self.x.add(&self.y).mul(&rhs_x.add(rhs_y)).sub(&a).sub(&b);
            let f = d.sub(c);
            let g = d.add(c);
            let h = b.sub(&a);
            Self {
                x: e.mul(&g),
                y: f.mul(&h),
                z: f.mul(&g),
                t: e.mul(&h),
            }
        }
    }
    #[rustfmt::skip]
    with_features! {
        /// Multiplies each packed point by its corresponding scalar in constant time.
        pub fn mul_scalar_batch8_bytes(&self, bytes: &[[u8; 52]; 8]) -> Self {
            let step = self.double();
            let mut odd = [*self; 8];
            let mut i = 1;
            while i < 8 {
                odd[i] = odd[i - 1].add(&step);
                i += 1;
            }

            let mut next_low = Zeroizing::new([1; 8]);
            let mut indices = Zeroizing::new([0; 8]);
            let mut signs = Zeroizing::new([0; 8]);
            let mut result = Self::IDENTITY;
            let mut window = 104;
            while window != 0 {
                window -= 1; point8_doublings!(result, window,
                if window != 103 {
                    i = 0;
                    while i < 4 {
                        result = result.double();
                        i += 1;
                    }
                }
                );
                let mut lane = 0;
                while lane < 8 {
                    let (index, sign) =
                        signed_digit::<4>(nibble_at(&bytes[lane], window), &mut next_low[lane]);
                    indices[lane] = index;
                    signs[lane] = u64::from(sign);
                    lane += 1;
                }
                let mut multiple = Self::IDENTITY;
                i = 0;
                while i < 8 {
                    multiple = Self::select(&multiple, &odd[i], digit_mask(&indices, i as u8));
                    i += 1;
                }
                multiple = Self::select(
                    &multiple,
                    &multiple.neg(),
                    Vec8::mask_from_bit(Vec8::from_array(*signs)),
                );
                result = result.add(&multiple);
            }
            result.add(&Self::select(
                &Self::IDENTITY,
                &self.neg(),
                digit_mask(&next_low, 0),
            ))
        }
    }

    with_features! {
        /// Multiplies eight copies of the generator by the supplied scalars.
        pub fn mul_base_batch8_bytes(bytes: &[[u8; 52]; 8]) -> Self {
            let mut digits = Zeroizing::new([0; 8]);
            let mut signs = Zeroizing::new([0; 8]);
            let mut result = Self::IDENTITY;
            let mut row = 14;
            while row != 0 {
                row -= 1;
                if row != 13 {
                    result = result.double();
                }
                let mut comb = 0;
                while comb < 5 {
                    let mut lane = 0;
                    while lane < 8 {
                        let (digit, sign) = comb_digit(&bytes[lane], row, comb);
                        digits[lane] = digit;
                        signs[lane] = u64::from(sign);
                        lane += 1;
                    }
                    let mut niels = AffineNiels8::select(&BASEPOINT_COMB[comb], &digits);
                    niels.conditional_negate(Vec8::mask_from_bit(Vec8::from_array(*signs)));
                    result = result.add_niels(&niels);
                    comb += 1;
                }
            }
            let mut lane = 0;
            while lane < 8 {
                signs[lane] = u64::from((bytes[lane][0] & 1) ^ 1);
                lane += 1;
            }
            let mask = Vec8::mask_from_bit(Vec8::from_array(*signs));
            let negative_generator = AffineNiels8::splat(&AffineNiels::GENERATOR.neg());
            let correction =
                AffineNiels8::conditional_select(&AffineNiels8::IDENTITY, &negative_generator, mask);
            result.add_niels(&correction)
        }
    }

    with_features! {
        #[allow(clippy::wrong_self_convention)]
        pub(crate) fn to_montgomery_u_bytes(&self) -> [[u8; 52]; 8] {
            self.y.mul(&self.x.invert()).square().to_bytes()
        }
    }

    with_features! {
        fn neg(&self) -> Self {
            Self {
                x: self.x.neg(),
                y: self.y,
                z: self.z,
                t: self.t.neg(),
            }
        }
    }

    with_features! {
        fn select(a: &Self, b: &Self, mask: Vec8) -> Self {
            Self {
                x: Fe8::select(&a.x, &b.x, mask),
                y: Fe8::select(&a.y, &b.y, mask),
                z: Fe8::select(&a.z, &b.z, mask),
                t: Fe8::select(&a.t, &b.t, mask),
            }
        }
    }
}

with_features! {
    /// Multiplies eight separate points by their corresponding scalars in constant time.
    pub fn mul_scalar_batch8_bytes(points: &[EdwardsPoint; 8], bytes: &[[u8; 52]; 8]) -> [EdwardsPoint; 8] {
        EdwardsPoint8::pack(points)
            .mul_scalar_batch8_bytes(bytes)
            .unpack()
    }
}

with_features! {
    /// Multiplies eight copies of the generator by the supplied scalars.
    pub fn mul_base_batch8_bytes(bytes: &[[u8; 52]; 8]) -> [EdwardsPoint; 8] {
        EdwardsPoint8::mul_base_batch8_bytes(bytes).unpack()
    }
}

with_features! {
    fn nibble_at(bytes: &[u8; 52], window: usize) -> u8 {
        (bytes[window >> 1] >> ((window & 1) << 2)) & 0x0f
    }
}

with_features! {
    fn five_bit_window(bytes: &[u8; 52], window: usize) -> u8 {
        let bit = window * 5;
        // Use the last two bytes for the final window as well. Only the public
        // window number determines the byte indices and shift.
        let byte = (bit >> 3).min(50);
        let word = u16::from(bytes[byte]) | (u16::from(bytes[byte + 1]) << 8);
        ((word >> (bit - 8 * byte)) & 0x1f) as u8
    }
}

// Force each digit odd and subtract the radix when the next digit had its
// low bit clear. This cancels the extra one at the next position.
with_features! {
    fn signed_digit<const WIDTH: u32>(window: u8, next_low: &mut u8) -> (u8, u8) {
        let digit = (window | 1).wrapping_sub((*next_low ^ 1) << WIDTH);
        *next_low = window & 1;
        let sign = digit >> 7;
        let mask = 0u8.wrapping_sub(sign);
        let magnitude = (digit ^ mask).wrapping_add(sign);
        (magnitude >> 1, sign)
    }
}

with_features! {
    fn comb_digit(bytes: &[u8; 52], row: usize, comb: usize) -> (u8, u8) {
        // In the signed binary representation, bit i+1 gives the sign of
        // digit i. Bit 420 is the forced leading one, above the scalar bytes.
        let top = row + 84 * comb + 71;
        let top_bit = if top < 416 {
            (bytes[top >> 3] >> (top & 7)) & 1
        } else {
            (top == 420) as u8
        };
        let sign = top_bit ^ 1;
        let mut digit = 0;
        let mut tooth = 0;
        while tooth < 5 {
            let bit = row + 84 * comb + 14 * tooth + 1;
            digit |= (((bytes[bit >> 3] >> (bit & 7)) & 1) ^ sign) << tooth;
            tooth += 1;
        }
        (digit, sign)
    }
}

with_features! {
    fn digit_mask(digits: &[u8; 8], index: u8) -> Vec8 {
        // Both inputs are below 32. Subtracting one from the XOR sets the high
        // bit only when the XOR was zero.
        let mut bits = [0; 8];
        let mut lane = 0;
        while lane < 8 {
            bits[lane] = u64::from((digits[lane] ^ index).wrapping_sub(1) >> 7);
            lane += 1;
        }
        Vec8::mask_from_bit(Vec8::from_array(bits))
    }
}

struct AffineNiels8 {
    x: Fe8,
    y: Fe8,
    k_xy: Fe8,
}

impl AffineNiels8 {
    const IDENTITY: Self = Self {
        x: Fe8::ZERO,
        y: Fe8::ONE,
        k_xy: Fe8::ZERO,
    };

    with_features! {
        fn splat(point: &AffineNiels) -> Self {
            Self {
                x: Fe8::splat(&point.x),
                y: Fe8::splat(&point.y),
                k_xy: Fe8::splat(&point.k_xy),
            }
        }
    }

    with_features! {
        fn conditional_select(a: &Self, b: &Self, mask: Vec8) -> Self {
            Self {
                x: Fe8::select(&a.x, &b.x, mask),
                y: Fe8::select(&a.y, &b.y, mask),
                k_xy: Fe8::select(&a.k_xy, &b.k_xy, mask),
            }
        }
    }

    with_features! {
        fn conditional_negate(&mut self, mask: Vec8) {
            self.x = Fe8::select(&self.x, &self.x.neg(), mask);
            self.k_xy = Fe8::select(&self.k_xy, &self.k_xy.neg(), mask);
        }
    }

    with_features! {
        fn select(table: &[AffineNiels; 32], digits: &[u8; 8]) -> Self {
            let mut selected = Self::IDENTITY;
            let mut i = 0;
            while i < 32 {
                let mask = digit_mask(digits, i as u8);
                selected = Self::conditional_select(&selected, &Self::splat(&table[i]), mask);
                i += 1;
            }
            selected
        }
    }
}

avx512_only! { include!("avx512/points.rs"); }
