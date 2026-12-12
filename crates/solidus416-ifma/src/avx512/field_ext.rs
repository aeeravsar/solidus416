// AVX-512 field operations, included in the packed field module.

macro_rules! packed_helpers {
    ($field:ident, $vec:ident, $width:literal) => {
        impl $field {
            #[inline(always)]
            pub(crate) const fn from_lanes(lanes: &[Limbs; $width]) -> Self {
                let mut limbs = [$vec::ZERO; 8];
                let mut digit = 0;
                while digit < 8 {
                    let mut column = [0; $width];
                    let mut lane = 0;
                    while lane < $width {
                        column[lane] = lanes[lane][digit];
                        lane += 1;
                    }
                    limbs[digit] = $vec::from_array(column);
                    digit += 1;
                }
                Self(limbs)
            }

            with_features! {
                #[inline]
                fn reduce_parallel(mut limbs: [$vec; 8]) -> [$vec; 8] {
                    let lo = Self::reduce_half::<0>(&mut limbs);
                    let hi = Self::reduce_half::<4>(&mut limbs);

                    // For H = 2^208, fold c_U H^2 + c_L H into
                    // c_U + (c_L + c_U) H. Each carry is at most 256.
                    let l0 = limbs[0].add(hi);
                    let u0 = limbs[4].add(lo).add(hi);

                    // Predict the carry out of an ordinary eight-limb propagation.
                    // A half carries iff its first limb carries and all three
                    // remaining limbs are MASK.
                    let one = $vec::splat(1);
                    let low_tail = limbs[1].and(limbs[2]).and(limbs[3]).add(one).shr52();
                    let high_tail = limbs[5].and(limbs[6]).and(limbs[7]).add(one).shr52();
                    let low_carry = l0.shr52().and(low_tail);
                    let top = u0.add(low_carry).shr52().and(high_tail);

                    // Fold that last top carry and calculate the final low-to-high
                    // carry. If top was one, the upper half wraps to at most 512;
                    // adding at most two cannot make it wrap a second time.
                    limbs[0] = l0.add(top);
                    let low_carry = limbs[0].shr52().and(low_tail);
                    limbs[4] = u0.add(top).add(low_carry);
                    Self::reduce_half::<0>(&mut limbs);
                    Self::reduce_half::<4>(&mut limbs);
                    limbs
                }

                #[inline]
                fn reduce_half<const OFFSET: usize>(limbs: &mut [$vec; 8]) -> $vec {
                    let mut carry = $vec::ZERO;
                    let mut i = OFFSET;
                    while i < OFFSET + 4 {
                        let digit = limbs[i].add(carry);
                        limbs[i] = digit.and($vec::splat(MASK));
                        carry = digit.shr52();
                        i += 1;
                    }
                    carry
                }

                #[inline]
                pub(crate) fn add_sub(&self, rhs: &Self, subtract: $vec) -> Self {
                    let mut limbs = [$vec::ZERO; 8];
                    let mut i = 0;
                    while i < 8 {
                        let sum = self.0[i].add(rhs.0[i]);
                        let difference = self.0[i].add($vec::splat(2 * MODULUS[i])).sub(rhs.0[i]);
                        limbs[i] = $vec::select(sum, difference, subtract);
                        i += 1;
                    }
                    Self::carry_reduce_u64(limbs)
                }

                #[inline]
                pub(crate) fn mul_small_lanes(&self, k: $vec) -> Self {
                    self.mul_small_lanes_add(k, &Self([$vec::ZERO; 8]))
                }

                #[inline]
                pub(crate) fn mul_small_lanes_add(&self, k: $vec, addend: &Self) -> Self {
                    // Each digit sums a 52-bit low product, the previous high
                    // product, and a 52-bit addend, plus a high product at 0
                    // and 4 from the top fold. The result is below 2^54.
                    let mut limbs = addend.0;
                    limbs[0] = $vec::madd52lo(limbs[0], self.0[0], k);
                    let mut i = 1;
                    while i < 8 {
                        let hi = $vec::madd52hi(limbs[i], self.0[i - 1], k);
                        limbs[i] = $vec::madd52lo(hi, self.0[i], k);
                        i += 1;
                    }
                    let top = $vec::madd52hi($vec::ZERO, self.0[7], k);
                    limbs[0] = limbs[0].add(top);
                    limbs[4] = limbs[4].add(top);
                    Self::carry_reduce_u64(limbs)
                }

                #[inline]
                pub(crate) fn permute<const IMM: i32>(&self) -> Self {
                    let mut limbs = self.0;
                    let mut i = 0;
                    while i < 8 {
                        limbs[i] = limbs[i].permute::<IMM>();
                        i += 1;
                    }
                    Self(limbs)
                }

                #[inline]
                pub(crate) fn conditional_select(a: &Self, b: &Self, choices: [Choice; $width]) -> Self {
                    let bits = $vec::from_array(choices.map(|choice| u64::from(choice.unwrap_u8())));
                    Self::select(a, b, $vec::mask_from_bit(bits))
                }

                #[inline]
                fn canonical(&self) -> Self {
                    let mut difference = [$vec::ZERO; 8];
                    let mut borrow = $vec::ZERO;
                    let mut i = 0;
                    while i < 8 {
                        let digit = self.0[i].sub($vec::splat(MODULUS[i]).add(borrow));
                        difference[i] = digit.and($vec::splat(MASK));
                        borrow = digit.shr63();
                        i += 1;
                    }
                    Self::select(&Self(difference), self, $vec::mask_from_bit(borrow))
                }

                #[inline]
                pub(crate) fn abs(&self) -> Self {
                    let bit = self.canonical().0[0].and($vec::splat(1));
                    Self::select(self, &self.neg(), $vec::mask_from_bit(bit))
                }

                #[inline]
                pub(crate) fn sqrt_ratio_m1(u: &Self, v: &Self) -> ([Choice; $width], Self) {
                    let root = u.mul(&u.mul(v).pow_p_minus_3_div_4());
                    let check = v.mul(&root.square()).canonical();
                    let u = u.canonical();
                    let v = v.canonical();
                    let mut delta = $vec::ZERO;
                    let mut denominator = $vec::ZERO;
                    let mut i = 0;
                    while i < 8 {
                        delta = delta.or(check.0[i].xor(u.0[i]));
                        denominator = denominator.or(v.0[i]);
                        i += 1;
                    }
                    // Keep the full XOR reduction so LLVM cannot replace it
                    // with a chain of comparisons using masked memory operands.
                    let delta = core::hint::black_box(delta);
                    let equal = $vec::splat(1).xor(delta.or($vec::ZERO.sub(delta)).shr63());
                    let nonzero = denominator.or($vec::ZERO.sub(denominator)).shr63();
                    let square = equal.and(nonzero).to_array();
                    (square.map(|bit| Choice::from(bit as u8)), root.abs())
                }
            }
        }
    }
}

packed_helpers!(Fe4, Vec4, 4);
packed_helpers!(Fe8, Vec8, 8);

pub(crate) struct LastLaneMultiplier([Vec8; 8]);

impl LastLaneMultiplier {
    with_features! {
        #[inline]
        pub(crate) fn new(limbs: &Limbs) -> Self {
            // Precompute rhs * B^i mod p for B = 2^52. Each shift folds the
            // top digit back into digits 0 and 4, since B^8 = B^4 + 1 mod p.
            let mut previous = Vec8::from_array(*limbs);
            let mut powers = [previous; 8];
            for power in &mut powers[1..] {
                let shifted = previous.rotate::<7>().add(previous.rotate::<3>().mask(0x10));
                previous = reduce_horizontal(shifted);
                *power = previous;
            }
            Self(powers)
        }
    }
}

with_features! {
    #[inline]
    fn horizontal_carries(digits: Vec8, mask: Vec8) -> u16 {
        let generate = u16::from(digits.gt_mask(mask));
        let propagate = u16::from(digits.eq_mask(mask));
        // A bitwise carry into the next position is generated by 1+1,
        // propagated by 1+0, and killed by 0+0. XOR with the input
        // parity recovers the carry into each digit, including bit 8.
        ((generate | propagate) + generate) ^ propagate
    }

    #[inline]
    fn reduce_horizontal(columns: Vec8) -> Vec8 {
        let mask = Vec8::splat(MASK);
        let high = columns.shr52();
        let digits = columns.and(mask).add(high.rotate::<7>())
            .add(high.rotate::<3>().mask(0x10));
        // A final carry into B^8 folds into digits 0 and 4. If it
        // was set, these increments leave the final carry set to one:
        // all digits are well below 2B even with an incoming carry.
        let top = (horizontal_carries(digits, mask) >> 8) as u8;
        let one = Vec8::splat(1);
        let digits = digits.add(one.mask(top * 0x11));
        let carries = horizontal_carries(digits, mask) as u8;
        digits.add(one.mask(carries)).and(mask)
    }
}

impl Fe4 {
    pub(crate) const ZERO: Self = Self([Vec4::ZERO; 8]);

    pub(crate) const fn splat(limbs: &Limbs) -> Self {
        Self::from_lanes(&[*limbs; 4])
    }

    with_features! {
        #[inline]
        pub(crate) fn select_lanes(a: &Self, b: &Self, mask: u8) -> Self {
            let mut limbs = [Vec4::ZERO; 8];
            for (i, limb) in limbs.iter_mut().enumerate() {
                *limb = Vec4::select_lanes(a.0[i], b.0[i], mask);
            }
            Self(limbs)
        }

        #[inline]
        pub(crate) fn select(a: &Self, b: &Self, mask: Vec4) -> Self {
            let mut limbs = [Vec4::ZERO; 8];
            let mut i = 0;
            while i < 8 {
                limbs[i] = Vec4::select(a.0[i], b.0[i], mask);
                i += 1;
            }
            Self(limbs)
        }

        #[inline]
        pub(crate) fn join(&self, hi: &Self) -> Fe8 {
            let mut limbs = [Vec8::ZERO; 8];
            let mut i = 0;
            while i < 8 {
                limbs[i] = self.0[i].join(hi.0[i]);
                i += 1;
            }
            Fe8(limbs)
        }

        #[inline]
        pub(crate) fn lane<const LANE: usize>(&self) -> Limbs {
            let mut limbs = ZERO;
            let mut i = 0;
            while i < 8 {
                limbs[i] = self.0[i].to_array()[LANE];
                i += 1;
            }
            limbs
        }

        #[inline]
        pub(crate) fn mul_last_lane(&self, rhs: &LastLaneMultiplier) -> Self {
            let [l0, l1, l2, l3, l4, l5, l6, l7] = self.0;
            // Transpose just the active lane into one vector of eight digits.
            let [_, _, _, low] = Vec4::transpose([l0, l1, l2, l3]);
            let [_, _, _, high] = Vec4::transpose([l4, l5, l6, l7]);
            let mut low_left = Vec8::ZERO;
            let mut high_left = Vec8::ZERO;
            let mut low_right = Vec8::ZERO;
            let mut high_right = Vec8::ZERO;
            // Multiply each broadcast digit by its pre-shifted row. Split
            // the low and high products into separate four-row chains.
            macro_rules! row {
                ($i:literal, $lhs:ident, $low:ident, $high:ident) => {{
                    let digit = $lhs.permute::<{ ($i % 4) * 0x55 }>();
                    let digit = digit.join(digit);
                    $low = Vec8::madd52lo($low, digit, rhs.0[$i]);
                    $high = Vec8::madd52hi($high, digit, rhs.0[$i]);
                }};
            }
            row!(0, low, low_left, high_left);
            row!(1, low, low_left, high_left);
            row!(2, low, low_left, high_left);
            row!(3, low, low_left, high_left);
            row!(4, high, low_right, high_right);
            row!(5, high, low_right, high_right);
            row!(6, high, low_right, high_right);
            row!(7, high, low_right, high_right);
            // Shift the high product digits by one and apply the same fold.
            let upper = high_left.add(high_right);
            let columns = low_left.add(low_right).add(upper.rotate::<7>())
                .add(upper.rotate::<3>().mask(0x10));
            let reduced = reduce_horizontal(columns);
            let lo = reduced.low();
            let hi = reduced.high();
            Self([
                l0.replace_last::<0x00>(lo), l1.replace_last::<0x40>(lo),
                l2.replace_last::<0x80>(lo), l3.replace_last::<0xc0>(lo),
                l4.replace_last::<0x00>(hi), l5.replace_last::<0x40>(hi),
                l6.replace_last::<0x80>(hi), l7.replace_last::<0xc0>(hi),
            ])
        }
    }
}

impl Fe8 {
    with_features! {
        #[inline]
        fn xor_mask_swap(a: &mut Self, b: &mut Self, mask: Vec8) {
            let mut i = 0;
            while i < 8 {
                let delta = a.0[i].xor(b.0[i]).and(mask);
                a.0[i] = a.0[i].xor(delta);
                b.0[i] = b.0[i].xor(delta);
                i += 1;
            }
        }

        #[inline]
        pub(crate) fn low(&self) -> Fe4 {
            let mut limbs = [Vec4::ZERO; 8];
            let mut i = 0;
            while i < 8 {
                limbs[i] = self.0[i].low();
                i += 1;
            }
            Fe4(limbs)
        }

        #[inline]
        pub(crate) fn high(&self) -> Fe4 {
            let mut limbs = [Vec4::ZERO; 8];
            let mut i = 0;
            while i < 8 {
                limbs[i] = self.0[i].high();
                i += 1;
            }
            Fe4(limbs)
        }
    }
}

impl Fe4 {
    with_features! {
        #[inline]
        pub(crate) fn transpose([a, b, c, d]: [Self; 4]) -> [Self; 4] {
            let mut rows = [Self::ZERO; 4];
            let mut limb = 0;
            while limb < 8 {
                let [r0, r1, r2, r3] = Vec4::transpose([a.0[limb], b.0[limb], c.0[limb], d.0[limb]]);
                rows[0].0[limb] = r0;
                rows[1].0[limb] = r1;
                rows[2].0[limb] = r2;
                rows[3].0[limb] = r3;
                limb += 1;
            }
            rows
        }
    }
}

#[cfg(test)]
#[allow(unsafe_code)]
mod packed_tests {
    use super::*;
    use crate::portable::field::{Fe4 as Portable4, Fe8 as Portable8};
    use core::array::from_fn;

    // Split the wide digits into two ordinary radix-2^52 field elements.
    // The top high digit is folded at weights 1 and H.
    fn split(wide: &Limbs) -> (Limbs, Limbs) {
        let top = wide[7] >> 52;
        let low = wide.map(|digit| digit & MASK);
        let mut high = [top, 0, 0, 0, top, 0, 0, 0];
        for i in 1..8 {
            high[i] += wide[i - 1] >> 52;
        }
        (low, high)
    }

    #[target_feature(enable = "avx512ifma,avx512vl")]
    fn check_reduction(wide: &[Limbs; 8]) {
        for digits in wide {
            let reduced = reduce_horizontal(Vec8::from_array(*digits)).to_array();
            assert_eq!(to_bytes(&reduced), to_bytes(&carry_reduce_limbs(*digits)));
            assert!(reduced.iter().all(|&digit| digit <= MASK));
        }

        let columns = from_fn(|digit| Vec8::from_array(wide.map(|lane| lane[digit])));
        let reduced = Fe8::carry_reduce_u64(columns).unpack();
        let split = wide.map(|lane| split(&lane));
        let low = split.map(|(low, _)| low);
        let high = split.map(|(_, high)| high);
        let expected = Portable8::pack(&low).add(&Portable8::pack(&high));
        assert_eq!(reduced, expected.unpack());
        assert!(reduced.iter().flatten().all(|&digit| digit <= MASK));

        for start in [0, 4] {
            let columns =
                from_fn(|digit| Vec4::from_array(from_fn(|lane| wide[start + lane][digit])));
            let reduced = Fe4::carry_reduce_u64(columns).unpack();
            let expected = Portable4::pack(&from_fn(|i| low[start + i]))
                .add(&Portable4::pack(&from_fn(|i| high[start + i])));
            assert_eq!(reduced, expected.unpack());
            assert!(reduced.iter().flatten().all(|&digit| digit <= MASK));
        }
    }

    #[test]
    fn reduction_propagates_across_both_halves() {
        if !crate::require_test_ifma() {
            return;
        }
        let mut p_minus_one = MODULUS;
        p_minus_one[0] -= 1;
        let mut p_plus_one = MODULUS;
        p_plus_one[0] += 1;
        let mut both_carries = [MASK; 8];
        both_carries[3] += 1 << 52;
        both_carries[7] += 1 << 52;
        let mut lower_carry_after_top_fold = both_carries;
        lower_carry_after_top_fold[0] -= 1;
        let mut top_carry_from_lower_half = both_carries;
        top_carry_from_lower_half[4] -= 2;
        // SAFETY: The test checks that all required target features are available.
        unsafe {
            check_reduction(&[
                ZERO,
                ONE,
                p_minus_one,
                MODULUS,
                p_plus_one,
                [MASK; 8],
                both_carries,
                [(1 << 60) - 1; 8],
            ]);
            check_reduction(&[
                lower_carry_after_top_fold,
                top_carry_from_lower_half,
                both_carries,
                [(1 << 60) - 1; 8],
                MODULUS.map(|digit| 2 * digit),
                [44 * MASK; 8],
                MODULUS,
                p_plus_one,
            ]);
            let mut state = 0xcdb8_7ddb_0ad4_3f71u64;
            for _ in 0..32 {
                check_reduction(&from_fn(|_| {
                    from_fn(|_| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        state & ((1 << 60) - 1)
                    })
                }));
            }
        }
    }

    #[target_feature(enable = "avx512ifma,avx512vl")]
    fn check_field_products(a: [Limbs; 8], b: [Limbs; 8]) {
        macro_rules! check {
            ($f:ident, $p:ident, $v:ident, $left:expr, $right:expr) => {{
                let a = $f::pack(&$left);
                let b = $f::pack(&$right);
                let pa = $p::pack(&$left);
                let pb = $p::pack(&$right);
                let sum = pa.add(&pb);
                let diff = pa.sub(&pb);
                for (actual, expected) in [
                    (a.add(&b), sum),
                    (a.sub(&b), diff),
                    (a.mul_small(u32::MAX), pa.mul_small(u32::MAX)),
                    (a.mul(&b), pa.mul(&pb)),
                    (a.square(), pa.square()),
                ] {
                    assert_eq!(actual.to_bytes(), expected.to_bytes());
                    assert!(actual.unpack().iter().flatten().all(|&digit| digit <= MASK));
                }
                let mixed = a.add_sub(
                    &b,
                    $v::from_array(from_fn(|i| ((i & 1) as u64).wrapping_neg())),
                );
                let a = sum.to_bytes();
                let b = diff.to_bytes();
                assert_eq!(
                    mixed.to_bytes(),
                    from_fn(|i| if i & 1 == 0 { a[i] } else { b[i] })
                );
                assert!(mixed.unpack().iter().flatten().all(|&digit| digit <= MASK));
            }};
        }
        check!(Fe8, Portable8, Vec8, a, b);
        check!(Fe4, Portable4, Vec4, from_fn(|i| a[i]), from_fn(|i| b[i]));

        let packed = Fe4::pack(&from_fn(|i| a[i]));
        let actual = packed.mul_last_lane(&LastLaneMultiplier::new(&b[3]));
        let scalar = Portable4::pack(&[a[3]; 4]).mul(&Portable4::pack(&[b[3]; 4]));
        assert_eq!(&actual.unpack()[..3], &a[..3]);
        assert_eq!(actual.to_bytes()[3], scalar.to_bytes()[0]);
        assert!(actual.unpack().iter().flatten().all(|&digit| digit <= MASK));
    }

    #[test]
    fn field_products_match_portable_at_maximal_karatsuba_sums() {
        if !crate::require_test_ifma() {
            return;
        }
        let max = [MASK; 8];
        let alternating = from_fn(|i| if i % 2 == 0 { MASK } else { 0 });
        let a = [
            max,
            MODULUS,
            zero_halves(max, false),
            max,
            ZERO,
            ONE,
            alternating,
            max,
        ];
        let b = [
            max,
            max,
            zero_halves(max, true),
            max,
            MODULUS,
            max,
            max,
            alternating,
        ];
        // SAFETY: The test checks that all required target features are available.
        unsafe {
            check_field_products(a, b);
            let mut state = 0x2893_78ab_fe17_b60bu64;
            let mut limbs = || {
                from_fn(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state & MASK
                })
            };
            for _ in 0..32 {
                check_field_products(from_fn(|_| limbs()), from_fn(|_| limbs()));
            }
        }
    }

    fn zero_halves(mut limbs: Limbs, high: bool) -> Limbs {
        let start = if high { 4 } else { 0 };
        limbs[start..start + 4].fill(0);
        limbs
    }

    #[test]
    fn fused_small_product_matches_separate_operations() {
        if !crate::require_test_ifma() {
            return;
        }
        // SAFETY: The test checks that all required target features are available.
        unsafe { check_fused_small_product() }
    }

    #[target_feature(enable = "avx512ifma,avx512vl")]
    fn check_fused_small_product() {
        let wide = [MASK; 8];
        let lanes = [wide, wide, MODULUS, ONE];
        let addends = [wide, MODULUS, wide, wide];
        let k = [0, u32::MAX, 44875, 1];
        let actual = Fe4::from_lanes(&lanes).mul_small_lanes_add(
            Vec4::from_array(k.map(u64::from)),
            &Fe4::from_lanes(&addends),
        );
        let expected = from_fn(|i| {
            let input = Portable4::pack(&[lanes[i]; 4]);
            input
                .mul_small(k[i])
                .add(&Portable4::pack(&[addends[i]; 4]))
                .to_bytes()[0]
        });
        assert_eq!(actual.to_bytes(), expected);
        assert!(actual.unpack().iter().flatten().all(|&digit| digit <= MASK));
    }

    #[target_feature(enable = "avx512ifma,avx512vl")]
    fn check_sqrt_ratio_m1() {
        let four = [4, 0, 0, 0, 0, 0, 0, 0];
        let u = [ZERO, ZERO, ONE, ONE, ONE, four, MODULUS, ONE];
        let v = [ZERO, ONE, ZERO, MODULUS, ONE, ONE, ONE, four];
        let (square, root) = Fe8::sqrt_ratio_m1(&Fe8::pack_limbs(&u), &Fe8::pack_limbs(&v));
        assert_eq!(
            square.map(|choice| choice.unwrap_u8()),
            [0, 1, 0, 0, 1, 1, 1, 1]
        );
        assert_eq!(&root.to_bytes()[..4], &[[0; 52]; 4]);
        assert_eq!(root.to_bytes()[5], to_bytes(&[2, 0, 0, 0, 0, 0, 0, 0]));
        assert_eq!(root.to_bytes()[7][0] & 1, 0);

        let u = Fe4::pack_limbs(&from_fn(|i| u[i]));
        let v = Fe4::pack_limbs(&from_fn(|i| v[i]));
        let (square, root) = Fe4::sqrt_ratio_m1(&u, &v);
        assert_eq!(square.map(|choice| choice.unwrap_u8()), [0, 1, 0, 0]);
        assert_eq!(root.to_bytes(), [[0; 52]; 4]);
    }

    #[test]
    fn square_root_zero_denominators_are_invalid() {
        if crate::require_test_ifma() {
            // SAFETY: The test checks that all required target features are available.
            unsafe { check_sqrt_ratio_m1() }
        }
    }
}
