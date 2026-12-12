// Elligator-2 on packed fields, shared by the portable and AVX-512 backends.

use subtle::{Choice, ConstantTimeEq};

use super::edwards::EdwardsPoint;
use super::field::{Fe4, Limbs, MASK, ONE, ZERO, add_limbs, decode_limbs, select_limbs, to_bytes};

portable_only! { use crate::decaf::DecafField; }

const A: Limbs = [179502, 0, 0, 0, 0, 0, 0, 0];
const A_SQUARED: Limbs = [A[0] * A[0], 0, 0, 0, 0, 0, 0, 0];
const Q4_U: Limbs = [MASK - 1, MASK, MASK, MASK, MASK - 1, MASK, MASK, MASK];
const Q4_V: Limbs = [
    0xf9a165980c711,
    0x18ddb862340d3,
    0x97c1ddeaca3ac,
    0x11e6e13200312,
    0xd207b6ef8b248,
    0x56094b157a2d9,
    0x8ca6416e2afcc,
    0x6b842b66e9d9a,
];
const NEG_Q4_V: Limbs = {
    let mut limbs = [0; 8];
    let mut i = 0;
    while i < 8 {
        limbs[i] = MASK - (i == 4) as u64 - Q4_V[i];
        i += 1;
    }
    limbs
};

with_features! {
    pub(crate) fn decode(rep: &[u8; 52]) -> [u8; 52] {
        let r2 = Fe4::pack_limbs(&[decode_limbs(rep), ZERO, ZERO, ZERO]).square();
        let one = Fe4::pack_limbs(&[ONE, ZERO, ZERO, ZERO]);
        let d = one.sub(&r2);
        let a = Fe4::pack_limbs(&[A, ZERO, ZERO, ZERO]);
        let minus_a = a.neg();
        // The Montgomery right-hand side at u1 is num/d^4. If d is zero,
        // the same formulas give u1 = num = 0 and select u1.
        let a_squared = Fe4::pack_limbs(&[A_SQUARED, ZERO, ZERO, ZERO]);
        let num = minus_a.mul(&d).mul(&a_squared.mul(&r2).add(&d.square()));
        let inputs = Fe4::pack_limbs(&[d.unpack()[0], num.unpack()[0], ZERO, ZERO]);
        let power = inputs.pow_p_minus_3_div_4();
        let inverse = power.square().square().mul(&inputs);
        let root_squared = power.mul(&inputs).square().unpack()[1];
        let square = to_bytes(&root_squared).ct_eq(&to_bytes(&inputs.unpack()[1]));
        let u1 = minus_a.mul(&inverse);
        let u2 = minus_a.sub(&u1);
        to_bytes(&select_limbs(&u2.unpack()[0], &u1.unpack()[0], square))
    }

    pub(crate) fn encode(u: &[u8; 52], v_is_neg: Choice) -> ([u8; 52], Choice) {
        let (r, valid) = encode_field(&decode_limbs(u), v_is_neg);
        (to_bytes(&select_limbs(&ZERO, &r.unpack()[0], valid)), valid)
    }

    #[inline]
    fn encode_field(u: &Limbs, v_is_neg: Choice) -> (Fe4, Choice) {
        let u = Fe4::pack_limbs(&[*u, ZERO, ZERO, ZERO]);
        let u_plus_a = u.add(&Fe4::pack_limbs(&[A, ZERO, ZERO, ZERO]));
        let choice = [v_is_neg; 4];
        let numerator = Fe4::conditional_select(&u_plus_a, &u, choice);
        let denominator = Fe4::conditional_select(&u, &u_plus_a, choice);
        let ([square, ..], r) = Fe4::sqrt_ratio_m1(&numerator, &denominator);
        let valid = square
            & !to_bytes(&u.unpack()[0]).ct_eq(&[0; 52])
            & !to_bytes(&u_plus_a.unpack()[0]).ct_eq(&[0; 52]);
        (r, valid)
    }

    pub(crate) fn encode_stealth(k: &[u8; 52], infinity: Choice, tweak: u8) -> ([u8; 52], Choice) {
        let point = EdwardsPoint::mul_base_bytes(k);
        let coordinates = point_coordinates(&point);
        let [x, y, z, _] = coordinates.unpack();
        let [xx, yy, ..] = coordinates.square().unpack();
        let [inv_x, inv_y, inv_xx_yy, _] =
            Fe4::pack_limbs(&[x, y, add_limbs(&xx, &yy), ONE]).invert().unpack();

        let ratios = Fe4::pack_limbs(&[y, z, x, xx])
            .mul(&Fe4::pack_limbs(&[inv_x, inv_x, inv_y, inv_xx_yy]));
        let [y_over_x, _, _, inv_u_plus_one] = ratios.unpack();
        let [u, zz, inv_u, _] = ratios.square().unpack();
        let v = Fe4::pack_limbs(&[y_over_x, ZERO, ZERO, ZERO]).mul(
            &Fe4::pack_limbs(&[zz, ZERO, ZERO, ZERO]).double()
                .sub(&Fe4::pack_limbs(&[add_limbs(&u, &ONE), ZERO, ZERO, ZERO])),
        );
        let neg_p = Choice::from((tweak >> 3) & 1);
        let v = Fe4::conditional_select(&v, &v.neg(), [neg_p; 4]).unpack()[0];
        let coset = tweak & 3;
        let [u, v] = shift_coset(u, v, inv_u, inv_u_plus_one, infinity, coset);

        let (r, encodable) = encode_field(&u, Choice::from(to_bytes(&v)[0] & 1));
        let valid = encodable & !(infinity & coset.ct_eq(&0));
        let sign = Choice::from((tweak >> 2) & 1);
        let signed = Fe4::conditional_select(&r, &r.neg(), [sign; 4]);
        (to_bytes(&select_limbs(&ZERO, &signed.unpack()[0], valid)), valid)
    }

    #[inline]
    fn shift_coset(
        mut u: Limbs, mut v: Limbs, inv_u: Limbs, inv_u_plus_one: Limbs,
        infinity: Choice, coset: u8,
    ) -> [Limbs; 2] {
        // Lanes 0 and 1 add ±Q4. Lane 2 adds Q2 as (1/u, -v/u^2).
        let q_v = Fe4::pack_limbs(&[Q4_V, NEG_Q4_V, ZERO, ZERO]);
        let slopes = Fe4::pack_limbs(&[v, v, v, ZERO]).sub(&q_v)
            .mul(&Fe4::pack_limbs(&[inv_u_plus_one, inv_u_plus_one, inv_u, ZERO]));
        let shifted_u = slopes.square().sub(&Fe4::pack_limbs(&[A, A, ZERO, ZERO]))
            .sub(&Fe4::pack_limbs(&[u, u, ZERO, ZERO]))
            .sub(&Fe4::pack_limbs(&[Q4_U, Q4_U, ZERO, ZERO]));
        let [plus_u, minus_u, ..] = shifted_u.unpack();
        let shifted_v = slopes.mul(&Fe4::pack_limbs(&[u, u, ZERO, ZERO])
            .sub(&Fe4::pack_limbs(&[plus_u, minus_u, inv_u, ZERO])))
            .sub(&Fe4::pack_limbs(&[v, v, ZERO, ZERO]));
        let [plus_v, minus_v, q2_v, _] = shifted_v.unpack();
        let shifts = [
            [select_limbs(&plus_u, &Q4_U, infinity), select_limbs(&plus_v, &Q4_V, infinity)],
            [inv_u, q2_v],
            [select_limbs(&minus_u, &Q4_U, infinity), select_limbs(&minus_v, &NEG_Q4_V, infinity)],
        ];
        for (i, [shift_u, shift_v]) in shifts.iter().enumerate() {
            let selected = coset.ct_eq(&(i as u8 + 1));
            u = select_limbs(&u, shift_u, selected);
            v = select_limbs(&v, shift_v, selected);
        }
        [u, v]
    }
}

portable_only! {
    fn point_coordinates(point: &EdwardsPoint) -> Fe4 {
        Fe4::pack_limbs(&[point.x, point.y, point.z, point.t])
    }
}

avx512_only! {
    fn point_coordinates(point: &EdwardsPoint) -> Fe4 {
        point.0
    }
}
