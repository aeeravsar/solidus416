//! Solidus416 Decaf compression, decompression, and hash-to-group on BMI2+ADX.

use subtle::Choice;

use crate::EdwardsPoint;
use crate::edwards::Extended;
use crate::field::{FeAsm, Loose};

const MINUS_D: u16 = 44875;
const ONE_MINUS_D: u16 = 1 + MINUS_D;
const ONE_MINUS_TWO_D: FeAsm = FeAsm::from_u64(1 + 2 * MINUS_D as u64);
const SQRT_MINUS_D: FeAsm = FeAsm::from_limbs([
    0xf_cd0b_2cc0_6388,
    0x0_c6ed_c311_a069,
    0x4_be0e_ef56_51d6,
    0x8_8f37_0990_0189,
    0xe_903d_b77c_5923,
    0x2_b04a_58ab_d16c,
    0x4_6532_0b71_57e6,
    0xb_5c21_5b37_4ecd,
]);
const INVSQRT_MINUS_D: FeAsm = FeAsm::from_limbs([
    0xa_57a2_8ff8_aded,
    0x4_d527_fa77_0d71,
    0x6_c240_1f1e_742c,
    0xb_abde_a834_4f57,
    0x2_f9f6_3f0c_1004,
    0x3_59ea_9031_e2d3,
    0x5_4d1c_f842_492d,
    0x9_ddf0_676c_558b,
]);

#[inline]
fn abs(mut value: FeAsm) -> FeAsm {
    value.conditional_negate(value.is_negative());
    value
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn compress(point: &EdwardsPoint) -> [u8; 52] {
    let Extended { x, z, t, .. } = Extended::from_public(point);
    let u1 = x.add(&t).mul(&x.sub(&t));
    let radicand = u1.mul(&x.square()).mul_small(ONE_MINUS_D);
    // The square-root ratio with numerator one returns this even root.
    let invsqrt = abs(radicand.pow_p_minus_3_div_4());
    let ratio = abs(invsqrt.mul(&u1).mul(&SQRT_MINUS_D));
    let u2 = INVSQRT_MINUS_D.mul(&ratio).mul(&z).sub(&t);
    let s = u2.mul(&invsqrt.mul(&x).loose()).mul_small(ONE_MINUS_D);
    abs(s).to_bytes()
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn decompress(bytes: &[u8; 52]) -> (EdwardsPoint, Choice) {
    let (s, canonical) = FeAsm::from_bytes_canonical(bytes);
    let ss = s.square();
    let u1 = FeAsm::ONE.add(&ss);
    let u1_squared = u1.square();
    let minus_d_ss = ss.mul_small(MINUS_D);
    // u2 = u1^2 - 4*d*s^2 has limbs below 5*(B + 2^20) < 8*B.
    let u2 = Loose(core::array::from_fn(|i| {
        u1_squared.0[i].wrapping_add(minus_d_ss.0[i] << 2)
    }));
    let (was_square, invsqrt) = FeAsm::sqrt_ratio_m1(&FeAsm::ONE, &u2.mul(&u1_squared.loose()));
    let u3 = s.double().mul(&invsqrt.loose());
    let u3 = abs(u1.mul(&u3.loose()).mul(&SQRT_MINUS_D));
    let x = u2.mul(&u3.mul(&invsqrt).loose()).mul(&INVSQRT_MINUS_D);
    let y = FeAsm::ONE.sub(&ss).mul(&invsqrt.loose());
    let y = u1.mul(&y.loose());
    let t = x.mul(&y);
    let valid = canonical & (1 ^ u64::from(bytes[0] & 1)) & was_square;
    let point = Extended {
        x: FeAsm::select(&FeAsm::ZERO, &x, valid),
        y: FeAsm::select(&FeAsm::ONE, &y, valid),
        z: FeAsm::ONE,
        t: FeAsm::select(&FeAsm::ZERO, &t, valid),
    };
    (point.to_public(), Choice::from(valid as u8))
}

#[target_feature(enable = "bmi2,adx")]
fn map(bytes: &[u8; 52]) -> Extended {
    let t = FeAsm::from_bytes_mod_p(bytes);
    let r = t.square().neg().weak_reduce();
    let r_plus_one = r.add(&FeAsm::ONE);
    let r_minus_one = r.sub(&FeAsm::ONE);
    let u0 = r_minus_one.mul_small(MINUS_D).neg().weak_reduce();
    let u1 = u0.add(&FeAsm::ONE).mul(&u0.sub(&r));
    let denominator = r_plus_one.mul(&u1.loose());
    let (was_square, v) = FeAsm::sqrt_ratio_m1(&ONE_MINUS_TWO_D, &denominator);
    let v_prime = FeAsm::select(&t.mul(&v), &v, was_square);
    let sign = FeAsm::select(&FeAsm::MINUS_ONE, &FeAsm::ONE, was_square);
    let s = r_plus_one.mul(&v_prime.loose());
    let ss = s.square();
    let w0 = abs(s).double();
    let w1 = ss.add(&FeAsm::ONE);
    let w2 = ss.sub(&FeAsm::ONE);
    let w3_factor = v_prime.mul(&s).loose().mul(&r_minus_one);
    let minus_d_w3 = w3_factor.mul_small(MINUS_D);
    // w3 = w3_factor * (1 - 2*d) + sign stays below 4*(B + 2^20) per limb.
    let w3 = Loose(core::array::from_fn(|i| {
        w3_factor.0[i]
            .wrapping_add(minus_d_w3.0[i] << 1)
            .wrapping_add(sign.0[i])
    }));
    Extended {
        x: w0.mul(&w3),
        y: w2.mul(&w1),
        z: w1.mul(&w3),
        t: w0.mul(&w2),
    }
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn from_uniform(bytes: &[u8; 104]) -> EdwardsPoint {
    let (first, second) = bytes.split_at(52);
    let first = map(first.try_into().unwrap());
    let second = map(second.try_into().unwrap());
    first.add(&second).to_public()
}
