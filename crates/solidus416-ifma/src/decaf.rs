//! Decaf formulas shared by the portable and hardware lanes.

type Limbs = [u64; 8];

pub(crate) const MINUS_D: u32 = 44875;
pub(crate) const ONE_MINUS_D: u32 = 1 + MINUS_D;
pub(crate) const ONE_MINUS_TWO_D: u32 = 1 + 2 * MINUS_D;
pub(crate) const ONE: Limbs = [1, 0, 0, 0, 0, 0, 0, 0];
pub(crate) const SQRT_MINUS_D: Limbs = [
    0xf_cd0b_2cc0_6388,
    0x0_c6ed_c311_a069,
    0x4_be0e_ef56_51d6,
    0x8_8f37_0990_0189,
    0xe_903d_b77c_5923,
    0x2_b04a_58ab_d16c,
    0x4_6532_0b71_57e6,
    0xb_5c21_5b37_4ecd,
];
pub(crate) const INVSQRT_MINUS_D: Limbs = [
    0xa_57a2_8ff8_aded,
    0x4_d527_fa77_0d71,
    0x6_c240_1f1e_742c,
    0xb_abde_a834_4f57,
    0x2_f9f6_3f0c_1004,
    0x3_59ea_9031_e2d3,
    0x5_4d1c_f842_492d,
    0x9_ddf0_676c_558b,
];

macro_rules! compress {
    ($field:ident, $x:expr, $z:expr, $t:expr) => {{
        use $crate::decaf::formulas::{INVSQRT_MINUS_D, ONE_MINUS_D, SQRT_MINUS_D};

        let (x, z, t) = ($x, $z, $t);
        let u1 = x.add(&t).mul(&x.sub(&t));
        let radicand = u1.mul(&x.square()).mul_small(ONE_MINUS_D);
        let invsqrt = radicand.pow_p_minus_3_div_4().abs();
        let ratio = invsqrt.mul(&u1).mul(&$field::splat(&SQRT_MINUS_D)).abs();
        let u2 = $field::splat(&INVSQRT_MINUS_D).mul(&ratio).mul(&z).sub(&t);
        invsqrt
            .mul(&x)
            .mul(&u2)
            .mul_small(ONE_MINUS_D)
            .abs()
            .to_bytes()
    }};
}

macro_rules! decompress {
    ($field:ident, $bytes:expr) => {{
        use subtle::ConstantTimeEq;
        use $crate::decaf::formulas::{INVSQRT_MINUS_D, MINUS_D, ONE, SQRT_MINUS_D};

        let bytes = $bytes;
        let one = $field::splat(&ONE);
        let s = $field::from_bytes_mod_p(bytes);
        let canonical = s.to_bytes();
        let ss = s.square();
        let u1 = one.add(&ss);
        let u1_squared = u1.square();
        let u2 = u1_squared.add(&ss.mul_small(4 * MINUS_D));
        let (was_square, invsqrt) = $field::sqrt_ratio_m1(&one, &u2.mul(&u1_squared));
        let u3 = s
            .double()
            .mul(&invsqrt)
            .mul(&u1)
            .mul(&$field::splat(&SQRT_MINUS_D))
            .abs();
        let x = u3
            .mul(&invsqrt)
            .mul(&u2)
            .mul(&$field::splat(&INVSQRT_MINUS_D));
        let y = one.sub(&ss).mul(&invsqrt).mul(&u1);
        let valid = core::array::from_fn(|lane| {
            canonical[lane].ct_eq(&bytes[lane])
                & !subtle::Choice::from(bytes[lane][0] & 1)
                & was_square[lane]
        });
        let zero = $field::splat(&[0; 8]);
        let t = $field::conditional_select(&zero, &x.mul(&y), valid);
        let x = $field::conditional_select(&zero, &x, valid);
        let y = $field::conditional_select(&one, &y, valid);
        (x.unpack(), y.unpack(), t.unpack(), valid)
    }};
}

macro_rules! map {
    ($field:ident, $t:expr) => {{
        use $crate::decaf::formulas::{MINUS_D, ONE, ONE_MINUS_TWO_D};

        let t = $t;
        let one = $field::splat(&ONE);
        let r = t.square().neg();
        let r_plus_one = r.add(&one);
        let r_minus_one = r.sub(&one);
        let u0 = r_minus_one.mul_small(MINUS_D).neg();
        let u1 = u0.add(&one).mul(&u0.sub(&r));
        let denominator = r_plus_one.mul(&u1);
        let numerator = $field::splat(&[u64::from(ONE_MINUS_TWO_D), 0, 0, 0, 0, 0, 0, 0]);
        let (was_square, v) = $field::sqrt_ratio_m1(&numerator, &denominator);
        let v_prime = $field::conditional_select(&t.mul(&v), &v, was_square);
        let sign = $field::conditional_select(&one.neg(), &one, was_square);
        let s = v_prime.mul(&r_plus_one);
        let ss = s.square();
        let w0 = s.abs().double();
        let w1 = ss.add(&one);
        let w2 = ss.sub(&one);
        let w3 = v_prime
            .mul(&s)
            .mul(&r_minus_one)
            .mul_small(ONE_MINUS_TWO_D)
            .add(&sign);
        (w0.mul(&w3), w2.mul(&w1), w1.mul(&w3), w0.mul(&w2))
    }};
}

pub(crate) use {compress, decompress, map};

pub(crate) fn map_inputs(bytes: &[u8; 104]) -> ([u8; 52], [u8; 52]) {
    let (first, second) = bytes.split_at(52);
    (first.try_into().unwrap(), second.try_into().unwrap())
}
