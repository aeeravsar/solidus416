//! X416 Montgomery ladder and Elligator-2 on the BMI2+ADX field backend.

use subtle::{Choice, ConstantTimeEq};
use zeroize::{Zeroize, Zeroizing};

use crate::edwards::{self, Extended};
use crate::field::FeAsm;

const MONTGOMERY_A: u64 = 179502;
const A: FeAsm = FeAsm::from_u64(MONTGOMERY_A);
const A_SQUARED: FeAsm = FeAsm::from_u64(MONTGOMERY_A * MONTGOMERY_A);
const A_MINUS_ONE: FeAsm = FeAsm::from_u64(MONTGOMERY_A - 1);
const Q4_U: FeAsm = FeAsm::MINUS_ONE;
const Q4_V: FeAsm = FeAsm::from_limbs([
    0xf9a165980c711,
    0x18ddb862340d3,
    0x97c1ddeaca3ac,
    0x11e6e13200312,
    0xd207b6ef8b248,
    0x56094b157a2d9,
    0x8ca6416e2afcc,
    0x6b842b66e9d9a,
]);

#[inline]
fn clamp(scalar: &[u8; 52]) -> Zeroizing<[u8; 52]> {
    let mut clamped = Zeroizing::new(*scalar);
    clamped[0] &= 0xfc;
    clamped[51] |= 0x80;
    clamped
}

struct Xz {
    x: FeAsm,
    z: FeAsm,
}

#[target_feature(enable = "bmi2,adx")]
#[inline]
fn ladder_step(x1: &FeAsm, r2: &mut Xz, r3: &mut Xz) {
    let a = r2.x.add(&r2.z);
    let b = r2.x.sub(&r2.z);
    let c = r3.x.add(&r3.z);
    let d = r3.x.sub(&r3.z);
    let aa = a.square();
    let bb = b.square();
    let da = d.mul(&a);
    let cb = c.mul(&b);
    da.add(&cb).square_to(&mut r3.x);
    x1.mul_to(&da.sub(&cb).square(), &mut r3.z);
    ladder_double_factors(&aa, &bb, r2);
}

#[target_feature(enable = "bmi2,adx")]
#[inline]
fn ladder_double_factors(aa: &FeAsm, bb: &FeAsm, point: &mut Xz) {
    let e = aa.sub(bb);
    aa.mul_to(bb, &mut point.x);
    e.mul_to(&aa.add(&e.mul_small(44875)), &mut point.z);
}

#[target_feature(enable = "bmi2,adx")]
#[inline]
fn ladder_double(point: &mut Xz) {
    let aa = point.x.add(&point.z).square();
    let bb = point.x.sub(&point.z).square();
    ladder_double_factors(&aa, &bb, point);
}

#[target_feature(enable = "bmi2,adx,avx2")]
#[inline]
fn ladder_bits<const START: usize, const END: usize>(
    scalar: &[u8; 52],
    x1: &FeAsm,
    r2: &mut Xz,
    r3: &mut Xz,
    mut swap: u8,
) {
    for t in (START..END).rev() {
        let bit = (scalar[t >> 3] >> (t & 7)) & 1;
        let choice = u64::from(swap ^ bit);
        FeAsm::conditional_swap(&mut r2.x, &mut r3.x, choice);
        FeAsm::conditional_swap(&mut r2.z, &mut r3.z, choice);
        swap = bit;
        ladder_step(x1, r2, r3);
    }

    let choice = u64::from(swap);
    swap.zeroize();
    FeAsm::conditional_swap(&mut r2.x, &mut r3.x, choice);
    FeAsm::conditional_swap(&mut r2.z, &mut r3.z, choice);
}

#[target_feature(enable = "bmi2,adx")]
#[inline]
fn ladder_finish(r2: &mut Xz, r3: &mut Xz) -> [u8; 52] {
    let u = r2.x.mul(&r2.z.invert()).to_bytes();
    r2.x.0.zeroize();
    r2.z.0.zeroize();
    r3.x.0.zeroize();
    r3.z.0.zeroize();
    u
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn ladder(scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52] {
    let x1 = FeAsm::from_bytes_mod_p(point);
    let mut r2 = Xz {
        x: FeAsm::ONE,
        z: FeAsm::ZERO,
    };
    let mut r3 = Xz {
        x: x1,
        z: FeAsm::ONE,
    };
    ladder_bits::<0, 416>(scalar, &x1, &mut r2, &mut r3, 0);
    ladder_finish(&mut r2, &mut r3)
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn x416(scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52] {
    let x1 = FeAsm::from_bytes_mod_p(point);
    // The forced top bit leaves the swapped state (2P, P). The full step
    // represents P as (4*x1^2, 4*x1), which is (0, 0) when x1 = 0.
    let mut r2 = Xz {
        x: x1,
        z: FeAsm::ONE,
    };
    ladder_double(&mut r2);
    let mut r3 = Xz {
        x: x1,
        z: FeAsm::select(&FeAsm::ONE, &FeAsm::ZERO, x1.is_zero()),
    };
    ladder_bits::<2, 415>(scalar, &x1, &mut r2, &mut r3, 1);
    ladder_double(&mut r2);
    ladder_double(&mut r2);
    ladder_finish(&mut r2, &mut r3)
}

#[cfg(test)]
#[target_feature(enable = "bmi2,adx")]
pub(crate) fn edwards_to_montgomery_u(p: &Extended) -> [u8; 52] {
    // The 4-isogeny gives u = (Y/X)^2 and inversion maps zero to zero.
    p.y.mul(&p.x.invert()).square().to_bytes()
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn x416_base(scalar: &[u8; 52]) -> [u8; 52] {
    edwards::mul_base_twisted(&clamp(scalar)).montgomery_u()
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn ell2_decode_bytes(rep: &[u8; 52]) -> [u8; 52] {
    let r = FeAsm::from_bytes_mod_p(rep);
    let r2 = r.square();
    let denominator = FeAsm::ONE.sub(&r2).weak_reduce();
    let minus_a = A.neg().weak_reduce();
    // The curve polynomial at u1 is N / d^4, where d = 1 - r².
    let d2 = denominator.square();
    let inner = r2.mul(&A_SQUARED).add(&d2);
    let n = minus_a.mul(&denominator).loose().mul(&inner);
    let s = d2.mul(&n).pow_p_minus_3_div_4();
    // d * inverse equals the Legendre symbol of d²N. The value is zero
    // only at d = 0, where the prescribed result is u1 = 0.
    let mut inverse = s.square().mul(&n).mul(&denominator);
    let nonsquare = inverse.mul(&denominator).ct_eq(&FeAsm::MINUS_ONE);
    inverse.conditional_negate(nonsquare);
    let u1 = minus_a.mul(&inverse);
    let u2 = minus_a.sub(&u1).weak_reduce();
    FeAsm::select(&u1, &u2, nonsquare).to_bytes()
}

#[target_feature(enable = "bmi2,adx")]
#[inline]
fn ell2_encode_field(u: &FeAsm, v_is_neg: Choice) -> (FeAsm, u64) {
    let u_plus_a = u.add(&A).weak_reduce();
    let sign = u64::from(v_is_neg.unwrap_u8());
    let numerator = FeAsm::select(&u_plus_a, u, sign);
    let denominator = FeAsm::select(u, &u_plus_a, sign);
    let (square, r) = FeAsm::sqrt_ratio_m1(&numerator, &denominator);
    let valid = square & (1 ^ u.is_zero()) & (1 ^ u_plus_a.is_zero());
    (r, valid)
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn ell2_encode_bytes(u: &[u8; 52], v_is_neg: Choice) -> ([u8; 52], Choice) {
    let (r, valid) = ell2_encode_field(&FeAsm::from_bytes_mod_p(u), v_is_neg);
    (
        FeAsm::select(&FeAsm::ZERO, &r, valid).to_bytes(),
        Choice::from(valid as u8),
    )
}

// Adds either sign of Q4 using the shared inverse of u + 1.
#[target_feature(enable = "bmi2,adx")]
#[inline]
fn add_q4(u: &FeAsm, v: &FeAsm, inv_u_plus_one: &FeAsm, q_v: &FeAsm, infinity: u64) -> [FeAsm; 2] {
    let slope = v.sub(q_v).mul(&inv_u_plus_one.loose());
    let shifted_u = slope.square().sub2(u, &A_MINUS_ONE).weak_reduce();
    let shifted_v = u.sub(&shifted_u).mul(&slope.loose()).sub(v).weak_reduce();
    [
        FeAsm::select(&shifted_u, &Q4_U, infinity),
        FeAsm::select(&shifted_v, q_v, infinity),
    ]
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn ell2_encode_stealth_point(
    point: &Extended,
    infinity: Choice,
    tweak: u8,
) -> ([u8; 52], Choice) {
    let xx = point.x.square();
    let yy = point.y.square();
    let sum_squares = xx.add(&yy);
    let xy = point.x.mul(&point.y);

    // Share one inversion across X*Y and X^2+Y^2. Since -1 is nonsquare,
    // their product vanishes only when X or Y is zero. In those cases the
    // affine map gives (u, v) = (0, 0) and both coset inverses are zero.
    let inverse = sum_squares.mul(&xy.loose()).invert();
    let inv_xy = sum_squares.mul(&inverse.loose());
    let y_over_x = yy.mul(&inv_xy);
    let z_over_x = point.z.mul(&point.y).mul(&inv_xy);
    let mut u = y_over_x.square();
    let u_plus_one = u.add(&FeAsm::ONE).weak_reduce();
    let zz = z_over_x.square();
    let mut v = y_over_x.loose().mul(&zz.add_sub(&zz, &u_plus_one));
    v.conditional_negate(u64::from((tweak >> 3) & 1));

    let inv_u = xx.mul(&inv_xy).square();
    let inv_u_plus_one = xx.mul(&xy.mul(&inverse));
    let infinity = u64::from(infinity.unwrap_u8());
    let shifts = [
        add_q4(&u, &v, &inv_u_plus_one, &Q4_V, infinity),
        [inv_u, v.neg().mul(&inv_u.square().loose())],
        add_q4(&u, &v, &inv_u_plus_one, &Q4_V.neg().weak_reduce(), infinity),
    ];

    let coset = tweak & 3;
    for (i, [shift_u, shift_v]) in shifts.iter().enumerate() {
        let choice = u64::from(coset.ct_eq(&(i as u8 + 1)).unwrap_u8());
        u = FeAsm::select(&u, shift_u, choice);
        v = FeAsm::select(&v, shift_v, choice);
    }

    let (mut r, encodable) = ell2_encode_field(&u, Choice::from(v.is_negative() as u8));
    let valid = encodable & (1 ^ (infinity & u64::from(coset.ct_eq(&0).unwrap_u8())));
    r.conditional_negate(u64::from((tweak >> 2) & 1));
    (
        FeAsm::select(&FeAsm::ZERO, &r, valid).to_bytes(),
        Choice::from(valid as u8),
    )
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn ell2_encode_stealth_bytes(
    k: &[u8; 52],
    infinity: Choice,
    tweak: u8,
) -> ([u8; 52], Choice) {
    ell2_encode_stealth_point(&edwards::mul_base(k), infinity, tweak)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::X416_BASEPOINT_BYTES;

    // Selected vectors from spec/solidus416_test_vectors.json.
    const P: &str = "fffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffff";
    const MINUS_ONE: &str = "fefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffff";
    const MINUS_A: &str = "d142fdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffff";
    const BASE_DOUBLED: &str = "7c9c61483ed0bc2c0d54907d28d1d90aef0499613bd5e888a1dbf531cc09d4b2bf9e1e23bda6398f6838be57b7249e0fb27397d7";
    const SECRET: &str = "0b6b06e6d847d1667afa9e9b15fa51349595862406b370916bf558e4e6432bcbe349de92b21c2641e2966843372fb3fa54ebb598";
    const BASE_U: &str = "485d0de2b31780c71f3f576b5cc6bc95901ab863b251db73575d6e93cb03af4d0efe36042b39e6141ad7ab0ad01f84f1f31d9690";

    fn hex(s: &str) -> [u8; 52] {
        assert_eq!(s.len(), 104);
        core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
    }

    #[test]
    fn ladder_and_x416_vectors() {
        let Some(backend) = crate::require_test_asm() else {
            return;
        };

        let zero = [0; 52];
        let mut one = zero;
        one[0] = 1;
        let base = X416_BASEPOINT_BYTES;
        assert_eq!(backend.ladder(&zero, &base), zero);
        assert_eq!(backend.ladder(&one, &base), base);
        assert_eq!(backend.ladder(&base, &base), hex(BASE_DOUBLED));
        assert_eq!(
            backend.ladder(&[255; 52], &base),
            hex(
                "421073808acc36eab3079f89ac1ef039a93358e16c6d5ade133025d91f178582ceb16a17dd2be4a1c558d12dda5454dc09110d33"
            )
        );
        assert_eq!(backend.ladder(&one, &hex(MINUS_ONE)), hex(MINUS_ONE));

        let secret = hex(SECRET);
        let mut same_clamped_scalar = secret;
        same_clamped_scalar[0] ^= 3;
        same_clamped_scalar[51] ^= 0x80;
        let mut p_plus_two = zero;
        p_plus_two[0] = 1;
        p_plus_two[26..].fill(255);
        assert_eq!(backend.x416(&secret, &base), hex(BASE_U));
        assert_eq!(backend.x416_base(&secret), hex(BASE_U));
        assert_eq!(backend.x416(&same_clamped_scalar, &p_plus_two), hex(BASE_U));
        for low_order in [zero, one, hex(MINUS_ONE), hex(P)] {
            assert_eq!(backend.x416(&secret, &low_order), zero);
        }

        let peer = hex(
            "b7a514d94ba5e7cd2c509039e7dfef9604e10795a7c2c5c5756b0a4999e3d136861fe531ee5419953c1106bebade487a09263f6c",
        );
        assert_eq!(
            backend.x416(&peer, &hex(BASE_U)),
            hex(
                "245b2242b141c21c6aa76a8b10a7a6f5755f842b48daf0edfe4383923b481bbbf0255d31186f993aaa13e02a4d516ed94b8eaf58"
            )
        );
    }

    #[test]
    fn clamped_ladder_matches_full_ladder() {
        let Some(backend) = crate::require_test_asm() else {
            return;
        };
        let mut state = 0x257a_6138_faec_a445u64;
        let mut bytes = || {
            core::array::from_fn(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
        };
        for _ in 0..12 {
            let scalar = bytes();
            let point = bytes();
            assert_eq!(
                backend.x416(&scalar, &point),
                backend.ladder(&clamp(&scalar), &point)
            );
            assert_eq!(
                backend.x416_base(&scalar),
                backend.x416(&scalar, &X416_BASEPOINT_BYTES)
            );
        }
    }

    #[test]
    fn elligator_encode_decode_vectors() {
        let Some(backend) = crate::require_test_asm() else {
            return;
        };
        let zero = [0; 52];
        let mut one = zero;
        one[0] = 1;
        assert_eq!(backend.ell2_decode_bytes(&zero), hex(MINUS_A));
        assert_eq!(backend.ell2_decode_bytes(&hex(P)), hex(MINUS_A));
        assert_eq!(backend.ell2_decode_bytes(&one), zero);
        assert_eq!(backend.ell2_decode_bytes(&hex(MINUS_ONE)), zero);

        for (parity, expected) in [
            (
                0,
                "ee01a2728eec87f99fe80d428dd92348b561a13574bee868a4de789e65b9d335c9ac4333931ef181634e6cbc2d5a8a747adbaa2e",
            ),
            (
                1,
                "a49cd7784cb333501d6ca738fa7b6230c3ea293ecba8915a0484f6ffa73101cc8a447b2245db1b227c001288d903a492b6619c4a",
            ),
        ] {
            let u = hex(BASE_DOUBLED);
            let (r, valid) = backend.ell2_encode_bytes(&u, Choice::from(parity));
            assert_eq!((r, valid.unwrap_u8()), (hex(expected), 1));
            assert_eq!(backend.ell2_decode_bytes(&r), u);
            for invalid in [zero, hex(P), hex(MINUS_A), X416_BASEPOINT_BYTES] {
                let (r, valid) = backend.ell2_encode_bytes(&invalid, Choice::from(parity));
                assert_eq!((r, valid.unwrap_u8()), (zero, 0));
            }
        }
    }

    #[test]
    fn elligator_decode_matches_separate_exponents() {
        if crate::require_test_asm().is_none() {
            return;
        }
        // SAFETY: Hardware detection checked BMI2 and ADX above.
        #[expect(unsafe_code)]
        unsafe {
            check_elligator_decode();
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    fn check_elligator_decode() {
        let mut state = 0xae90_2d7d_e40e_f365u64;
        let random = (0..64).map(|_| {
            core::array::from_fn(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
        });
        let mut p_plus_one = hex(P);
        p_plus_one[..26].fill(0);
        p_plus_one[26] = 0xff;
        let edges = [
            [0; 52],
            FeAsm::ONE.to_bytes(),
            hex(MINUS_ONE),
            hex(P),
            p_plus_one,
            [255; 52],
        ];
        for rep in edges.into_iter().chain(random) {
            let r = FeAsm::from_bytes_mod_p(&rep);
            let d = FeAsm::ONE.sub(&r.square()).weak_reduce();
            let inv = d.pow_p_minus_3_div_4().square_n(2).mul(&d);
            let minus_a = A.neg().weak_reduce();
            let u1 = minus_a.mul(&inv);
            let rhs = u1
                .loose()
                .mul(&u1.square().add(&A.mul(&u1)).weak_reduce().add(&FeAsm::ONE));
            let (square, _) = FeAsm::sqrt_ratio_m1(&rhs, &FeAsm::ONE);
            let u2 = minus_a.sub(&u1).weak_reduce();
            assert_eq!(
                ell2_decode_bytes(&rep),
                FeAsm::select(&u2, &u1, square).to_bytes()
            );
        }
    }

    #[test]
    fn edwards_conversion_and_elligator_stealth_points() {
        if crate::require_test_asm().is_none() {
            return;
        }
        // SAFETY: The test checked BMI2 and ADX support above.
        #[expect(unsafe_code)]
        unsafe {
            check_stealth_points();
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    fn check_stealth_points() {
        let fe = |s| FeAsm::from_bytes_mod_p(&hex(s));
        // The clamped SECRET times G_E, computed by affine Edwards addition
        // modulo p, then represented in projective coordinates with Z = 7.
        let point = Extended {
            x: fe(
                "231f8149472613a6b1142996f8112eda25bbdc26ece7a9236229a5d394c72dd6921724495ae977b95e1592d9037d30d179a8a437",
            ),
            y: fe(
                "acbab820953f4033242e0060053e8b28ec961a23fb1c3f7ccfab7e30a624ddce71d6791358046057a1f8bc182fce49d0c7c19415",
            ),
            z: FeAsm::from_u64(7),
            t: fe(
                "11697baddfcc6bc8e6ba02cf88cde71f514825ad1b12b42578d3510051a65797cc3edd0805a3af20788f6d7274a3b4dbf6df9fa9",
            ),
        };
        assert_eq!(edwards_to_montgomery_u(&point), hex(BASE_U));
        for (tweak, u, expected) in [
            (
                0,
                BASE_U,
                "7a6614e7663305f7e316d61c9706a1af6e526cd0ca8ec0000ddf9aeeeb5e390f4ca90aa306c629c48efd3ef85c0ca552a21908aa",
            ),
            (
                4,
                BASE_U,
                "8599eb1899ccfa081ce929e368f95e5091ad932f35713ffff220641114a1c6f0b356f55cf939d63b7102c107a3f35aad5de6f755",
            ),
            (
                8,
                BASE_U,
                "7ebce742b939a957769c38eaffb39b7b39cd8a07422c8959ccb9a5c0336bdae0ecdba5eb6f38350c901663fa07c3939d9984c8a2",
            ),
            (
                1,
                "924f23a995c4861435181637331e60698b1eee565c0162879dee569c3cc40d2a9feae4c72a65f5c2e9cac74386a79ce486661986",
                "4af5af736d124a7ca24768387a3754c2f018a93f25d43d5e65c5cafb848e9d78c63dc989a18ffbdb13f7c46ccc592b23b156e609",
            ),
            (
                3,
                "a274aa08ee474fdc8158f0293fbddfaedaa7a45d38081ecefca65686a0bea5ba485b696eb685921224c48d6b3b975ec384552b0a",
                "2ce6271e85de073e6c849767df2995d206bfccdb9a62034c0803f038e9de257a1295e797ac61048ef909f1ca080c4679732b1173",
            ),
        ] {
            let (r, valid) = ell2_encode_stealth_point(&point, Choice::from(0), tweak | 0xf0);
            assert_eq!((r, valid.unwrap_u8()), (hex(expected), 1), "tweak {tweak}");
            assert_eq!(ell2_decode_bytes(&r), hex(u));
        }

        // The fixture's Q2 coset is non-representable.
        let (r, valid) = ell2_encode_stealth_point(&point, Choice::from(0), 2);
        assert_eq!((r, valid.unwrap_u8()), ([0; 52], 0));

        // A second spec fixture has an encodable Q2 coset.
        let point = Extended {
            x: fe(
                "2cf919c7baf056f9f7874d8eefe02a811423a3d88f81bc714e3178322a358f287436e5fbc50ebd7b080eae574e9750d670fb0b01",
            ),
            y: fe(
                "e070aefa32aa75ea04152d9d3f5f969e19f4de290ea3e68c1c8ce2aaff79b3af62f13dd38fb1706ba438aee9df93c6e071f91454",
            ),
            z: FeAsm::ONE,
            t: fe(
                "dad1b595c27062353751e49db1cc0fc62bd6ea0e025332a1619b106bff02dc4b2b1bf6dd6969e087ab45e236a7c6ae6a5557656e",
            ),
        };
        let (r, valid) = ell2_encode_stealth_point(&point, Choice::from(0), 2);
        assert_eq!(valid.unwrap_u8(), 1);
        assert_eq!(
            r,
            hex(
                "4c61e004b63b3dd601a6a804c406dda04c9dc6d3bc50ced17e0477edf9d4f3789f2ecbc4b2f16f9516a4fa6f3c17a5b7503eaedf"
            )
        );

        let identity = Extended {
            x: FeAsm::ZERO,
            y: FeAsm::ONE,
            z: FeAsm::ONE,
            t: FeAsm::ZERO,
        };
        assert_eq!(edwards_to_montgomery_u(&identity), [0; 52]);
        for tweak in 0..16 {
            let (r, valid) = ell2_encode_stealth_point(&identity, Choice::from(1), tweak);
            assert_eq!((r, valid.unwrap_u8()), ([0; 52], 0), "tweak {tweak}");
        }
    }
}
