//! Single-operation and eight-way batch X416 Montgomery ladders.

portable_only! { use subtle::{Choice, ConditionallySelectable}; }
use zeroize::Zeroizing;

use super::edwards::{EdwardsPoint, EdwardsPoint8};
use super::field::{Fe4, Fe8, ONE, ZERO, decode_limbs, to_bytes};
portable_only! {
    use super::field::{Limbs, add_limbs, invert_limbs, mul_limbs, mul_small_limbs, sub_limbs};
}
use super::simd::Vec8;

// Solidus416's Montgomery A is 179502, so (A - 2) / 4 is 44875.
const A24: u32 = 44875;

with_features! {
    fn clamp(scalar: &mut [u8; 52]) {
        scalar[0] &= 0xfc;
        scalar[51] |= 0x80;
    }
}

portable_only! {
    #[inline]
    fn conditional_swap(a: &mut Limbs, b: &mut Limbs, choice: Choice) {
        let mut i = 0;
        while i < 8 {
            u64::conditional_swap(&mut a[i], &mut b[i], choice);
            i += 1;
        }
    }
}

portable_only! {
    #[inline]
    fn ladder_step(
        x1: &Limbs,
        x2: &Limbs,
        z2: &Limbs,
        x3: &Limbs,
        z3: &Limbs,
    ) -> (Limbs, Limbs, Limbs, Limbs) {
        let a = add_limbs(x2, z2);
        let b = sub_limbs(x2, z2);
        let c = add_limbs(x3, z3);
        let d = sub_limbs(x3, z3);
        let [aa, bb, da, cb] = Fe4::pack_limbs(&[a, b, d, c])
            .mul(&Fe4::pack_limbs(&[a, b, a, b]))
            .unpack();

        let e = sub_limbs(&aa, &bb);
        let sum = add_limbs(&da, &cb);
        let diff = sub_limbs(&da, &cb);
        let e_term = add_limbs(&aa, &mul_small_limbs(&e, A24));

        let [x2, x3, diff_sq, z2] = Fe4::pack_limbs(&[aa, sum, diff, e])
            .mul(&Fe4::pack_limbs(&[bb, sum, diff, e_term]))
            .unpack();
        let [z3, _, _, _] = Fe4::pack_limbs(&[*x1, ZERO, ZERO, ZERO])
            .mul(&Fe4::pack_limbs(&[diff_sq, ZERO, ZERO, ZERO]))
            .unpack();
        (x2, z2, x3, z3)
    }
}

with_features! {
    /// Computes X416 with internal scalar clamping and modular point decoding.
    ///
    /// The resulting u-coordinate is canonical. Callers implementing key
    /// agreement should reject an all-zero output.
    pub fn x416(scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52] {
        let mut scalar = Zeroizing::new(*scalar);
        clamp(&mut scalar);
        ladder(&scalar, point)
    }
}

portable_only! {
    /// Multiplies the u-coordinate by the supplied integer without scalar clamping.
    pub fn ladder(scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52] {
        let x1 = decode_limbs(point);
        let mut x2 = ONE;
        let mut z2 = ZERO;
        let mut x3 = x1;
        let mut z3 = ONE;
        let mut swap = 0;

        let mut i = 416;
        while i != 0 {
            i -= 1;
            let bit = (scalar[i >> 3] >> (i & 7)) & 1;
            let choice = Choice::from(swap ^ bit);
            conditional_swap(&mut x2, &mut x3, choice);
            conditional_swap(&mut z2, &mut z3, choice);
            swap = bit;
            (x2, z2, x3, z3) = ladder_step(&x1, &x2, &z2, &x3, &z3);
        }

        let choice = Choice::from(swap);
        conditional_swap(&mut x2, &mut x3, choice);
        conditional_swap(&mut z2, &mut z3, choice);
        to_bytes(&mul_limbs(&x2, &invert_limbs(&z2)))
    }
}

with_features! {
    /// Computes X416 with the standard basepoint.
    pub fn x416_base(scalar: &[u8; 52]) -> [u8; 52] {
        let mut clamped = Zeroizing::new(*scalar);
        clamp(&mut clamped);
        EdwardsPoint::mul_base_bytes(&clamped).to_montgomery_u_bytes()
    }
}

with_features! {
    fn clamp_batch8(scalars: &[[u8; 52]; 8]) -> Zeroizing<[[u8; 52]; 8]> {
        let mut scalars = Zeroizing::new(*scalars);
        let mut lane = 0;
        while lane < 8 {
            clamp(&mut scalars[lane]);
            lane += 1;
        }
        scalars
    }
}

with_features! {
    /// Computes eight independent X416 operations in lockstep.
    ///
    /// Scalars are clamped independently and the resulting u-coordinates are
    /// canonical. Callers implementing key agreement should reject all-zero lanes.
    pub fn x416_batch8(scalars: &[[u8; 52]; 8], points: &[[u8; 52]; 8]) -> [[u8; 52]; 8] {
        let scalars = clamp_batch8(scalars);

        let x1 = Fe8::from_bytes_mod_p(points);
        let mut x2 = Fe8::ONE;
        let mut z2 = Fe8::ZERO;
        let mut x3 = x1;
        let mut z3 = Fe8::ONE;
        let mut swap = Vec8::ZERO;
        let mut i = 416;
        while i != 0 {
            i -= 1;
            let mut bits = [0; 8];
            let mut lane = 0;
            while lane < 8 {
                bits[lane] = u64::from((scalars[lane][i >> 3] >> (i & 7)) & 1);
                lane += 1;
            }
            let bits = Vec8::from_array(bits);
            let mask = Vec8::mask_from_bit(swap.xor(bits));
            Fe8::conditional_swap(&mut x2, &mut x3, mask);
            Fe8::conditional_swap(&mut z2, &mut z3, mask);
            swap = bits;

            let a = x2.add(&z2);
            let b = x2.sub(&z2);
            let aa = a.square();
            let bb = b.square();
            let e = aa.sub(&bb);
            let da = x3.sub(&z3).mul(&a);
            let cb = x3.add(&z3).mul(&b);
            x2 = aa.mul(&bb);
            x3 = da.add(&cb).square();
            z3 = x1.mul(&da.sub(&cb).square());
            z2 = e.mul(&aa.add(&e.mul_small(A24)));
        }

        let mask = Vec8::mask_from_bit(swap);
        x2 = Fe8::select(&x2, &x3, mask);
        z2 = Fe8::select(&z2, &z3, mask);
        x2.mul(&z2.invert()).to_bytes()
    }
}

with_features! {
    /// Computes eight X416 operations with the standard basepoint.
    pub fn x416_base_batch8(scalars: &[[u8; 52]; 8]) -> [[u8; 52]; 8] {
        let scalars = clamp_batch8(scalars);
        EdwardsPoint8::mul_base_batch8_bytes(&scalars).to_montgomery_u_bytes()
    }
}

avx512_only! {
    use super::simd::Vec4;
    include!("avx512/montgomery_ladder.rs");
}
