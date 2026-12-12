//! Safe dispatch for Decaf encodings and hash-to-group maps.

use core::array::from_fn;
use subtle::{Choice, ConstantTimeEq};

#[cfg(target_arch = "x86_64")]
use crate::avx512::decaf as avx512;
use crate::{
    EdwardsPoint,
    portable::field::{Fe4, Limbs, ONE, select_limbs},
};

#[path = "../decaf.rs"]
pub(crate) mod formulas;

/// Compresses an extended Edwards representative to its canonical Solidus416 encoding.
///
/// The input must lie in the even Edwards subgroup `2 * E_d`, which contains
/// the prime-order subgroup. Points of order four outside `2 * E_d` have no
/// valid Decaf encoding.
pub fn solidus_compress_bytes(point: &EdwardsPoint) -> [u8; 52] {
    dispatch!(
        compress_portable([
            point,
            &EdwardsPoint::IDENTITY,
            &EdwardsPoint::IDENTITY,
            &EdwardsPoint::IDENTITY
        ])[0],
        avx512::compress(point)
    )
}

/// Compresses four extended Edwards representatives in lane order.
///
/// Every input must lie in the even Edwards subgroup `2 * E_d`, which contains
/// the prime-order subgroup. Points of order four outside `2 * E_d` have no
/// valid Decaf encoding.
///
/// Pad a shorter batch with identity points and discard the corresponding outputs.
pub fn solidus_compress_batch4_bytes(points: &[EdwardsPoint; 4]) -> [[u8; 52]; 4] {
    dispatch!(
        compress_portable(points.each_ref()),
        avx512::compress_batch4(points)
    )
}

/// Decodes a canonical Solidus416 encoding and returns its validity.
///
/// Invalid encodings return the identity with a cleared validity flag.
pub fn solidus_decompress_bytes(bytes: &[u8; 52]) -> (EdwardsPoint, Choice) {
    dispatch!(
        decompress_portable(&[*bytes, [0; 52], [0; 52], [0; 52]])[0],
        avx512::decompress(bytes)
    )
}

/// Decodes eight Solidus416 encodings in lane order.
///
/// Invalid encodings return the identity with a cleared validity flag. Pad a
/// shorter batch with zero encodings and discard the corresponding outputs.
pub fn solidus_decompress_batch8_bytes(bytes: &[[u8; 52]; 8]) -> [(EdwardsPoint, Choice); 8] {
    dispatch!(
        {
            let (first, second) = bytes.split_at(4);
            let first = decompress_portable(first.try_into().unwrap());
            let second = decompress_portable(second.try_into().unwrap());
            from_fn(|lane| {
                if lane < 4 {
                    first[lane]
                } else {
                    second[lane - 4]
                }
            })
        },
        avx512::decompress_batch8(bytes)
    )
}

/// Derives a Solidus416 point from two uniformly distributed 52-byte field inputs.
pub fn solidus_from_uniform_bytes(bytes: &[u8; 104]) -> EdwardsPoint {
    dispatch!(
        {
            let (first, second) = formulas::map_inputs(bytes);
            let (x, y, z, t) = formulas::map!(
                Fe4,
                Fe4::from_bytes_mod_p(&[first, second, [0; 52], [0; 52]])
            );
            let (x, y, z, t) = (x.unpack(), y.unpack(), z.unpack(), t.unpack());
            let point =
                |lane: usize| EdwardsPoint::from_extended_limbs(x[lane], y[lane], z[lane], t[lane]);
            point(0).add(&point(1))
        },
        EdwardsPoint::from_avx(avx512::from_uniform(bytes))
    )
}

fn compress_portable(points: [&EdwardsPoint; 4]) -> [[u8; 52]; 4] {
    let coordinates = points.map(EdwardsPoint::to_extended_limbs);
    formulas::compress!(
        Fe4,
        Fe4::pack_limbs(&coordinates.map(|(x, _, _, _)| x)),
        Fe4::pack_limbs(&coordinates.map(|(_, _, z, _)| z)),
        Fe4::pack_limbs(&coordinates.map(|(_, _, _, t)| t))
    )
}

fn decompress_portable(bytes: &[[u8; 52]; 4]) -> [(EdwardsPoint, Choice); 4] {
    let (x, y, t, valid) = formulas::decompress!(Fe4, bytes);
    from_fn(|lane| {
        (
            EdwardsPoint::from_extended_limbs(x[lane], y[lane], ONE, t[lane]),
            valid[lane],
        )
    })
}

// Packed field helpers for Decaf and Elligator-2 outside the extracted backend.
pub(crate) trait DecafField {
    fn splat(limbs: &Limbs) -> Self;
    fn conditional_select(a: &Self, b: &Self, choices: [Choice; 4]) -> Self;
    fn sqrt_ratio_m1(u: &Self, v: &Self) -> ([Choice; 4], Self)
    where
        Self: Sized;
    fn abs(&self) -> Self;
}

impl DecafField for Fe4 {
    fn splat(limbs: &Limbs) -> Self {
        Self::pack_limbs(&[*limbs; 4])
    }

    fn conditional_select(a: &Self, b: &Self, choices: [Choice; 4]) -> Self {
        let (a, b) = (a.unpack(), b.unpack());
        Self::pack_limbs(&from_fn(|lane| {
            select_limbs(&a[lane], &b[lane], choices[lane])
        }))
    }

    fn sqrt_ratio_m1(u: &Self, v: &Self) -> ([Choice; 4], Self) {
        let r = u.mul(&u.mul(v).pow_p_minus_3_div_4());
        let check = v.mul(&r.square()).to_bytes();
        let (u, v) = (u.to_bytes(), v.to_bytes());
        let square = from_fn(|lane| check[lane].ct_eq(&u[lane]) & !v[lane].ct_eq(&[0; 52]));
        (square, r.abs())
    }

    fn abs(&self) -> Self {
        let sign = self.to_bytes().map(|bytes| Choice::from(bytes[0] & 1));
        Self::conditional_select(self, &self.neg(), sign)
    }
}
