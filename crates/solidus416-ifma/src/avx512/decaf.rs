//! Decaf operations packed across AVX-512 field lanes.

use core::array::from_fn;
use subtle::Choice;

use crate::{EdwardsPoint, decaf::formulas};

use super::{
    edwards::EdwardsPoint as PackedPoint,
    field::{Fe4, Fe8, ONE},
};

with_features! {
    pub(crate) fn compress(point: &EdwardsPoint) -> [u8; 52] {
        let (x, _, z, t) = point.to_extended_limbs();
        formulas::compress!(Fe4, Fe4::splat(&x), Fe4::splat(&z), Fe4::splat(&t))[0]
    }

    pub(crate) fn compress_batch4(points: &[EdwardsPoint; 4]) -> [[u8; 52]; 4] {
        let coordinates = points.each_ref().map(EdwardsPoint::to_extended_limbs);
        formulas::compress!(
            Fe4,
            Fe4::pack_limbs(&coordinates.map(|(x, _, _, _)| x)),
            Fe4::pack_limbs(&coordinates.map(|(_, _, z, _)| z)),
            Fe4::pack_limbs(&coordinates.map(|(_, _, _, t)| t))
        )
    }

    pub(crate) fn decompress(bytes: &[u8; 52]) -> (EdwardsPoint, Choice) {
        let (x, y, t, valid) = formulas::decompress!(Fe4, &[*bytes, [0; 52], [0; 52], [0; 52]]);
        (EdwardsPoint::from_extended_limbs(x[0], y[0], ONE, t[0]), valid[0])
    }

    pub(crate) fn decompress_batch8(bytes: &[[u8; 52]; 8]) -> [(EdwardsPoint, Choice); 8] {
        let (x, y, t, valid) = formulas::decompress!(Fe8, bytes);
        from_fn(|lane| (EdwardsPoint::from_extended_limbs(x[lane], y[lane], ONE, t[lane]), valid[lane]))
    }

    pub(crate) fn from_uniform(bytes: &[u8; 104]) -> PackedPoint {
        let (first, second) = formulas::map_inputs(bytes);
        let (x, y, z, t) = formulas::map!(
            Fe4,
            Fe4::from_bytes_mod_p(&[first, second, [0; 52], [0; 52]])
        );
        let [first, second, _, _] = Fe4::transpose([x, y, z, t]).map(PackedPoint);
        first.add(&second)
    }
}
