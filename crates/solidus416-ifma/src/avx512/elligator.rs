// Reuse the shared Elligator formulas except for the stealth conversion.
macro_rules! with_features {
    () => {};
    (pub(crate) fn encode_stealth($($args:tt)*) -> ([u8; 52], Choice) $portable:block $($rest:tt)*) => {
        with_features! { $($rest)* }
    };
    ($item:item $($rest:tt)*) => {
        #[target_feature(enable = "avx512ifma,avx512vl")]
        $item
        with_features! { $($rest)* }
    };
}

include!("../elligator.rs");

use super::field::invert_limbs;

#[target_feature(enable = "avx512ifma,avx512vl")]
pub(crate) fn encode_stealth(k: &[u8; 52], infinity: Choice, tweak: u8) -> ([u8; 52], Choice) {
    let point = EdwardsPoint::mul_base_bytes(k);
    let coordinates = point_coordinates(&point);
    let squares = coordinates.square();
    let sum_of_squares = squares.add(&squares.permute::<0xb1>()).permute::<0>();
    let times_y = coordinates.mul(&coordinates.permute::<0x55>());
    let xy = times_y.permute::<0>();

    // Share one inversion across XY and X²+Y². The generator's subgroup
    // has Y != 0. At X = 0 both the shared inverse and all four ratios are zero.
    let product = sum_of_squares.mul(&xy);
    let inverse = Fe4::splat(&invert_limbs(&product.lane::<0>()));
    let numerator = Fe4::select_lanes(&squares.permute::<0x01>(), &times_y.permute::<0xaa>(), 2);
    let cofactor = Fe4::select_lanes(&sum_of_squares, &xy, 8);
    let ratios = numerator.mul(&cofactor.mul(&inverse));
    // Ratios are [Y/X, Z/X, X/Y, X²/(X²+Y²)].
    let [y_over_x, _, _, inv_u_plus_one] = ratios.unpack();
    let [u, zz, inv_u, _] = ratios.square().unpack();
    let v = Fe4::pack_limbs(&[y_over_x, ZERO, ZERO, ZERO]).mul(
        &Fe4::pack_limbs(&[zz, ZERO, ZERO, ZERO])
            .double()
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
    (
        to_bytes(&select_limbs(&ZERO, &signed.unpack()[0], valid)),
        valid,
    )
}
