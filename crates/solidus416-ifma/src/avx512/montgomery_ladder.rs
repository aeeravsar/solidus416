use super::field::{LastLaneMultiplier, invert_limbs};

const MIDDLE_LANES: Vec4 = Vec4::from_array([0, u64::MAX, u64::MAX, 0]);
const ODD_LANES: Vec4 = Vec4::from_array([0, u64::MAX, 0, u64::MAX]);
const LANE_0: Vec4 = Vec4::from_array([u64::MAX, 0, 0, 0]);
const LOW_HALF: Vec4 = Vec4::from_array([u64::MAX, u64::MAX, 0, 0]);

with_features! {
    #[inline]
    fn ladder_step(state: &Fe4, differential: &LastLaneMultiplier) -> Fe4 {
        let x = state.permute::<0xA0>(); // X2, X2, X3, X3
        let z = state.permute::<0xF5>(); // Z2, Z2, Z3, Z3
        let abdc = x.add_sub(&z, MIDDLE_LANES); // A, B, D, C
        let products = abdc.mul(&abdc.permute::<0x44>()); // AA, BB, DA, CB

        let swapped = products.permute::<0xB1>(); // BB, AA, CB, DA
        let sum_diff = swapped.add_sub(&products, ODD_LANES); // AA+BB, E, DA+CB, DA-CB
        let left = Fe4::select(&sum_diff, &products, LANE_0);
        let e_term = sum_diff.mul_small_lanes_add(Vec4::from_array([0, u64::from(A24), 0, 0]), &swapped);
        let right = Fe4::select(&left, &e_term, LOW_HALF);

        // Only the differential addition's Z-coordinate needs the input u.
        left.mul(&right).mul_last_lane(differential)
    }

    /// Multiplies the u-coordinate by the supplied integer without scalar clamping.
    pub fn ladder(scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52] {
        let x1 = decode_limbs(point);
        let mut state = Fe4::from_lanes(&[ONE, ZERO, x1, ONE]);
        let differential = LastLaneMultiplier::new(&x1);
        let mut swap = 0;

        for &byte in scalar.iter().rev() {
            for shift in (0..8).rev() {
                let bit = (byte >> shift) & 1;
                state = Fe4::select(&state, &state.permute::<0x4e>(), Vec4::broadcast_bit_mask(swap ^ bit));
                swap = bit;
                state = ladder_step(&state, &differential);
            }
        }

        state = Fe4::select(&state, &state.permute::<0x4e>(), Vec4::broadcast_bit_mask(swap));
        let inverse_z2 = Fe4::splat(&invert_limbs(&state.lane::<1>()));
        to_bytes(&state.mul(&inverse_z2).lane::<0>())
    }
}
