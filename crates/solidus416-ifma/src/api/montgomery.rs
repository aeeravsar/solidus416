//! Single-operation and eight-way batch X416 Montgomery ladders.

use subtle::Choice;

use crate::portable::{edwards, field};

macro_rules! entry_points {
    ($($(#[$doc:meta])* fn $name:ident($($arg:ident: $ty:ty),*) -> $out:ty;)*) => {
        $(
            $(#[$doc])*
            #[inline]
            pub fn $name($($arg: $ty),*) -> $out {
                dispatch!(
                    crate::portable::montgomery::$name($($arg),*),
                    crate::avx512::montgomery::$name($($arg),*)
                )
            }
        )*
    };
}

entry_points! {
    /// Multiplies a u-coordinate by a 52-byte little-endian integer without clamping.
    /// The input is decoded modulo the field prime and the output is canonical.
    fn ladder(scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52];

    /// Computes X416 with internal scalar clamping and modular point decoding.
    ///
    /// The output is canonical. Key agreement callers should reject an all-zero output.
    fn x416(scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52];

    /// Computes X416 with the standard basepoint.
    fn x416_base(scalar: &[u8; 52]) -> [u8; 52];

    /// Computes eight independent X416 operations in lockstep.
    ///
    /// Scalars are clamped independently and outputs are canonical.
    /// Key agreement callers should reject all-zero lanes.
    fn x416_batch8(scalars: &[[u8; 52]; 8], points: &[[u8; 52]; 8]) -> [[u8; 52]; 8];

    /// Computes eight X416 operations with the standard basepoint.
    fn x416_base_batch8(scalars: &[[u8; 52]; 8]) -> [[u8; 52]; 8];
}

mod elligator {
    macro_rules! with_features {
        ($($item:item)*) => { $($item)* };
    }
    include!("../elligator.rs");
}

/// Decodes a representative modulo the field prime to a canonical Montgomery u-coordinate.
pub fn ell2_decode_bytes(rep: &[u8; 52]) -> [u8; 52] {
    dispatch!(
        elligator::decode(rep),
        crate::avx512::elligator::decode(rep)
    )
}

/// Encodes a Montgomery u-coordinate modulo the field prime with the given v parity.
///
/// The caller must supply a u-coordinate on the Montgomery curve. If an even
/// representative does not exist, this returns zero bytes and a cleared flag.
pub fn ell2_encode_bytes(u: &[u8; 52], v_is_neg: Choice) -> ([u8; 52], Choice) {
    dispatch!(
        elligator::encode(u, v_is_neg),
        crate::avx512::elligator::encode(u, v_is_neg)
    )
}

/// Encodes the basepoint product in the torsion coset and signs specified by the low four tweak bits.
///
/// Supply a canonical little-endian scalar and set `infinity` exactly when it is zero.
/// An invalid input returns zero bytes and a cleared flag.
pub fn ell2_encode_stealth_bytes(k: &[u8; 52], infinity: Choice, tweak: u8) -> ([u8; 52], Choice) {
    dispatch!(
        elligator::encode_stealth(k, infinity, tweak),
        crate::avx512::elligator::encode_stealth(k, infinity, tweak)
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::array::from_fn;
    use subtle::ConstantTimeEq;

    #[test]
    fn elligator_matches_portable() {
        let zero = [0; 52];
        let mut one = zero;
        one[0] = 1;
        let mut p = [u8::MAX; 52];
        p[26] -= 1;
        let mut p_minus_one = p;
        p_minus_one[0] -= 1;
        let mut p_plus_one = [u8::MAX; 52];
        p_plus_one[..26].fill(0);
        let mut minus_a = p;
        minus_a[..3].copy_from_slice(&(0xff_ffffu32 - 179502).to_le_bytes()[..3]);

        let mut state = 0xbe2f_b051_6a29_a384u64;
        let mut sample = || {
            from_fn(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
        };

        for rep in [zero, one, p_minus_one, p, p_plus_one, [u8::MAX; 52]] {
            assert_eq!(ell2_decode_bytes(&rep), elligator::decode(&rep));
        }
        assert_eq!(ell2_decode_bytes(&p), ell2_decode_bytes(&zero));
        for rep in [one, p_minus_one, p_plus_one] {
            assert_eq!(ell2_decode_bytes(&rep), zero);
        }
        for input in [zero, p, minus_a] {
            for sign in [Choice::from(0), Choice::from(1)] {
                let (r, valid) = ell2_encode_bytes(&input, sign);
                assert_eq!((r, valid.unwrap_u8()), (zero, 0));
            }
        }
        for _ in 0..24 {
            let rep = sample();
            let decoded = ell2_decode_bytes(&rep);
            assert_eq!(decoded, elligator::decode(&rep));
            for u in [sample(), decoded] {
                for sign in [Choice::from(0), Choice::from(1)] {
                    let (r, valid) = ell2_encode_bytes(&u, sign);
                    let (expected, expected_valid) = elligator::encode(&u, sign);
                    assert_eq!(
                        (r, valid.unwrap_u8()),
                        (expected, expected_valid.unwrap_u8())
                    );
                }
            }
        }
        for k in core::iter::once(zero).chain((0..8).map(|_| {
            let mut k = sample();
            k[51] &= 0x1f;
            k
        })) {
            let infinity = k.ct_eq(&zero);
            for tweak in 0..16 {
                let (r, valid) = ell2_encode_stealth_bytes(&k, infinity, tweak);
                let (expected, expected_valid) = elligator::encode_stealth(&k, infinity, tweak);
                assert_eq!(
                    (r, valid.unwrap_u8()),
                    (expected, expected_valid.unwrap_u8())
                );
                if k == zero {
                    assert_eq!((r, valid.unwrap_u8()), (zero, 0));
                }
            }
        }
    }
}
