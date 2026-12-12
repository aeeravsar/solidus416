#![no_std]
#![deny(unsafe_code)]
#![warn(missing_docs)]
// Instantiate the same arithmetic modules with two different SIMD leaf modules.
#![allow(clippy::duplicate_mod)]

//! Field and curve arithmetic for Solidus416, including eight-way batches.
//!
//! On x86-64, enable the `std` feature for runtime detection of AVX-512 IFMA
//! and VL. With default features, both must be enabled as compile-time target
//! features to select the AVX-512 backend. Other builds use portable lanes.

#[cfg(any(feature = "std", test))]
extern crate std;

// The extracted backend keeps its original implementations and source locations.
macro_rules! portable_only {
    ($($item:item)*) => { $($item)* };
}

macro_rules! avx512_only {
    ($($item:item)*) => {};
}

macro_rules! point8_doublings {
    ($point:ident, $window:ident, $($portable:tt)*) => { $($portable)* };
}

#[cfg(target_arch = "x86_64")]
macro_rules! dispatch {
    ($portable:expr, $hardware:expr) => {
        if crate::has_hardware_ifma() {
            // SAFETY: Detection checks the CPU features and the enabled OS state.
            #[allow(unsafe_code)]
            unsafe {
                $hardware
            }
        } else {
            $portable
        }
    };
}

#[cfg(not(target_arch = "x86_64"))]
macro_rules! dispatch {
    ($portable:expr, $hardware:expr) => {
        $portable
    };
}

// Each pair has the same C layout. Packed vectors have the same lane order
// and bit validity as their array representation.
macro_rules! backend_layout {
    ($portable:ty, $hardware:ty) => {
        #[cfg(target_arch = "x86_64")]
        const _LAYOUT_MATCH: () = {
            assert!(core::mem::size_of::<$portable>() == core::mem::size_of::<$hardware>());
            assert!(core::mem::align_of::<$portable>() == core::mem::align_of::<$hardware>());
        };

        #[cfg(target_arch = "x86_64")]
        #[allow(unsafe_code)]
        #[inline]
        fn as_avx(&self) -> &$hardware {
            let () = Self::_LAYOUT_MATCH;
            // SAFETY: These two representations have the same layout, alignment, and validity.
            unsafe { core::mem::transmute::<&$portable, &$hardware>(&self.0) }
        }

        #[cfg(target_arch = "x86_64")]
        #[allow(unsafe_code)]
        #[inline]
        fn from_avx(value: $hardware) -> Self {
            let () = Self::_LAYOUT_MATCH;
            // SAFETY: These two representations have the same layout, alignment, and validity.
            Self(unsafe { core::mem::transmute::<$hardware, $portable>(value) })
        }
    };
}

#[cfg(target_arch = "x86_64")]
pub(crate) mod avx512;
mod basepoint_table;
mod detect;
pub(crate) mod portable;

#[path = "api/decaf.rs"]
mod decaf;
#[path = "api/edwards.rs"]
pub mod edwards;
#[path = "api/field.rs"]
pub mod field;
#[path = "api/montgomery.rs"]
pub mod montgomery;

pub use decaf::{
    solidus_compress_batch4_bytes, solidus_compress_bytes, solidus_decompress_batch8_bytes,
    solidus_decompress_bytes, solidus_from_uniform_bytes,
};
pub use detect::has_hardware_ifma;
pub use edwards::{
    EdwardsPoint, EdwardsPoint8, SolidusPippengerAccumulator, mul_base_batch8_bytes,
    mul_scalar_batch8_bytes, solidus_vartime_double_scalar_mul_basepoint_bytes,
    solidus_vartime_multiscalar_mul_bytes,
};
pub use field::{Fe4, Fe8};
pub use montgomery::{
    ell2_decode_bytes, ell2_encode_bytes, ell2_encode_stealth_bytes, x416, x416_base,
    x416_base_batch8, x416_batch8,
};

/// The little-endian encoding of the X416 basepoint's u-coordinate, `2`.
pub const X416_BASEPOINT_BYTES: [u8; 52] = {
    let mut bytes = [0; 52];
    bytes[0] = 2;
    bytes
};

#[cfg(all(test, target_arch = "x86_64"))]
pub(crate) fn require_test_ifma() -> bool {
    let available = has_hardware_ifma();
    if std::env::var_os("SOLIDUS416_REQUIRE_IFMA").is_some() {
        assert!(available);
    }
    available
}

#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    use super::*;
    use core::array::from_fn;

    #[test]
    fn hardware_matches_portable() {
        if !require_test_ifma() {
            return;
        }

        let scalars = from_fn(|lane| from_fn(|i| ((lane * 43 + i * 113) & 255) as u8));
        let points = from_fn(|lane| from_fn(|i| ((lane * 23 + i * 73) & 255) as u8));
        assert_eq!(
            x416(&scalars[0], &points[0]),
            portable::montgomery::x416(&scalars[0], &points[0])
        );
        assert_eq!(
            x416_batch8(&scalars, &points),
            portable::montgomery::x416_batch8(&scalars, &points)
        );
        assert_eq!(
            x416_base_batch8(&scalars),
            portable::montgomery::x416_base_batch8(&scalars)
        );

        let canonical = scalars.map(|mut bytes| {
            bytes[51] &= 0x1f;
            bytes
        });
        let reference = portable::edwards::EdwardsPoint8::mul_base_batch8_bytes(&scalars);
        let hardware = EdwardsPoint8::mul_base_batch8_bytes(&scalars);
        assert_eq!(
            hardware.unpack().map(|p| p.to_affine_bytes()),
            reference.unpack().map(|p| p.to_affine_bytes())
        );
        assert_eq!(
            hardware
                .mul_scalar_batch8_bytes(&canonical)
                .unpack()
                .map(|p| p.to_affine_bytes()),
            reference
                .mul_scalar_batch8_bytes(&canonical)
                .unpack()
                .map(|p| p.to_affine_bytes())
        );
    }

    #[test]
    fn resident_ladder_matches_portable() {
        if !require_test_ifma() {
            return;
        }

        let mut p = [u8::MAX; 52];
        p[26] -= 1;
        let mut p_minus_one = p;
        p_minus_one[0] -= 1;
        let mut p_plus_one = [0; 52];
        p_plus_one[26..].fill(u8::MAX);
        let mut state = 0x248a_c9b8_01f8_0f8du64;
        let mut sample = || {
            from_fn(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
        };
        let cases = [
            ([0; 52], X416_BASEPOINT_BYTES),
            ([u8::MAX; 52], [0; 52]),
            ([u8::MAX; 52], p_minus_one),
            ([u8::MAX; 52], p),
            ([u8::MAX; 52], p_plus_one),
            ([u8::MAX; 52], [u8::MAX; 52]),
            (sample(), sample()),
            (sample(), sample()),
            (sample(), sample()),
        ];
        for (scalar, point) in cases {
            assert_eq!(
                montgomery::ladder(&scalar, &point),
                portable::montgomery::ladder(&scalar, &point)
            );
            assert_eq!(
                x416(&scalar, &point),
                portable::montgomery::x416(&scalar, &point)
            );
            assert_eq!(x416_base(&scalar), portable::montgomery::x416_base(&scalar));
        }
    }
}
