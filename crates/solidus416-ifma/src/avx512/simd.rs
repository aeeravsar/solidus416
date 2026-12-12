//! AVX-512 IFMA lane primitives.
#![allow(unsafe_code)]

use core::{
    arch::{asm, x86_64::*},
    mem::transmute,
};

macro_rules! primitive {
    ($op:ident($($arg:ident),*) => $intrinsic:expr) => {
        with_features! {
            #[inline]
            pub(crate) fn $op(self, $($arg: Self),*) -> Self {
                Self(($intrinsic)(self.0, $($arg.0),*))
            }
        }
    };
}

macro_rules! lanes {
    ($(#[$attr:meta])* $name:ident, $n:literal, $repr:ty, $add:ident, $sub:ident, $and:ident,
     $or:ident, $xor:ident, $shr:ident, $lo:ident, $hi:ident, $permute:ident, $ternary:ident) => {
        #[derive(Clone, Copy)]
        #[repr(transparent)]
        pub(crate) struct $name($repr);

        $(#[$attr])*
        impl $name {
            pub(crate) const ZERO: Self = Self::splat(0);

            #[inline(always)]
            pub(crate) const fn splat(x: u64) -> Self {
                Self::from_array([x; $n])
            }

            #[inline(always)]
            pub(crate) const fn from_array(x: [u64; $n]) -> Self {
                // SAFETY: Both representations have the same lane layout and bit validity.
                Self(unsafe { transmute::<[u64; $n], $repr>(x) })
            }

            with_features! {
                #[inline]
                pub(crate) fn to_array(self) -> [u64; $n] {
                    // SAFETY: Both representations have the same lane layout and bit validity.
                    unsafe { transmute::<$repr, [u64; $n]>(self.0) }
                }
            }

            primitive!(add(b) => $add);
            primitive!(sub(b) => $sub);
            primitive!(and(b) => $and);
            primitive!(or(b) => $or);
            primitive!(xor(b) => $xor);
            primitive!(shr52() => $shr::<52>);
            primitive!(shr63() => $shr::<63>);
            primitive!(madd52lo(a, b) => $lo);
            primitive!(madd52hi(a, b) => $hi);

            with_features! {
                #[inline]
                pub(crate) fn select(a: Self, b: Self, mask: Self) -> Self {
                    Self($ternary::<0xCA>(mask.0, b.0, a.0))
                }

                #[inline]
                pub(crate) fn mask_from_bit(bit: Self) -> Self {
                    Self::ZERO.sub(bit)
                }

                #[inline]
                pub(crate) fn permute<const IMM: i32>(self) -> Self {
                    Self($permute::<IMM>(self.0))
                }
            }
        }
    };
}

#[rustfmt::skip]
lanes!(Vec4, 4, __m256i, _mm256_add_epi64, _mm256_sub_epi64,
       _mm256_and_si256, _mm256_or_si256, _mm256_xor_si256, _mm256_srli_epi64,
       _mm256_madd52lo_epu64, _mm256_madd52hi_epu64, _mm256_permutex_epi64,
       _mm256_ternarylogic_epi64);
#[rustfmt::skip]
lanes!(Vec8, 8, __m512i, _mm512_add_epi64, _mm512_sub_epi64,
       _mm512_and_si512, _mm512_or_si512, _mm512_xor_si512, _mm512_srli_epi64,
       _mm512_madd52lo_epu64, _mm512_madd52hi_epu64, _mm512_permutex_epi64,
       _mm512_ternarylogic_epi64);

impl Vec4 {
    #[inline(always)]
    pub(crate) fn broadcast_bit_mask(bit: u8) -> Self {
        let mut mask = u64::from(bit).wrapping_neg();
        // Keep the full-width mask opaque in a register so LLVM cannot turn
        // bitwise selection into a load predicated on the secret bit.
        // SAFETY: The empty assembly preserves its input register.
        unsafe {
            asm!("/* {mask} */", mask = inout(reg) mask, options(pure, nomem, nostack, preserves_flags));
        }
        Self::splat(mask)
    }

    with_features! {
        #[inline]
        pub(crate) fn select_lanes(a: Self, b: Self, mask: u8) -> Self {
            Self(_mm256_mask_blend_epi64(mask, a.0, b.0))
        }

        #[inline]
        pub(crate) fn replace_last<const IMM: i32>(self, slice: Self) -> Self {
            Self(_mm256_mask_permutex_epi64::<IMM>(self.0, 0b1000, slice.0))
        }

        #[inline]
        pub(crate) fn join(self, hi: Self) -> Vec8 {
            Vec8(_mm512_inserti64x4::<1>(_mm512_castsi256_si512(self.0), hi.0))
        }
    }
}

impl Vec8 {
    with_features! {
        #[inline]
        pub(crate) fn rotate<const IMM: i32>(self) -> Self {
            Self(_mm512_alignr_epi64::<IMM>(self.0, self.0))
        }

        #[inline]
        pub(crate) fn mask(self, mask: u8) -> Self {
            Self(_mm512_maskz_mov_epi64(mask, self.0))
        }

        #[inline]
        pub(crate) fn gt_mask(self, rhs: Self) -> u8 {
            _mm512_cmpgt_epu64_mask(self.0, rhs.0)
        }

        #[inline]
        pub(crate) fn eq_mask(self, rhs: Self) -> u8 {
            _mm512_cmpeq_epi64_mask(self.0, rhs.0)
        }

        #[inline]
        pub(crate) fn low(self) -> Vec4 {
            Vec4(_mm512_castsi512_si256(self.0))
        }

        #[inline]
        pub(crate) fn high(self) -> Vec4 {
            Vec4(_mm512_extracti64x4_epi64::<1>(self.0))
        }
    }
}

impl Vec4 {
    with_features! {
        #[inline]
        pub(crate) fn transpose([a, b, c, d]: [Self; 4]) -> [Self; 4] {
            let ab_even = _mm256_unpacklo_epi64(a.0, b.0);
            let ab_odd = _mm256_unpackhi_epi64(a.0, b.0);
            let cd_even = _mm256_unpacklo_epi64(c.0, d.0);
            let cd_odd = _mm256_unpackhi_epi64(c.0, d.0);
            [
                Self(_mm256_permute2x128_si256::<0x20>(ab_even, cd_even)),
                Self(_mm256_permute2x128_si256::<0x20>(ab_odd, cd_odd)),
                Self(_mm256_permute2x128_si256::<0x31>(ab_even, cd_even)),
                Self(_mm256_permute2x128_si256::<0x31>(ab_odd, cd_odd)),
            ]
        }
    }
}
