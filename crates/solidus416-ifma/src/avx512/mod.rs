// Override packed field operations without changing their extracted portable bodies.
// Target features must propagate through callers for LLVM to inline SIMD operations.
macro_rules! with_features {
    (#[inline] pub(crate) fn invert_limbs($limbs:ident: &Limbs) -> Limbs $portable:block) => {
        #[inline]
        pub(crate) fn invert_limbs($limbs: &Limbs) -> Limbs {
            super::safegcd::invert_limbs_safegcd($limbs)
        }
    };
    (#[inline] pub(crate) fn pack_limbs($lanes:ident: &[[u64; 8]; $width:literal]) -> Self $portable:block) => {
        #[inline]
        #[target_feature(enable = "avx512ifma,avx512vl")]
        pub(crate) fn pack_limbs($lanes: &[[u64; 8]; $width]) -> Self {
            Self::from_lanes($lanes)
        }
    };
    (#[doc = $doc:literal] #[inline] pub fn mul_small(&$this:ident, $k:ident: u32) -> Self {
        let $splat:ident = $vec:ident::splat(u64::from($input:ident));
        $($portable:tt)*
    }) => {
        #[doc = $doc]
        #[inline]
        #[target_feature(enable = "avx512ifma,avx512vl")]
        pub fn mul_small(&$this, $k: u32) -> Self {
            $this.mul_small_lanes($vec::splat(u64::from($k)))
        }
    };
    (#[inline(always)] fn carry_reduce_u64(mut $limbs:ident: [$vec:ident; 8]) -> Self $portable:block) => {
        #[inline]
        #[target_feature(enable = "avx512ifma,avx512vl")]
        fn carry_reduce_u64($limbs: [$vec; 8]) -> Self {
            Self(Self::reduce_parallel($limbs))
        }
    };
    (#[inline] pub(crate) fn conditional_swap($a:ident: &mut Self, $b:ident: &mut Self, $mask:ident: Vec8) $portable:block) => {
        #[inline]
        #[target_feature(enable = "avx512ifma,avx512vl")]
        pub(crate) fn conditional_swap($a: &mut Self, $b: &mut Self, $mask: Vec8) {
            Self::xor_mask_swap($a, $b, $mask);
        }
    };
    (#[doc = $doc:literal] #[inline(never)] pub fn square(&$this:ident) -> Self $body:block) => {
        #[doc = $doc]
        #[inline]
        #[target_feature(enable = "avx512ifma,avx512vl")]
        pub fn square(&$this) -> Self $body
    };
    (#[inline(always)] $item:item) => {
        #[inline]
        #[target_feature(enable = "avx512ifma,avx512vl")]
        $item
    };
    ($($item:item)*) => {
        $(
            #[target_feature(enable = "avx512ifma,avx512vl")]
            $item
        )*
    };
}

macro_rules! portable_only {
    ($($item:item)*) => {};
}

macro_rules! avx512_only {
    ($($item:item)*) => { $($item)* };
}

macro_rules! point8_doublings {
    ($point:ident, $window:ident, $($portable:tt)*) => {
        if $window != 103 {
            $point = $point.double_window();
        }
    };
}

pub(crate) mod decaf;
// Borrow packed values for byte conversion.
#[allow(clippy::wrong_self_convention)]
#[path = "../edwards.rs"]
pub(crate) mod edwards;
// Borrow packed values for byte conversion.
pub(crate) mod elligator;
#[allow(clippy::wrong_self_convention)]
#[path = "../field.rs"]
pub(crate) mod field;
#[path = "../montgomery.rs"]
pub(crate) mod montgomery;
mod safegcd;
mod simd;
