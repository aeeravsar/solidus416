//! Hardware and operating system support for AVX-512 IFMA.

/// Returns whether AVX-512 IFMA and VL can be used in this process.
#[inline]
pub fn has_hardware_ifma() -> bool {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512ifma",
        target_feature = "avx512vl"
    ))]
    {
        true
    }
    #[cfg(all(
        target_arch = "x86_64",
        not(all(target_feature = "avx512ifma", target_feature = "avx512vl")),
        feature = "std"
    ))]
    {
        std::is_x86_feature_detected!("avx512ifma") && std::is_x86_feature_detected!("avx512vl")
    }
    #[cfg(not(any(
        all(
            target_arch = "x86_64",
            target_feature = "avx512ifma",
            target_feature = "avx512vl"
        ),
        all(target_arch = "x86_64", feature = "std")
    )))]
    {
        false
    }
}
