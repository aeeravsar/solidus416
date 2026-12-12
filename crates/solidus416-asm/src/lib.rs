#![no_std]
#![deny(unsafe_code)]
#![warn(missing_docs)]

//! x86-64 BMI2+ADX+AVX2 scalar assembly field and curve arithmetic for Solidus416.
//!
//! Acquire an [`AsmBackend`] capability token via [`AsmBackend::detect`]. On
//! x86-64 targets with 64-bit pointers, enable the `std` feature for runtime
//! detection of BMI2, ADX, and AVX2. Without `std`, `bmi2`, `adx`, and `avx2`
//! must be enabled as compile-time target features. [`AsmBackend::detect`]
//! returns `None` on all other targets and on unsupported CPUs.

#[cfg(any(feature = "std", test))]
extern crate std;

#[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
pub(crate) mod basepoint_table;
#[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
pub(crate) mod decaf;
#[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
pub(crate) mod edwards;
#[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
pub(crate) mod field;
#[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
pub(crate) mod montgomery;

use subtle::Choice;

/// Eight little-endian radix-2^52 field limbs.
pub type Limbs = [u64; 8];

/// The little-endian encoding of the X416 basepoint's u-coordinate, `2`.
pub const X416_BASEPOINT_BYTES: [u8; 52] = {
    let mut bytes = [0; 52];
    bytes[0] = 2;
    bytes
};

const MASK: u64 = (1u64 << 52) - 1;

/// An extended Solidus416 point stored as four radix-2^52 coordinate limb arrays.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct EdwardsPoint {
    pub(crate) x: Limbs,
    pub(crate) y: Limbs,
    pub(crate) z: Limbs,
    pub(crate) t: Limbs,
}

impl EdwardsPoint {
    /// The Solidus416 identity `(0, 1)`.
    pub const IDENTITY: Self = Self {
        x: [0; 8],
        y: [1, 0, 0, 0, 0, 0, 0, 0],
        z: [1, 0, 0, 0, 0, 0, 0, 0],
        t: [0; 8],
    };

    /// Constructs a point from extended radix-2^52 coordinates (each masked to 52 bits).
    ///
    /// The caller supplies coordinates on the curve satisfying `X * Y = Z * T`.
    #[inline]
    pub fn from_extended_limbs(x: Limbs, y: Limbs, z: Limbs, t: Limbs) -> Self {
        Self {
            x: x.map(|l| l & MASK),
            y: y.map(|l| l & MASK),
            z: z.map(|l| l & MASK),
            t: t.map(|l| l & MASK),
        }
    }

    /// Returns `(X, Y, Z, T)` as extended radix-2^52 coordinates.
    #[inline]
    pub const fn to_extended_limbs(&self) -> (Limbs, Limbs, Limbs, Limbs) {
        (self.x, self.y, self.z, self.t)
    }
}

/// Chunked variable-time Pippenger accumulator for general cofactor-4 Edwards points.
pub struct PippengerAccumulator {
    #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
    pub(crate) inner: edwards::PippengerState,
}

/// Chunked variable-time Pippenger accumulator for prime-order Solidus416 points.
pub struct SolidusPippengerAccumulator {
    #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
    pub(crate) inner: edwards::SolidusPippengerState,
}

/// Returns whether the current CPU supports the x86-64 BMI2+ADX+AVX2 assembly backend.
#[inline]
pub fn has_hardware_asm() -> bool {
    #[cfg(all(
        target_arch = "x86_64",
        target_pointer_width = "64",
        target_feature = "bmi2",
        target_feature = "adx",
        target_feature = "avx2"
    ))]
    {
        true
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_pointer_width = "64",
        not(all(
            target_feature = "bmi2",
            target_feature = "adx",
            target_feature = "avx2"
        )),
        feature = "std"
    ))]
    {
        std::arch::is_x86_feature_detected!("bmi2")
            && std::arch::is_x86_feature_detected!("adx")
            && std::arch::is_x86_feature_detected!("avx2")
    }
    #[cfg(not(any(
        all(
            target_arch = "x86_64",
            target_pointer_width = "64",
            target_feature = "bmi2",
            target_feature = "adx",
            target_feature = "avx2"
        ),
        all(target_arch = "x86_64", target_pointer_width = "64", feature = "std")
    )))]
    {
        false
    }
}

/// Safe, unforgeable capability token proving the current CPU supports BMI2, ADX, and AVX2.
#[derive(Clone, Copy)]
pub struct AsmBackend {
    _private: (),
}

impl AsmBackend {
    /// Detects BMI2, ADX, and AVX2 support and returns a backend token if available.
    #[inline]
    pub fn detect() -> Option<Self> {
        if has_hardware_asm() {
            Some(Self { _private: () })
        } else {
            None
        }
    }

    /// Multiplies two field elements represented as radix-2^52 limbs.
    #[inline]
    pub fn field_mul_limbs(&self, a: &Limbs, b: &Limbs) -> Limbs {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            field::mul_limbs_asm(a, b)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (a, b);
            unreachable!()
        }
    }

    /// Squares a field element represented as radix-2^52 limbs.
    #[inline]
    pub fn field_square_limbs(&self, a: &Limbs) -> Limbs {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            field::square_limbs_asm(a)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = a;
            unreachable!()
        }
    }

    /// Multiplies a field element by a 16-bit unsigned constant.
    #[inline]
    pub fn field_mul_small_limbs(&self, a: &Limbs, c: u16) -> Limbs {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            field::mul_small_limbs_asm(a, c)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (a, c);
            unreachable!()
        }
    }

    /// Inverts a field element represented as radix-2^52 limbs (mapping zero to zero).
    #[inline]
    pub fn field_invert_limbs(&self, a: &Limbs) -> Limbs {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            field::invert_limbs_asm(a)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = a;
            unreachable!()
        }
    }

    /// Multiplies a u-coordinate by a raw 52-byte little-endian integer without clamping.
    #[inline]
    pub fn ladder(&self, scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52] {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            montgomery::ladder(scalar, point)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (scalar, point);
            unreachable!()
        }
    }

    /// Computes X416 with internal scalar clamping and modular point decoding.
    #[inline]
    pub fn x416(&self, scalar: &[u8; 52], point: &[u8; 52]) -> [u8; 52] {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            montgomery::x416(scalar, point)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (scalar, point);
            unreachable!()
        }
    }

    /// Computes X416 with the standard basepoint.
    #[inline]
    pub fn x416_base(&self, scalar: &[u8; 52]) -> [u8; 52] {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            montgomery::x416_base(scalar)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = scalar;
            unreachable!()
        }
    }

    /// Decodes an Elligator-2 representative modulo `p` to a canonical Montgomery u-coordinate.
    #[inline]
    pub fn ell2_decode_bytes(&self, rep: &[u8; 52]) -> [u8; 52] {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            montgomery::ell2_decode_bytes(rep)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = rep;
            unreachable!()
        }
    }

    /// Encodes a Montgomery u-coordinate with the given v parity.
    ///
    /// The caller must supply a u-coordinate on the Montgomery curve. If an even
    /// representative does not exist, this returns zero bytes and a cleared flag.
    #[inline]
    pub fn ell2_encode_bytes(&self, u: &[u8; 52], v_is_neg: Choice) -> ([u8; 52], Choice) {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            montgomery::ell2_encode_bytes(u, v_is_neg)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (u, v_is_neg);
            unreachable!()
        }
    }

    /// Encodes `[k]B` in the torsion coset and signs specified by the low four tweak bits.
    #[inline]
    pub fn ell2_encode_stealth_bytes(
        &self,
        k: &[u8; 52],
        infinity: Choice,
        tweak: u8,
    ) -> ([u8; 52], Choice) {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            montgomery::ell2_encode_stealth_bytes(k, infinity, tweak)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (k, infinity, tweak);
            unreachable!()
        }
    }

    /// Multiplies the generator by an arbitrary 52-byte little-endian scalar.
    #[inline]
    pub fn mul_base_bytes(&self, scalar: &[u8; 52]) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::mul_base_bytes(scalar)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = scalar;
            unreachable!()
        }
    }

    /// Multiplies an extended point by a canonical little-endian scalar (`k < n < 2^414`).
    #[inline]
    pub fn mul_scalar_bytes(&self, point: &EdwardsPoint, scalar: &[u8; 52]) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::mul_scalar_bytes(point, scalar)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (point, scalar);
            unreachable!()
        }
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time.
    #[inline]
    pub fn vartime_double_scalar_mul_basepoint_bytes(
        &self,
        a: &[u8; 52],
        a_point: &EdwardsPoint,
        b: &[u8; 52],
    ) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::vartime_double_scalar_mul_basepoint_bytes(a, a_point, b)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (a, a_point, b);
            unreachable!()
        }
    }

    /// Computes `[a]p + [b]q` in variable time.
    #[inline]
    pub fn vartime_double_scalar_mul_bytes(
        &self,
        a: &[u8; 52],
        p: &EdwardsPoint,
        b: &[u8; 52],
        q: &EdwardsPoint,
    ) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::vartime_double_scalar_mul_bytes(a, p, b, q)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (a, p, b, q);
            unreachable!()
        }
    }

    /// Computes `sum_i [scalars[i]]points[i]` in variable time.
    #[inline]
    pub fn vartime_multiscalar_mul_bytes(
        &self,
        scalars: &[[u8; 52]],
        points: &[EdwardsPoint],
    ) -> Option<EdwardsPoint> {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::vartime_multiscalar_mul_bytes(scalars, points)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (scalars, points);
            unreachable!()
        }
    }

    /// Creates a new chunked Pippenger accumulator.
    #[inline]
    pub fn pippenger_new(&self) -> PippengerAccumulator {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        {
            PippengerAccumulator {
                inner: edwards::PippengerState::new(),
            }
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            unreachable!()
        }
    }

    /// Accumulates a chunk of `(scalar, point)` terms into a Pippenger accumulator.
    ///
    /// Panics if the slices have different lengths.
    #[inline]
    pub fn pippenger_add_chunk(
        &self,
        acc: &mut PippengerAccumulator,
        scalars: &[[u8; 52]],
        points: &[EdwardsPoint],
    ) {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            acc.inner.add_chunk_bytes(scalars, points);
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (acc, scalars, points);
            unreachable!()
        }
    }

    /// Finishes a chunked Pippenger accumulator and returns the combined sum.
    #[inline]
    pub fn pippenger_finish(&self, acc: &PippengerAccumulator) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            acc.inner.finish()
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = acc;
            unreachable!()
        }
    }

    /// Multiplies a prime-order / Decaf Solidus416 point by a 52-byte scalar via
    /// the 4-isogenous twisted curve `E_{-1, -44876}` (clears 4-torsion).
    #[inline]
    pub fn solidus_mul_scalar_bytes(
        &self,
        point: &EdwardsPoint,
        scalar: &[u8; 52],
    ) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::solidus_mul_scalar_bytes(point, scalar)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (point, scalar);
            unreachable!()
        }
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time for prime-order Solidus416 points.
    #[inline]
    pub fn solidus_vartime_double_scalar_mul_basepoint_bytes(
        &self,
        a: &[u8; 52],
        a_point: &EdwardsPoint,
        b: &[u8; 52],
    ) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::solidus_vartime_double_scalar_mul_basepoint_bytes(a, a_point, b)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (a, a_point, b);
            unreachable!()
        }
    }

    /// Computes `sum_i [scalars[i]]points[i]` in variable time for prime-order Solidus416 points.
    #[inline]
    pub fn solidus_vartime_multiscalar_mul_bytes(
        &self,
        scalars: &[[u8; 52]],
        points: &[EdwardsPoint],
    ) -> Option<EdwardsPoint> {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            edwards::solidus_vartime_multiscalar_mul_bytes(scalars, points)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (scalars, points);
            unreachable!()
        }
    }

    /// Creates a new chunked Pippenger accumulator for prime-order Solidus416 points.
    #[inline]
    pub fn solidus_pippenger_new(&self) -> SolidusPippengerAccumulator {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        {
            SolidusPippengerAccumulator {
                inner: edwards::SolidusPippengerState::new(),
            }
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            unreachable!()
        }
    }

    /// Accumulates a chunk of `(scalar, point)` terms into a prime-order Pippenger accumulator.
    ///
    /// Panics if the slices have different lengths.
    #[inline]
    pub fn solidus_pippenger_add_chunk(
        &self,
        acc: &mut SolidusPippengerAccumulator,
        scalars: &[[u8; 52]],
        points: &[EdwardsPoint],
    ) {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            acc.inner.add_chunk_bytes(scalars, points);
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = (acc, scalars, points);
            unreachable!()
        }
    }

    /// Finishes a prime-order chunked Pippenger accumulator and returns the combined sum.
    #[inline]
    pub fn solidus_pippenger_finish(&self, acc: &SolidusPippengerAccumulator) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            acc.inner.finish()
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = acc;
            unreachable!()
        }
    }

    /// Compresses an extended Edwards representative to its canonical Solidus416 encoding.
    ///
    /// The input must lie in the even Edwards subgroup `2 * E_d`, which contains
    /// the prime-order subgroup. Points of order four outside `2 * E_d` have no
    /// valid Decaf encoding.
    #[inline]
    pub fn solidus_compress_bytes(&self, point: &EdwardsPoint) -> [u8; 52] {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            decaf::compress(point)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = point;
            unreachable!()
        }
    }

    /// Decodes a canonical Solidus416 encoding and returns its validity.
    #[inline]
    pub fn solidus_decompress_bytes(&self, bytes: &[u8; 52]) -> (EdwardsPoint, Choice) {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            decaf::decompress(bytes)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = bytes;
            unreachable!()
        }
    }

    /// Derives a Solidus416 point from two uniformly distributed 52-byte field inputs.
    #[inline]
    pub fn solidus_from_uniform_bytes(&self, bytes: &[u8; 104]) -> EdwardsPoint {
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "64"))]
        // SAFETY: `AsmBackend` is only constructed when BMI2, ADX, and AVX2 are supported.
        #[allow(unsafe_code)]
        unsafe {
            decaf::from_uniform(bytes)
        }
        #[cfg(not(all(target_arch = "x86_64", target_pointer_width = "64")))]
        {
            let _ = bytes;
            unreachable!()
        }
    }
}

#[cfg(all(test, target_arch = "x86_64", target_pointer_width = "64"))]
pub(crate) fn require_test_asm() -> Option<AsmBackend> {
    let backend = AsmBackend::detect();
    if std::env::var_os("SOLIDUS416_REQUIRE_ASM").is_some() {
        assert!(has_hardware_asm());
        assert!(backend.is_some());
    }
    backend
}
