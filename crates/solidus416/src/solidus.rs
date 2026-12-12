//! The Solidus416 prime-order group uses Hamburg's Decaf quotient
//! `2E_d / E_d[2]` and the formulas from RFC 9496, Section 5.

use crate::edwards::{self, EdwardsRepresentative, PippengerAccumulator};
use crate::shake256::expand_message_xof;
use crate::{EdwardsPoint, FieldElement, MontgomeryPoint, Scalar};
use core::{
    fmt,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::Zeroize;

// The Edwards parameter d is -MINUS_D in the field.
const MINUS_D: u32 = 44875;
const ONE_MINUS_D: u32 = 1 + MINUS_D;
const ONE_MINUS_TWO_D: u32 = 1 + 2 * MINUS_D;
const SQRT_MINUS_D: FieldElement = FieldElement([
    0xf_cd0b_2cc0_6388,
    0x0_c6ed_c311_a069,
    0x4_be0e_ef56_51d6,
    0x8_8f37_0990_0189,
    0xe_903d_b77c_5923,
    0x2_b04a_58ab_d16c,
    0x4_6532_0b71_57e6,
    0xb_5c21_5b37_4ecd,
]);
const INVSQRT_MINUS_D: FieldElement = FieldElement([
    0xa_57a2_8ff8_aded,
    0x4_d527_fa77_0d71,
    0x6_c240_1f1e_742c,
    0xb_abde_a834_4f57,
    0x2_f9f6_3f0c_1004,
    0x3_59ea_9031_e2d3,
    0x5_4d1c_f842_492d,
    0x9_ddf0_676c_558b,
]);

pub(crate) const MSM_CHUNK_SIZE: usize = 64;

/// An element of the Solidus416 prime-order group.
#[derive(Clone, Copy)]
pub struct SolidusPoint(EdwardsPoint);

/// A 52-byte encoding of a Solidus416 element.
#[derive(Clone, Copy, Debug, Zeroize)]
pub struct CompressedSolidus(pub [u8; 52]);

impl SolidusPoint {
    /// The identity element.
    pub const IDENTITY: Self = Self(EdwardsPoint::IDENTITY);

    /// The canonical generator, given by the prime-order Solidus416 Edwards generator.
    pub const GENERATOR: Self = Self(EdwardsPoint::GENERATOR);

    /// Returns the canonical encoding of this element.
    pub fn compress(&self) -> CompressedSolidus {
        let (x, _, z, t) = dispatch_hardware!(hw::compress(self), self.0.to_extended());
        let u1 = (x + t) * (x - t);
        let radicand = (u1 * x.square()).mul_small(ONE_MINUS_D);
        let (_, invsqrt) = FieldElement::sqrt_ratio_m1(&FieldElement::ONE, &radicand);
        let ratio = (invsqrt * u1 * SQRT_MINUS_D).ct_abs();
        let u2 = INVSQRT_MINUS_D * ratio * z - t;
        let s = (invsqrt * x * u2).mul_small(ONE_MINUS_D).ct_abs();
        CompressedSolidus(s.to_bytes())
    }

    /// Maps this element to its Montgomery u-coordinate.
    ///
    /// The identity maps to the all-zero coordinate.
    pub fn to_montgomery(&self) -> MontgomeryPoint {
        let inv_x = self.0.x.invert();
        let u = (self.0.y * inv_x).square();
        MontgomeryPoint(u.to_bytes())
    }

    /// Derives a group element from 104 uniformly distributed bytes.
    pub fn from_uniform_bytes(bytes: &[u8; 104]) -> Self {
        let mut first = dispatch_hardware!(hw::from_uniform(bytes), [0; 52]);
        let mut second = [0; 52];
        let mut i = 0;
        while i < 52 {
            first[i] = bytes[i];
            second[i] = bytes[52 + i];
            i += 1;
        }
        let first = Self::map(&first);
        let second = Self::map(&second);
        Self::add(&first, &second)
    }

    /// Hashes a message to the group with SHAKE256 and a domain separation tag.
    ///
    /// The specification uses `b"Solidus416/hash-to-group"` as an example.
    /// Choose an application-specific domain separation tag.
    pub fn hash_to_group(msg: &[u8], dst: &[u8]) -> Self {
        let mut uniform = [0; 104];
        expand_message_xof(msg, dst, &mut uniform);
        Self::from_uniform_bytes(&uniform)
    }

    fn map(bytes: &[u8; 52]) -> Self {
        let t = FieldElement::from_bytes_mod_p(bytes);
        let r = -t.square();
        let r_plus_one = r + FieldElement::ONE;
        let r_minus_one = r - FieldElement::ONE;
        let u0 = -r_minus_one.mul_small(MINUS_D);
        let u1 = (u0 + FieldElement::ONE) * (u0 - r);
        let denominator = r_plus_one * u1;
        let (was_square, v) = FieldElement::sqrt_ratio_m1(
            &FieldElement::from_u64(u64::from(ONE_MINUS_TWO_D)),
            &denominator,
        );
        let tv = t * v;
        let v_prime = FieldElement::conditional_select(&tv, &v, was_square);
        let sgn = FieldElement::conditional_select(
            &FieldElement::MINUS_ONE,
            &FieldElement::ONE,
            was_square,
        );
        let s = v_prime * r_plus_one;
        let ss = s.square();
        let w0 = s.ct_abs().double();
        let w1 = ss + FieldElement::ONE;
        let w2 = ss - FieldElement::ONE;
        let w3 = (v_prime * s * r_minus_one).mul_small(ONE_MINUS_TWO_D) + sgn;
        Self(EdwardsPoint::from_extended(
            w0 * w3,
            w2 * w1,
            w1 * w3,
            w0 * w2,
        ))
    }

    /// Adds two group elements.
    pub fn add(&self, rhs: &Self) -> Self {
        Self(EdwardsPoint::add(&self.0, &rhs.0))
    }

    /// Subtracts another group element from this one.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(EdwardsPoint::sub(&self.0, &rhs.0))
    }

    /// Doubles this group element.
    pub fn double(&self) -> Self {
        Self(self.0.double())
    }

    /// Returns the additive inverse of this element.
    pub fn neg(&self) -> Self {
        Self(-self.0)
    }

    /// Multiplies this element by a scalar.
    pub fn mul_scalar(&self, scalar: &Scalar) -> Self {
        dispatch_hardware!(hw::mul(self, scalar), Self(self.0.mul_scalar(scalar)))
    }

    /// Multiplies the canonical generator by a scalar in constant time.
    pub fn mul_base(scalar: &Scalar) -> Self {
        Self(EdwardsPoint::mul_base(scalar))
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time.
    ///
    /// Use this only with public scalars and points.
    pub fn vartime_double_scalar_mul_basepoint(a: &Scalar, a_point: &Self, b: &Scalar) -> Self {
        dispatch_hardware!(hw::dbl_base(a, a_point, b));
        // Fall through to IFMA or portable Edwards dispatch.
        Self(Ep::vartime_double_scalar_mul_basepoint(a, &a_point.0, b))
    }

    /// Computes the sum of `[scalars[i]]points[i]` in variable time.
    ///
    /// Returns `None` for unequal slice lengths and the identity for empty
    /// slices. Use this only with public scalars and points.
    #[allow(clippy::manual_map)]
    pub fn vartime_multiscalar_mul(scalars: &[Scalar], points: &[Self]) -> Option<Self> {
        match dispatch_hardware!(hw::msm(scalars, points), ed_msm(scalars, points)) {
            Some(point) => Some(Self(point)),
            None => None,
        }
    }

    pub(crate) fn vartime_multiscalar_mul_from<T: MsmTerms>(
        terms: &mut T,
        term_count: usize,
    ) -> Result<Self, T::Error> {
        // Fixed chunks bound stack usage and consume each term once.
        let mut scalars = [Scalar::ZERO; MSM_CHUNK_SIZE];
        let mut points = [Self::IDENTITY; MSM_CHUNK_SIZE];
        let len = Self::fill_msm_chunk(terms, &mut scalars, &mut points)?;
        if term_count > MSM_CHUNK_SIZE {
            return Self::vartime_multiscalar_mul_chunks(terms, &mut scalars, &mut points);
        }
        Ok(Self(dispatch_hardware!(
            hw::msm_eq(&scalars[..len], &points[..len]),
            ed_msm_eq(&scalars[..len], &points[..len])
        )))
    }

    // Keep the accumulator out of the small-batch stack frame.
    #[inline(never)]
    fn vartime_multiscalar_mul_chunks<T: MsmTerms>(
        terms: &mut T,
        scalars: &mut [Scalar; MSM_CHUNK_SIZE],
        points: &mut [Self; MSM_CHUNK_SIZE],
    ) -> Result<Self, T::Error> {
        dispatch_hardware!(hw::msm_chunks(terms, scalars, points));
        let mut accumulator = PippengerAccumulator::new();
        let mut len = MSM_CHUNK_SIZE;
        while len != 0 {
            accumulator.add_chunk(&scalars[..len], &points[..len]);
            if len < MSM_CHUNK_SIZE {
                break;
            }
            len = Self::fill_msm_chunk(terms, scalars, points)?;
        }
        Ok(Self(accumulator.finish()))
    }

    fn fill_msm_chunk<T: MsmTerms>(
        terms: &mut T,
        scalars: &mut [Scalar; MSM_CHUNK_SIZE],
        points: &mut [Self; MSM_CHUNK_SIZE],
    ) -> Result<usize, T::Error> {
        let mut len = 0;
        while len < MSM_CHUNK_SIZE {
            let Some((scalar, point)) = terms.next_term()? else {
                break;
            };
            scalars[len] = scalar;
            points[len] = point;
            len += 1;
        }
        Ok(len)
    }
}

pub(crate) trait MsmTerms {
    type Error;

    fn next_term(&mut self) -> Result<Option<(Scalar, SolidusPoint)>, Self::Error>;
}

impl EdwardsRepresentative for SolidusPoint {
    fn as_edwards(&self) -> &EdwardsPoint {
        &self.0
    }
}

impl CompressedSolidus {
    /// Copies a 52-byte encoding from a slice. Use `decompress` to validate it.
    pub fn from_slice(bytes: &[u8]) -> Option<Self> {
        Some(Self(<[u8; 52]>::try_from(bytes).ok()?))
    }

    /// Borrows the encoded bytes.
    pub const fn as_bytes(&self) -> &[u8; 52] {
        &self.0
    }

    /// Returns the encoded bytes.
    pub const fn to_bytes(&self) -> [u8; 52] {
        self.0
    }

    /// Decodes a canonical Solidus416 encoding.
    pub fn decompress(&self) -> CtOption<SolidusPoint> {
        let s = dispatch_hardware!(hw::decompress(self), Fe::from_bytes_canonical(&self.0));
        let canonical = s.is_some();
        let s = s.unwrap_or(FieldElement::ZERO);
        let ss = s.square();
        let u1 = FieldElement::ONE + ss;
        let u1_squared = u1.square();
        let u2 = u1_squared + ss.mul_small(4 * MINUS_D);
        let (was_square, invsqrt) =
            FieldElement::sqrt_ratio_m1(&FieldElement::ONE, &(u2 * u1_squared));
        let u3 = (s.double() * invsqrt * u1 * SQRT_MINUS_D).ct_abs();
        let x = u3 * invsqrt * u2 * INVSQRT_MINUS_D;
        let y = (FieldElement::ONE - ss) * invsqrt * u1;
        let t = x * y;
        let point = SolidusPoint(EdwardsPoint::from_extended(x, y, FieldElement::ONE, t));
        let valid = canonical & !s.is_negative() & was_square;
        CtOption::new(
            SolidusPoint::conditional_select(&SolidusPoint::IDENTITY, &point, valid),
            valid,
        )
    }
}

impl ConstantTimeEq for CompressedSolidus {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl PartialEq for CompressedSolidus {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for CompressedSolidus {}

impl ConditionallySelectable for CompressedSolidus {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut bytes = [0; 52];
        let mut i = 0;
        while i < 52 {
            bytes[i] = u8::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(bytes)
    }
}

impl fmt::Debug for SolidusPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SolidusPoint(..)")
    }
}

impl Zeroize for SolidusPoint {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl ConditionallySelectable for SolidusPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self(EdwardsPoint::conditional_select(&a.0, &b.0, choice))
    }
}

impl ConstantTimeEq for SolidusPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        (self.0.x * other.0.y).ct_eq(&(self.0.y * other.0.x))
    }
}

impl PartialEq for SolidusPoint {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for SolidusPoint {}

impl Default for SolidusPoint {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl Neg for &SolidusPoint {
    type Output = SolidusPoint;

    fn neg(self) -> Self::Output {
        SolidusPoint::neg(self)
    }
}

impl Neg for SolidusPoint {
    type Output = Self;

    fn neg(self) -> Self::Output {
        SolidusPoint::neg(&self)
    }
}

macro_rules! impl_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident, $rhs:ty, $operation:path) => {
        impl $trait<&$rhs> for &SolidusPoint {
            type Output = SolidusPoint;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                $operation(self, rhs)
            }
        }

        impl $trait<$rhs> for SolidusPoint {
            type Output = Self;

            fn $method(self, rhs: $rhs) -> Self::Output {
                $operation(&self, &rhs)
            }
        }

        impl $trait<&$rhs> for SolidusPoint {
            type Output = Self;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                $operation(&self, rhs)
            }
        }

        impl $trait<$rhs> for &SolidusPoint {
            type Output = SolidusPoint;

            fn $method(self, rhs: $rhs) -> Self::Output {
                $operation(self, &rhs)
            }
        }

        impl $assign_trait<$rhs> for SolidusPoint {
            fn $assign_method(&mut self, rhs: $rhs) {
                *self = $operation(self, &rhs);
            }
        }

        impl $assign_trait<&$rhs> for SolidusPoint {
            fn $assign_method(&mut self, rhs: &$rhs) {
                *self = $operation(self, rhs);
            }
        }
    };
}

impl_binop!(
    Add,
    add,
    AddAssign,
    add_assign,
    SolidusPoint,
    SolidusPoint::add
);
impl_binop!(
    Sub,
    sub,
    SubAssign,
    sub_assign,
    SolidusPoint,
    SolidusPoint::sub
);
impl_binop!(
    Mul,
    mul,
    MulAssign,
    mul_assign,
    Scalar,
    SolidusPoint::mul_scalar
);

#[cfg(feature = "ifma")]
impl SolidusPoint {
    #[inline(never)]
    fn ifma_msm_chunks<T: MsmTerms>(
        terms: &mut T,
        scalars: &mut [Scalar; MSM_CHUNK_SIZE],
        points: &mut [Self; MSM_CHUNK_SIZE],
    ) -> Result<Self, T::Error> {
        let mut accumulator = solidus416_ifma::SolidusPippengerAccumulator::new();
        let mut chunk = edwards::ifma::MsmChunk::<MSM_CHUNK_SIZE>::new();
        let mut len = MSM_CHUNK_SIZE;
        while len != 0 {
            let (scalar_bytes, ifma_points) = chunk.load(&scalars[..len], &points[..len]);
            accumulator.add_chunk_bytes(scalar_bytes, ifma_points);
            if len < MSM_CHUNK_SIZE {
                break;
            }
            len = Self::fill_msm_chunk(terms, scalars, points)?;
        }
        Ok(Self(edwards::ifma::from_ifma(accumulator.finish())))
    }
}

impl core::hash::Hash for CompressedSolidus {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl AsRef<[u8]> for CompressedSolidus {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

use EdwardsPoint as Ep;
use FieldElement as Fe;
use edwards::dispatch_hardware;
use edwards::vartime_multiscalar_mul as ed_msm;
use edwards::vartime_multiscalar_mul_equal as ed_msm_eq;

#[cfg(any(feature = "ifma", feature = "asm"))]
mod hw {
    use super::*;

    pub(super) fn compress(point: &SolidusPoint) -> Option<CompressedSolidus> {
        // Single-element Decaf compression is dominated by a serial invsqrt chain,
        // where scalar BMI2+ADX+AVX2 assembly outperforms 4-lane IFMA.
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(CompressedSolidus(
                backend.solidus_compress_bytes(&point.to_asm()),
            ));
        }
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(point.compress_ifma());
        }
        let _ = point;
        None
    }

    pub(super) fn from_uniform(bytes: &[u8; 104]) -> Option<SolidusPoint> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(SolidusPoint::from_uniform_ifma(bytes));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(SolidusPoint(edwards::asm::from_asm(
                backend.solidus_from_uniform_bytes(bytes),
            )));
        }
        let _ = bytes;
        None
    }

    pub(super) fn decompress(bytes: &CompressedSolidus) -> Option<CtOption<SolidusPoint>> {
        // Single-element Decaf decompression is dominated by a serial invsqrt chain.
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(bytes.decompress_asm(backend));
        }
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(bytes.decompress_ifma());
        }
        let _ = bytes;
        None
    }

    pub(super) fn mul(point: &SolidusPoint, scalar: &Scalar) -> Option<SolidusPoint> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return None;
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            let bytes = zeroize::Zeroizing::new(scalar.to_bytes());
            return Some(SolidusPoint(edwards::asm::from_asm(
                backend.solidus_mul_scalar_bytes(&point.to_asm(), &bytes),
            )));
        }
        let _ = (point, scalar);
        None
    }

    pub(super) fn dbl_base(a: &Scalar, a_point: &SolidusPoint, b: &Scalar) -> Option<SolidusPoint> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(SolidusPoint(
                edwards::ifma::solidus_double_scalar_mul_basepoint(a, a_point, b),
            ));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(SolidusPoint(edwards::asm::from_asm(
                backend.solidus_vartime_double_scalar_mul_basepoint_bytes(
                    &a.to_bytes(),
                    &a_point.to_asm(),
                    &b.to_bytes(),
                ),
            )));
        }
        let _ = (a, a_point, b);
        None
    }

    pub(super) fn msm(scalars: &[Scalar], points: &[SolidusPoint]) -> Option<Option<SolidusPoint>> {
        if scalars.len() != points.len() {
            return Some(None);
        }
        msm_solidus(scalars, points).map(Some)
    }

    pub(super) fn msm_eq<E>(
        scalars: &[Scalar],
        points: &[SolidusPoint],
    ) -> Option<Result<SolidusPoint, E>> {
        msm_solidus(scalars, points).map(Ok)
    }

    fn msm_solidus(scalars: &[Scalar], points: &[SolidusPoint]) -> Option<SolidusPoint> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(SolidusPoint(edwards::ifma::solidus_multiscalar_mul(
                scalars, points,
            )));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(SolidusPoint::asm_vartime_multiscalar_mul(
                backend, scalars, points,
            ));
        }
        let _ = (scalars, points);
        None
    }

    pub(super) fn msm_chunks<T: MsmTerms>(
        terms: &mut T,
        scalars: &mut [Scalar; MSM_CHUNK_SIZE],
        points: &mut [SolidusPoint; MSM_CHUNK_SIZE],
    ) -> Option<Result<SolidusPoint, T::Error>> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(SolidusPoint::ifma_msm_chunks(terms, scalars, points));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(SolidusPoint::asm_msm_chunks(
                backend, terms, scalars, points,
            ));
        }
        let _ = (terms, scalars, points);
        None
    }
}

#[cfg(feature = "ifma")]
impl SolidusPoint {
    pub(crate) fn to_ifma(self) -> solidus416_ifma::EdwardsPoint {
        edwards::ifma::to_ifma(&self.0)
    }

    fn compress_ifma(&self) -> CompressedSolidus {
        CompressedSolidus(solidus416_ifma::solidus_compress_bytes(&self.to_ifma()))
    }

    fn from_uniform_ifma(bytes: &[u8; 104]) -> Self {
        Self(edwards::ifma::from_ifma(
            solidus416_ifma::solidus_from_uniform_bytes(bytes),
        ))
    }
}

#[cfg(feature = "ifma")]
impl CompressedSolidus {
    fn decompress_ifma(&self) -> CtOption<SolidusPoint> {
        let (point, valid) = solidus416_ifma::solidus_decompress_bytes(&self.0);
        CtOption::new(SolidusPoint(edwards::ifma::from_ifma(point)), valid)
    }

    pub(crate) fn decompress_batch8(bytes: &[[u8; 52]; 8]) -> [(SolidusPoint, Choice); 8] {
        solidus416_ifma::solidus_decompress_batch8_bytes(bytes)
            .map(|(point, valid)| (SolidusPoint(edwards::ifma::from_ifma(point)), valid))
    }
}

#[cfg(feature = "asm")]
impl SolidusPoint {
    pub(crate) fn to_asm(self) -> solidus416_asm::EdwardsPoint {
        edwards::asm::to_asm(&self.0)
    }

    fn asm_vartime_multiscalar_mul(
        backend: solidus416_asm::AsmBackend,
        scalars: &[Scalar],
        points: &[Self],
    ) -> Self {
        let mut chunk = edwards::asm::MsmChunk::new();
        if scalars.len() <= MSM_CHUNK_SIZE {
            let (scalar_bytes, asm_points) = chunk.load(scalars, points);
            return Self(edwards::asm::from_asm(
                backend
                    .solidus_vartime_multiscalar_mul_bytes(scalar_bytes, asm_points)
                    .unwrap_or(solidus416_asm::EdwardsPoint::IDENTITY),
            ));
        }
        let mut accumulator = backend.solidus_pippenger_new();
        for (scalars, points) in scalars
            .chunks(MSM_CHUNK_SIZE)
            .zip(points.chunks(MSM_CHUNK_SIZE))
        {
            let (scalar_bytes, asm_points) = chunk.load(scalars, points);
            backend.solidus_pippenger_add_chunk(&mut accumulator, scalar_bytes, asm_points);
        }
        Self(edwards::asm::from_asm(
            backend.solidus_pippenger_finish(&accumulator),
        ))
    }

    fn asm_msm_chunks<T: MsmTerms>(
        backend: solidus416_asm::AsmBackend,
        terms: &mut T,
        scalars: &mut [Scalar; MSM_CHUNK_SIZE],
        points: &mut [Self; MSM_CHUNK_SIZE],
    ) -> Result<Self, T::Error> {
        let mut accumulator = backend.solidus_pippenger_new();
        let mut chunk = edwards::asm::MsmChunk::new();
        let mut len = MSM_CHUNK_SIZE;
        while len != 0 {
            let (scalar_bytes, asm_points) = chunk.load(&scalars[..len], &points[..len]);
            backend.solidus_pippenger_add_chunk(&mut accumulator, scalar_bytes, asm_points);
            if len < MSM_CHUNK_SIZE {
                break;
            }
            len = Self::fill_msm_chunk(terms, scalars, points)?;
        }
        Ok(Self(edwards::asm::from_asm(
            backend.solidus_pippenger_finish(&accumulator),
        )))
    }
}

#[cfg(feature = "asm")]
impl CompressedSolidus {
    fn decompress_asm(&self, backend: solidus416_asm::AsmBackend) -> CtOption<SolidusPoint> {
        let (point, valid) = backend.solidus_decompress_bytes(&self.0);
        CtOption::new(SolidusPoint(edwards::asm::from_asm(point)), valid)
    }
}

#[cfg(all(test, feature = "ifma"))]
mod ifma_decaf_tests {
    use super::*;
    use core::array::from_fn;

    fn scalar_compress(point: &SolidusPoint) -> [u8; 52] {
        let (x, _, z, t) = point.0.to_extended();
        let u1 = (x + t) * (x - t);
        let w = (u1 * x.square()).mul_small(ONE_MINUS_D);
        let (_, v) = FieldElement::sqrt_ratio_m1(&FieldElement::ONE, &w);
        let ratio = (v * u1 * SQRT_MINUS_D).ct_abs();
        let u2 = INVSQRT_MINUS_D * ratio * z - t;
        (v * x * u2).mul_small(ONE_MINUS_D).ct_abs().to_bytes()
    }

    fn scalar_valid(bytes: &[u8; 52]) -> Choice {
        let s = FieldElement::from_bytes_canonical(bytes);
        let canonical = s.is_some();
        let s = s.unwrap_or(FieldElement::ZERO);
        let ss = s.square();
        let u1_squared = (FieldElement::ONE + ss).square();
        let u2 = u1_squared + ss.mul_small(4 * MINUS_D);
        let (square, _) = FieldElement::sqrt_ratio_m1(&FieldElement::ONE, &(u2 * u1_squared));
        canonical & !s.is_negative() & square
    }

    #[test]
    fn batch_decaf_matches_scalar_maps_and_encoding_checks() {
        let mut state = 0x2914_4418_3bb9_2ea9u64;
        let mut random_bytes = || {
            from_fn::<_, 52, _>(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
        };
        let mut modulus = [255; 52];
        modulus[26] = 254;
        let mut modulus_minus_one = modulus;
        modulus_minus_one[0] -= 1;
        let mut modulus_plus_one = [255; 52];
        modulus_plus_one[..26].fill(0);
        let mut odd = [0; 52];
        odd[0] = 1;

        for round in 0..4 {
            let pairs = [
                [[0; 52], modulus],
                [modulus_minus_one, modulus_plus_one],
                [random_bytes(), random_bytes()],
                [random_bytes(), random_bytes()],
            ];
            let expected = pairs
                .map(|[a, b]| scalar_compress(&SolidusPoint::map(&a).add(&SolidusPoint::map(&b))));
            let points = pairs.map(|[a, b]| {
                let mut uniform = [0; 104];
                uniform[..52].copy_from_slice(&a);
                uniform[52..].copy_from_slice(&b);
                let point = SolidusPoint::from_uniform_bytes(&uniform);
                assert_eq!(point.compress().0, scalar_compress(&point));
                point
            });
            assert_eq!(points.map(|point| point.compress().0), expected);
            assert_eq!(
                solidus416_ifma::solidus_compress_batch4_bytes(
                    &points.map(|point| point.to_ifma())
                ),
                expected
            );

            let mut random = random_bytes();
            random[0] &= 254;
            let mut bytes = [
                expected[2],
                expected[3],
                [0; 52],
                odd,
                modulus_minus_one,
                modulus,
                modulus_plus_one,
                random,
            ];
            bytes.rotate_left(round);
            let batch = CompressedSolidus::decompress_batch8(&bytes);
            for (bytes, (point, valid)) in bytes.into_iter().zip(batch) {
                let expected = scalar_valid(&bytes).unwrap_u8();
                assert_eq!(valid.unwrap_u8(), expected);
                let (single, valid) = solidus416_ifma::solidus_decompress_bytes(&bytes);
                assert_eq!(valid.unwrap_u8(), expected);
                let single = SolidusPoint(edwards::ifma::from_ifma(single));
                if expected == 1 {
                    assert_eq!(scalar_compress(&point), bytes);
                    assert_eq!(single, point);
                } else {
                    assert_eq!(point, SolidusPoint::IDENTITY);
                    assert_eq!(single, SolidusPoint::IDENTITY);
                }
            }
        }
    }
}
