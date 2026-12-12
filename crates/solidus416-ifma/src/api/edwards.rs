//! Complete extended Solidus416 arithmetic for single points and batches of eight.

use subtle::CtOption;

#[cfg(target_arch = "x86_64")]
use crate::avx512::edwards as avx512;
use crate::basepoint_table::{GENERATOR_T, GENERATOR_X, GENERATOR_Y};
use crate::portable::{
    edwards as portable,
    field::{Limbs, MASK, ONE},
};

/// A point on `x² + y² = 1 - 44875 x² y²` with affine coordinates `(X/Z, Y/Z)`.
///
/// The extended coordinate `T` satisfies `X * Y = Z * T`.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct EdwardsPoint(portable::EdwardsPoint);

impl EdwardsPoint {
    /// The Solidus416 identity `(0, 1)`.
    pub const IDENTITY: Self = Self(portable::EdwardsPoint::IDENTITY);

    #[cfg(target_arch = "x86_64")]
    pub(crate) fn as_avx(&self) -> avx512::EdwardsPoint {
        let (x, y, z, t) = self.to_extended_limbs();
        avx512::EdwardsPoint::from_extended_limbs(x, y, z, t)
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512ifma,avx512vl")]
    pub(crate) fn from_avx(value: avx512::EdwardsPoint) -> Self {
        let (x, y, z, t) = value.to_extended_limbs();
        Self(portable::EdwardsPoint { x, y, z, t })
    }

    /// The prime-order generator whose Montgomery image has `u = 2`.
    pub const GENERATOR: Self = Self(portable::EdwardsPoint {
        x: GENERATOR_X,
        y: GENERATOR_Y,
        z: ONE,
        t: GENERATOR_T,
    });

    /// Constructs a point from extended radix-2^52 coordinates.
    ///
    /// Each digit is masked to 52 bits. The caller must supply coordinates
    /// satisfying the curve equation and the extended-coordinate relation.
    pub fn from_extended_limbs(x: Limbs, y: Limbs, z: Limbs, t: Limbs) -> Self {
        Self(portable::EdwardsPoint {
            x: x.map(|limb| limb & MASK),
            y: y.map(|limb| limb & MASK),
            z: z.map(|limb| limb & MASK),
            t: t.map(|limb| limb & MASK),
        })
    }

    /// Returns `(X, Y, Z, T)` as extended radix-2^52 coordinates.
    pub const fn to_extended_limbs(&self) -> (Limbs, Limbs, Limbs, Limbs) {
        (self.0.x, self.0.y, self.0.z, self.0.t)
    }

    /// Decodes affine coordinates modulo the field prime and checks the curve equation.
    pub fn from_affine_bytes(x: &[u8; 52], y: &[u8; 52]) -> CtOption<Self> {
        let (point, valid) = dispatch!(
            {
                let (point, valid) = portable::EdwardsPoint::from_affine_bytes(x, y);
                (Self(point), valid)
            },
            {
                let (point, valid) = avx512::EdwardsPoint::from_affine_bytes(x, y);
                (Self::from_avx(point), valid)
            }
        );
        CtOption::new(point, valid)
    }

    /// Returns the canonical little-endian encodings of the affine coordinates.
    pub fn to_affine_bytes(&self) -> ([u8; 52], [u8; 52]) {
        dispatch!(self.0.to_affine_bytes(), self.as_avx().to_affine_bytes())
    }

    /// Doubles this point.
    pub fn double(&self) -> Self {
        dispatch!(
            Self(self.0.double()),
            Self::from_avx(self.as_avx().double())
        )
    }

    /// Adds two points.
    pub fn add(&self, rhs: &Self) -> Self {
        dispatch!(
            Self(self.0.add(&rhs.0)),
            Self::from_avx(self.as_avx().add(&rhs.as_avx()))
        )
    }

    /// Adds an affine point decoded modulo the field prime if it satisfies the curve equation.
    pub fn add_affine_bytes(&self, x: &[u8; 52], y: &[u8; 52]) -> CtOption<Self> {
        let (point, valid) = dispatch!(
            {
                let (point, valid) = self.0.add_affine_bytes(x, y);
                (Self(point), valid)
            },
            {
                let (point, valid) = self.as_avx().add_affine_bytes(x, y);
                (Self::from_avx(point), valid)
            }
        );
        CtOption::new(point, valid)
    }

    /// Multiplies the generator by an arbitrary 52-byte little-endian scalar.
    pub fn mul_base_bytes(scalar: &[u8; 52]) -> Self {
        dispatch!(
            Self(portable::EdwardsPoint::mul_base_bytes(scalar)),
            Self::from_avx(avx512::EdwardsPoint::mul_base_bytes(scalar))
        )
    }

    /// Multiplies this point by a canonical little-endian scalar (`k < n < 2^414`).
    pub fn mul_scalar_bytes(&self, scalar: &[u8; 52]) -> Self {
        dispatch!(
            Self(self.0.mul_scalar_bytes(scalar)),
            Self::from_avx(self.as_avx().mul_scalar_bytes(scalar))
        )
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time.
    ///
    /// Use this with public points and canonical little-endian scalars (`k < n < 2^414`).
    pub fn vartime_double_scalar_mul_basepoint_bytes(
        a: &[u8; 52],
        a_point: &Self,
        b: &[u8; 52],
    ) -> Self {
        dispatch!(
            Self(
                portable::EdwardsPoint::vartime_double_scalar_mul_basepoint_bytes(a, &a_point.0, b)
            ),
            Self::from_avx(
                avx512::EdwardsPoint::vartime_double_scalar_mul_basepoint_bytes(
                    a,
                    &a_point.as_avx(),
                    b,
                )
            )
        )
    }

    /// Computes the sum of `[scalars[i]]points[i]` in variable time.
    ///
    /// Returns `None` for unequal slice lengths and the identity for empty slices.
    /// Use this with public points and canonical little-endian scalars (`k < n < 2^414`).
    pub fn vartime_multiscalar_mul_bytes(scalars: &[[u8; 52]], points: &[Self]) -> Option<Self> {
        dispatch!(
            portable::EdwardsPoint::vartime_multiscalar_mul_bytes(scalars, points).map(Self),
            vartime_multiscalar_mul_avx(scalars, points).map(|point| Self::from_avx(point))
        )
    }
}

impl portable::EdwardsRepresentative for EdwardsPoint {
    #[inline]
    fn as_edwards(&self) -> &portable::EdwardsPoint {
        &self.0
    }
}

// Convert a public chunk only once before running its signed windows.
#[cfg(target_arch = "x86_64")]
const PACKED_CHUNK_SIZE: usize = 64;

#[cfg(target_arch = "x86_64")]
fn pack_chunk<'a>(
    points: &[EdwardsPoint],
    buffer: &'a mut [avx512::EdwardsPoint; PACKED_CHUNK_SIZE],
) -> &'a [avx512::EdwardsPoint] {
    for (out, point) in buffer.iter_mut().zip(points) {
        *out = point.as_avx();
    }
    &buffer[..points.len()]
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512ifma,avx512vl")]
fn vartime_multiscalar_mul_avx(
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
) -> Option<avx512::EdwardsPoint> {
    if scalars.len() != points.len() {
        return None;
    }
    let mut buffer = [avx512::EdwardsPoint::IDENTITY; PACKED_CHUNK_SIZE];
    if points.len() <= PACKED_CHUNK_SIZE {
        return avx512::EdwardsPoint::vartime_multiscalar_mul_bytes(
            scalars,
            pack_chunk(points, &mut buffer),
        );
    }
    let mut acc = avx512::PippengerAccumulator::new();
    add_chunks_avx(&mut acc, scalars, points);
    Some(acc.finish())
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512ifma,avx512vl")]
fn add_chunks_avx(
    acc: &mut avx512::PippengerAccumulator,
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
) {
    let mut buffer = [avx512::EdwardsPoint::IDENTITY; PACKED_CHUNK_SIZE];
    for (scalars, points) in scalars
        .chunks(PACKED_CHUNK_SIZE)
        .zip(points.chunks(PACKED_CHUNK_SIZE))
    {
        acc.add_chunk_bytes(scalars, pack_chunk(points, &mut buffer));
    }
}

enum PippengerBackend {
    Portable(portable::PippengerAccumulator),
    #[cfg(target_arch = "x86_64")]
    Avx512(avx512::PippengerAccumulator),
}

/// A heap-free accumulator for variable-time multiscalar multiplication over chunks.
pub struct PippengerAccumulator(PippengerBackend);

impl PippengerAccumulator {
    /// Starts with an empty sum.
    pub fn new() -> Self {
        #[cfg(target_arch = "x86_64")]
        if crate::has_hardware_ifma() {
            return Self(PippengerBackend::Avx512(avx512::PippengerAccumulator::new()));
        }
        Self(PippengerBackend::Portable(
            portable::PippengerAccumulator::new(),
        ))
    }

    /// Accumulates a chunk of public points and canonical little-endian scalars (`k < n < 2^414`).
    ///
    /// # Panics
    ///
    /// Panics if the slice lengths differ.
    pub fn add_chunk_bytes(&mut self, scalars: &[[u8; 52]], points: &[EdwardsPoint]) {
        assert_eq!(scalars.len(), points.len());
        match &mut self.0 {
            PippengerBackend::Portable(acc) => acc.add_chunk_bytes(scalars, points),
            #[cfg(target_arch = "x86_64")]
            PippengerBackend::Avx512(acc) => dispatch!(
                unreachable!("IFMA is detected before creating the accumulator"),
                add_chunks_avx(acc, scalars, points)
            ),
        }
    }

    /// Returns the sum of the products from all chunks.
    pub fn finish(self) -> EdwardsPoint {
        match self.0 {
            PippengerBackend::Portable(acc) => EdwardsPoint(acc.finish()),
            #[cfg(target_arch = "x86_64")]
            PippengerBackend::Avx512(acc) => dispatch!(
                unreachable!("IFMA is detected before creating the accumulator"),
                EdwardsPoint::from_avx(acc.finish())
            ),
        }
    }
}

impl Default for PippengerAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

/// Computes `[a]a_point + [b]GENERATOR` in the Solidus416 quotient in variable time.
///
/// Use this with public, canonical little-endian scalars (`k < n < 2^414`) and an
/// Edwards representative in `2E_d`. The result represents the same group
/// element for either representative in a coset of `E_d[2]`.
pub fn solidus_vartime_double_scalar_mul_basepoint_bytes(
    a: &[u8; 52],
    a_point: &EdwardsPoint,
    b: &[u8; 52],
) -> EdwardsPoint {
    dispatch!(
        EdwardsPoint(
            portable::EdwardsPoint::vartime_double_scalar_mul_basepoint_bytes(a, &a_point.0, b)
        ),
        EdwardsPoint::from_avx(
            avx512::EdwardsPoint::solidus_vartime_double_scalar_mul_basepoint_bytes(
                a,
                &a_point.as_avx(),
                b,
            )
        )
    )
}

/// Computes the sum of `[scalars[i]]points[i]` in the Solidus416 quotient in variable time.
///
/// Returns `None` for unequal slice lengths and the identity for empty slices.
/// Use this with public, canonical little-endian scalars (`k < n < 2^414`) and
/// Edwards representatives in `2E_d`. The result is an Edwards representative of the sum.
pub fn solidus_vartime_multiscalar_mul_bytes(
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
) -> Option<EdwardsPoint> {
    dispatch!(
        portable::EdwardsPoint::vartime_multiscalar_mul_bytes(scalars, points).map(EdwardsPoint),
        solidus_vartime_multiscalar_mul_avx(scalars, points)
            .map(|point| EdwardsPoint::from_avx(point))
    )
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512ifma,avx512vl")]
fn solidus_vartime_multiscalar_mul_avx(
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
) -> Option<avx512::EdwardsPoint> {
    if scalars.len() != points.len() {
        return None;
    }
    if points.len() <= PACKED_CHUNK_SIZE {
        let mut buffer = [avx512::EdwardsPoint::IDENTITY; PACKED_CHUNK_SIZE];
        return avx512::EdwardsPoint::solidus_vartime_multiscalar_mul_bytes(
            scalars,
            pack_chunk(points, &mut buffer),
        );
    }
    let mut acc = avx512::SolidusPippengerAccumulator::for_len(points.len());
    add_solidus_chunks_avx(&mut acc, scalars, points);
    Some(acc.finish())
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512ifma,avx512vl")]
fn add_solidus_chunks_avx(
    acc: &mut avx512::SolidusPippengerAccumulator,
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
) {
    let mut buffer = [avx512::EdwardsPoint::IDENTITY; PACKED_CHUNK_SIZE];
    for (scalars, points) in scalars
        .chunks(PACKED_CHUNK_SIZE)
        .zip(points.chunks(PACKED_CHUNK_SIZE))
    {
        acc.add_chunk_bytes(scalars, pack_chunk(points, &mut buffer));
    }
}

enum SolidusPippengerBackend {
    Portable(portable::PippengerAccumulator),
    #[cfg(target_arch = "x86_64")]
    Avx512(avx512::SolidusPippengerAccumulator),
}

/// A heap-free accumulator for variable-time multiscalar multiplication in the Solidus416 quotient.
pub struct SolidusPippengerAccumulator(SolidusPippengerBackend);

impl SolidusPippengerAccumulator {
    /// Starts with an empty sum.
    pub fn new() -> Self {
        #[cfg(target_arch = "x86_64")]
        if crate::has_hardware_ifma() {
            return Self(SolidusPippengerBackend::Avx512(
                avx512::SolidusPippengerAccumulator::new(),
            ));
        }
        Self(SolidusPippengerBackend::Portable(
            portable::PippengerAccumulator::new(),
        ))
    }

    /// Accumulates public Edwards representatives in `2E_d` and public,
    /// canonical little-endian scalars (`k < n < 2^414`).
    ///
    /// # Panics
    ///
    /// Panics if the slice lengths differ.
    pub fn add_chunk_bytes(&mut self, scalars: &[[u8; 52]], points: &[EdwardsPoint]) {
        assert_eq!(scalars.len(), points.len());
        match &mut self.0 {
            SolidusPippengerBackend::Portable(acc) => acc.add_chunk_bytes(scalars, points),
            #[cfg(target_arch = "x86_64")]
            SolidusPippengerBackend::Avx512(acc) => dispatch!(
                unreachable!("IFMA is detected before creating the accumulator"),
                add_solidus_chunks_avx(acc, scalars, points)
            ),
        }
    }

    /// Returns an Edwards representative of the sum of the products from all chunks.
    pub fn finish(self) -> EdwardsPoint {
        match self.0 {
            SolidusPippengerBackend::Portable(acc) => EdwardsPoint(acc.finish()),
            #[cfg(target_arch = "x86_64")]
            SolidusPippengerBackend::Avx512(acc) => dispatch!(
                unreachable!("IFMA is detected before creating the accumulator"),
                EdwardsPoint::from_avx(acc.finish())
            ),
        }
    }
}

impl Default for SolidusPippengerAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

/// Eight independent Solidus416 points in packed extended coordinates.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct EdwardsPoint8(portable::EdwardsPoint8);

impl EdwardsPoint8 {
    backend_layout!(portable::EdwardsPoint8, avx512::EdwardsPoint8);

    /// Eight copies of the Solidus416 identity.
    pub const IDENTITY: Self = Self(portable::EdwardsPoint8::IDENTITY);

    /// Packs eight points in lane order.
    pub fn pack(points: &[EdwardsPoint; 8]) -> Self {
        dispatch!(
            Self(portable::EdwardsPoint8::pack(&points.map(|p| p.0))),
            Self::from_avx(avx512::EdwardsPoint8::pack(&points.map(|p| p.as_avx())))
        )
    }

    /// Unpacks eight points in lane order.
    pub fn unpack(&self) -> [EdwardsPoint; 8] {
        dispatch!(
            self.0.unpack().map(EdwardsPoint),
            self.as_avx()
                .unpack()
                .map(|point| EdwardsPoint::from_avx(point))
        )
    }

    /// Doubles each point independently.
    pub fn double(&self) -> Self {
        dispatch!(
            Self(self.0.double()),
            Self::from_avx(self.as_avx().double())
        )
    }

    /// Adds the corresponding points in two batches.
    pub fn add(&self, rhs: &Self) -> Self {
        dispatch!(
            Self(self.0.add(&rhs.0)),
            Self::from_avx(self.as_avx().add(rhs.as_avx()))
        )
    }

    /// Multiplies the generator by eight arbitrary 52-byte little-endian scalars.
    pub fn mul_base_batch8_bytes(scalars: &[[u8; 52]; 8]) -> Self {
        dispatch!(
            Self(portable::EdwardsPoint8::mul_base_batch8_bytes(scalars)),
            Self::from_avx(avx512::EdwardsPoint8::mul_base_batch8_bytes(scalars))
        )
    }

    /// Multiplies each point by its canonical little-endian scalar (`k < n < 2^414`).
    pub fn mul_scalar_batch8_bytes(&self, scalars: &[[u8; 52]; 8]) -> Self {
        dispatch!(
            Self(self.0.mul_scalar_batch8_bytes(scalars)),
            Self::from_avx(self.as_avx().mul_scalar_batch8_bytes(scalars))
        )
    }
}

/// Multiplies the generator by eight arbitrary 52-byte little-endian scalars.
pub fn mul_base_batch8_bytes(scalars: &[[u8; 52]; 8]) -> [EdwardsPoint; 8] {
    dispatch!(
        portable::mul_base_batch8_bytes(scalars).map(EdwardsPoint),
        avx512::mul_base_batch8_bytes(scalars).map(|point| EdwardsPoint::from_avx(point))
    )
}

/// Multiplies eight points by canonical little-endian scalars (`k < n < 2^414`).
pub fn mul_scalar_batch8_bytes(
    points: &[EdwardsPoint; 8],
    scalars: &[[u8; 52]; 8],
) -> [EdwardsPoint; 8] {
    dispatch!(
        portable::mul_scalar_batch8_bytes(&points.map(|p| p.0), scalars).map(EdwardsPoint),
        avx512::mul_scalar_batch8_bytes(&points.map(|p| p.as_avx()), scalars)
            .map(|point| EdwardsPoint::from_avx(point))
    )
}
