use solidus416_ifma::{
    EdwardsPoint as IfmaPoint, SolidusPippengerAccumulator, edwards::PippengerAccumulator,
    solidus_vartime_double_scalar_mul_basepoint_bytes, solidus_vartime_multiscalar_mul_bytes,
};

use super::{EdwardsPoint, EdwardsRepresentative, FieldElement, Scalar};
use crate::solidus::{MSM_CHUNK_SIZE, SolidusPoint};

pub(crate) fn to_ifma(point: &EdwardsPoint) -> IfmaPoint {
    IfmaPoint::from_extended_limbs(point.x.0, point.y.0, point.z.0, point.t.0)
}

pub(crate) fn from_ifma(point: IfmaPoint) -> EdwardsPoint {
    let (x, y, z, t) = point.to_extended_limbs();
    EdwardsPoint::from_extended(
        FieldElement(x),
        FieldElement(y),
        FieldElement(z),
        FieldElement(t),
    )
}

pub(super) fn double_scalar_mul_basepoint(
    a: &Scalar,
    a_point: &EdwardsPoint,
    b: &Scalar,
) -> EdwardsPoint {
    from_ifma(IfmaPoint::vartime_double_scalar_mul_basepoint_bytes(
        &a.to_bytes(),
        &to_ifma(a_point),
        &b.to_bytes(),
    ))
}

pub(crate) fn solidus_double_scalar_mul_basepoint(
    a: &Scalar,
    a_point: &SolidusPoint,
    b: &Scalar,
) -> EdwardsPoint {
    from_ifma(solidus_vartime_double_scalar_mul_basepoint_bytes(
        &a.to_bytes(),
        &a_point.to_ifma(),
        &b.to_bytes(),
    ))
}

pub(crate) struct MsmChunk<const N: usize> {
    scalars: [[u8; 52]; N],
    points: [IfmaPoint; N],
}

impl<const N: usize> MsmChunk<N> {
    pub(crate) fn new() -> Self {
        Self {
            scalars: [[0; 52]; N],
            points: [IfmaPoint::IDENTITY; N],
        }
    }

    pub(crate) fn load(
        &mut self,
        scalars: &[Scalar],
        points: &[impl EdwardsRepresentative],
    ) -> (&[[u8; 52]], &[IfmaPoint]) {
        for i in 0..scalars.len() {
            self.scalars[i] = scalars[i].to_bytes();
            self.points[i] = to_ifma(points[i].as_edwards());
        }
        (&self.scalars[..scalars.len()], &self.points[..points.len()])
    }
}

#[inline(never)]
pub(super) fn multiscalar_mul(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> EdwardsPoint {
    let mut chunk = MsmChunk::<MSM_CHUNK_SIZE>::new();
    if scalars.len() <= MSM_CHUNK_SIZE {
        let (scalars, points) = chunk.load(scalars, points);
        return from_ifma(IfmaPoint::vartime_multiscalar_mul_bytes(scalars, points).unwrap());
    }

    let mut accumulator = PippengerAccumulator::new();
    for (scalars, points) in scalars
        .chunks(MSM_CHUNK_SIZE)
        .zip(points.chunks(MSM_CHUNK_SIZE))
    {
        let (scalars, points) = chunk.load(scalars, points);
        accumulator.add_chunk_bytes(scalars, points);
    }
    from_ifma(accumulator.finish())
}

#[inline(never)]
pub(crate) fn solidus_multiscalar_mul(scalars: &[Scalar], points: &[SolidusPoint]) -> EdwardsPoint {
    let mut chunk = MsmChunk::<MSM_CHUNK_SIZE>::new();
    if scalars.len() <= MSM_CHUNK_SIZE {
        let (scalars, points) = chunk.load(scalars, points);
        return from_ifma(solidus_vartime_multiscalar_mul_bytes(scalars, points).unwrap());
    }

    let mut accumulator = SolidusPippengerAccumulator::new();
    for (scalars, points) in scalars
        .chunks(MSM_CHUNK_SIZE)
        .zip(points.chunks(MSM_CHUNK_SIZE))
    {
        let (scalars, points) = chunk.load(scalars, points);
        accumulator.add_chunk_bytes(scalars, points);
    }
    from_ifma(accumulator.finish())
}
