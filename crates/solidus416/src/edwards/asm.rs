use solidus416_asm::{AsmBackend, EdwardsPoint as AsmPoint};
use zeroize::Zeroizing;

use super::{EdwardsPoint, EdwardsRepresentative, FieldElement, Scalar};
use crate::solidus::MSM_CHUNK_SIZE;

pub(crate) fn to_asm(point: &EdwardsPoint) -> AsmPoint {
    AsmPoint::from_extended_limbs(point.x.0, point.y.0, point.z.0, point.t.0)
}

pub(crate) fn from_asm(point: AsmPoint) -> EdwardsPoint {
    let (x, y, z, t) = point.to_extended_limbs();
    EdwardsPoint::from_extended(
        FieldElement(x),
        FieldElement(y),
        FieldElement(z),
        FieldElement(t),
    )
}

pub(super) fn mul_scalar(backend: AsmBackend, point: &EdwardsPoint, k: &Scalar) -> EdwardsPoint {
    from_asm(backend.mul_scalar_bytes(&to_asm(point), &Zeroizing::new(k.to_bytes())))
}

pub(super) fn mul_base(backend: AsmBackend, k: &Scalar) -> EdwardsPoint {
    from_asm(backend.mul_base_bytes(&Zeroizing::new(k.to_bytes())))
}

pub(super) fn double_scalar_mul_basepoint(
    backend: AsmBackend,
    a: &Scalar,
    a_point: &EdwardsPoint,
    b: &Scalar,
) -> EdwardsPoint {
    from_asm(backend.vartime_double_scalar_mul_basepoint_bytes(
        &a.to_bytes(),
        &to_asm(a_point),
        &b.to_bytes(),
    ))
}

pub(crate) struct MsmChunk {
    scalars: [[u8; 52]; MSM_CHUNK_SIZE],
    points: [AsmPoint; MSM_CHUNK_SIZE],
}

impl MsmChunk {
    pub(crate) fn new() -> Self {
        Self {
            scalars: [[0; 52]; MSM_CHUNK_SIZE],
            points: [AsmPoint::IDENTITY; MSM_CHUNK_SIZE],
        }
    }

    pub(crate) fn load(
        &mut self,
        scalars: &[Scalar],
        points: &[impl EdwardsRepresentative],
    ) -> (&[[u8; 52]], &[AsmPoint]) {
        for i in 0..scalars.len() {
            self.scalars[i] = scalars[i].to_bytes();
            self.points[i] = to_asm(points[i].as_edwards());
        }
        (&self.scalars[..scalars.len()], &self.points[..points.len()])
    }
}

#[inline(never)]
pub(super) fn multiscalar_mul(
    backend: AsmBackend,
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> EdwardsPoint {
    let mut chunk = MsmChunk::new();
    if scalars.len() <= MSM_CHUNK_SIZE {
        let (scalars, points) = chunk.load(scalars, points);
        return from_asm(
            backend
                .vartime_multiscalar_mul_bytes(scalars, points)
                .unwrap(),
        );
    }

    let mut accumulator = backend.pippenger_new();
    for (scalars, points) in scalars
        .chunks(MSM_CHUNK_SIZE)
        .zip(points.chunks(MSM_CHUNK_SIZE))
    {
        let (scalars, points) = chunk.load(scalars, points);
        backend.pippenger_add_chunk(&mut accumulator, scalars, points);
    }
    from_asm(backend.pippenger_finish(&accumulator))
}
