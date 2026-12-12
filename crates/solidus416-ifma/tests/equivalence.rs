use core::array::from_fn;

use solidus416_ifma::{
    EdwardsPoint, EdwardsPoint8, Fe4, Fe8, X416_BASEPOINT_BYTES, edwards::PippengerAccumulator,
    mul_base_batch8_bytes, mul_scalar_batch8_bytes, x416, x416_base, x416_base_batch8,
};

#[test]
fn field_layout_and_untrusted_digits() {
    assert_eq!(core::mem::size_of::<Fe4>(), 256);
    assert_eq!(core::mem::align_of::<Fe4>(), 32);
    assert_eq!(core::mem::size_of::<Fe8>(), 512);
    assert_eq!(core::mem::align_of::<Fe8>(), 64);
    let limbs = from_fn(|lane| from_fn(|i| u64::MAX - (i + 8 * lane) as u64));
    let masked = limbs.map(|lane| lane.map(|limb| limb & ((1 << 52) - 1)));
    assert_eq!(Fe8::pack(&limbs).unpack(), masked);
    let extended = EdwardsPoint::from_extended_limbs(limbs[0], limbs[1], limbs[2], limbs[3]);
    assert_eq!(
        extended.to_extended_limbs(),
        (masked[0], masked[1], masked[2], masked[3])
    );
}

#[test]
fn edwards_group_law_and_batch_lane_order() {
    let p = EdwardsPoint::GENERATOR;
    let q = p.double();
    let (x, y) = q.to_affine_bytes();
    let triple = p.add(&q).to_affine_bytes();
    assert_eq!(
        p.add_affine_bytes(&x, &y).unwrap().to_affine_bytes(),
        triple
    );
    assert_eq!(
        EdwardsPoint::from_affine_bytes(&x, &y)
            .unwrap()
            .to_affine_bytes(),
        (x, y)
    );
    assert!(bool::from(
        EdwardsPoint::from_affine_bytes(&[0; 52], &[0; 52]).is_none()
    ));

    let scalars = from_fn(|i| {
        let mut scalar = [i as u8 * 13; 52];
        scalar[51] &= 0x1f;
        scalar
    });
    let points = mul_base_batch8_bytes(&scalars);
    let packed = EdwardsPoint8::pack(&points);
    let multiplied = mul_scalar_batch8_bytes(&points, &scalars);
    let doubled = packed.add(&EdwardsPoint8::IDENTITY).double().unpack();
    for i in 0..8 {
        assert_eq!(
            multiplied[i].to_affine_bytes(),
            points[i].mul_scalar_bytes(&scalars[i]).to_affine_bytes()
        );
        assert_eq!(
            doubled[i].to_affine_bytes(),
            points[i].add(&points[i]).to_affine_bytes()
        );
    }
}

#[test]
fn vartime_double_scalar_agrees_with_separate_products() {
    let zero = [0; 52];
    let mut one = zero;
    one[0] = 1;
    let mut high = [0xff; 52];
    high[51] = 0x1f;
    let point = EdwardsPoint::GENERATOR.double();

    for (a, b) in [(zero, zero), (one, zero), (zero, high), (high, high)] {
        let expected = point
            .mul_scalar_bytes(&a)
            .add(&EdwardsPoint::mul_base_bytes(&b));
        assert_eq!(
            EdwardsPoint::vartime_double_scalar_mul_basepoint_bytes(&a, &point, &b)
                .to_affine_bytes(),
            expected.to_affine_bytes(),
        );
    }
}

#[test]
fn vartime_msm_agrees_with_separate_products_across_thresholds() {
    let zero = [0; 52];
    let mut one = zero;
    one[0] = 1;
    let mut high = [0xff; 52];
    high[51] = 0x1f;
    let mut patterned = from_fn(|i| (113 * i + 49) as u8);
    patterned[51] = 0x13;
    let base_scalars = [one, zero, high, patterned];
    let g = EdwardsPoint::GENERATOR;
    let bases = [g.double(), g, g.double().double(), g.add(&g.double())];
    let products = from_fn::<_, 4, _>(|i| bases[i].mul_scalar_bytes(&base_scalars[i]));

    let scalars = from_fn::<_, 129, _>(|i| base_scalars[i % 4]);
    let points = from_fn::<_, 129, _>(|i| bases[i % 4]);
    let mut expected = EdwardsPoint::IDENTITY;
    let mut start = 0;
    for end in [0, 1, 2, 16, 17, 48, 49, 128, 129] {
        for i in start..end {
            expected = expected.add(&products[i % 4]);
        }
        assert_eq!(
            EdwardsPoint::vartime_multiscalar_mul_bytes(&scalars[..end], &points[..end])
                .unwrap()
                .to_affine_bytes(),
            expected.to_affine_bytes(),
            "{end} terms",
        );
        start = end;
    }
    assert!(EdwardsPoint::vartime_multiscalar_mul_bytes(&scalars[..1], &[]).is_none());

    let mut accumulator = PippengerAccumulator::new();
    accumulator.add_chunk_bytes(&[], &[]);
    for (scalars, points) in scalars.chunks(48).zip(points.chunks(48)) {
        accumulator.add_chunk_bytes(scalars, points);
    }
    assert_eq!(
        accumulator.finish().to_affine_bytes(),
        expected.to_affine_bytes()
    );
}

#[test]
fn x416_base_comb_agrees_with_ladder_for_full_width_scalars() {
    let scalars = from_fn(|i| match i {
        0 => [0; 52],
        1 => [255; 52],
        _ => [i as u8 * 33; 52],
    });
    let expected = scalars.map(|scalar| x416(&scalar, &X416_BASEPOINT_BYTES));
    assert_eq!(scalars.map(|scalar| x416_base(&scalar)), expected);
    assert_eq!(x416_base_batch8(&scalars), expected);
}
