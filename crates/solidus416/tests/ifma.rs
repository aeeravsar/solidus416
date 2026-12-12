#![cfg(feature = "ifma")]

use core::array::from_fn;
use solidus416::{
    EdwardsPoint, FieldElement, MontgomeryPoint, Scalar, SolidusPoint, ell2_encode_stealth, sig,
};
use solidus416_ifma::{
    EdwardsPoint as IfmaPoint, EdwardsPoint8, SolidusPippengerAccumulator, X416_BASEPOINT_BYTES,
    solidus_vartime_double_scalar_mul_basepoint_bytes, solidus_vartime_multiscalar_mul_bytes,
};

fn hex<const N: usize>(value: &str) -> [u8; N] {
    assert_eq!(value.len(), 2 * N);
    from_fn(|i| u8::from_str_radix(&value[2 * i..2 * i + 2], 16).unwrap())
}

fn affine(point: EdwardsPoint) -> ([u8; 52], [u8; 52]) {
    let (x, y) = point.to_affine();
    (x.to_bytes(), y.to_bytes())
}

fn portable_product(point: EdwardsPoint, scalar: Scalar) -> EdwardsPoint {
    let mut result = EdwardsPoint::IDENTITY;
    for byte in scalar.to_bytes().into_iter().rev() {
        for bit in (0..8).rev() {
            result = result.double();
            if (byte >> bit) & 1 != 0 {
                result += point;
            }
        }
    }
    result
}

#[test]
fn montgomery_single_batch_and_unclamped_agree() {
    let scalars = from_fn(|i| match i {
        0 => [0; 52],
        1 => [u8::MAX; 52],
        _ => [i as u8 * 31; 52],
    });
    let mut points = scalars.map(|s| solidus416::x416_base(&s));
    points[..3].copy_from_slice(&[[0; 52], [255; 52], X416_BASEPOINT_BYTES]);

    let base = scalars.map(|s| solidus416::x416_base(&s));
    let shared = from_fn(|i| solidus416::x416(&scalars[i], &points[i]));
    assert_eq!(solidus416_ifma::x416_base_batch8(&scalars), base);
    assert_eq!(solidus416_ifma::x416_batch8(&scalars, &points), shared);
    for i in 0..8 {
        assert_eq!(solidus416_ifma::x416_base(&scalars[i]), base[i]);
        assert_eq!(solidus416_ifma::x416(&scalars[i], &points[i]), shared[i]);
        assert_eq!(
            solidus416_ifma::montgomery::ladder(&scalars[i], &points[i]),
            MontgomeryPoint(points[i]).mul_unclamped(&scalars[i]).0
        );
    }
}

#[test]
fn edwards_and_solidus_agree_with_ifma_batches() {
    let scalars = from_fn(|i| Scalar::from_bytes_mod_order(&[i as u8 * 29; 52]));
    let bytes = scalars.map(|s| s.to_bytes());
    let bases = EdwardsPoint8::mul_base_batch8_bytes(&bytes);
    let products = bases.mul_scalar_batch8_bytes(&bytes).unpack();

    for (i, base) in bases.unpack().into_iter().enumerate() {
        let point = EdwardsPoint::mul_base(&scalars[i]);
        let (x, y) = affine(point);
        assert_eq!(base.to_affine_bytes(), (x, y));
        let product = affine(point.mul_scalar(&scalars[i]));
        assert_eq!(products[i].to_affine_bytes(), product);
        assert_eq!(
            IfmaPoint::from_affine_bytes(&x, &y)
                .unwrap()
                .mul_scalar_bytes(&bytes[i])
                .to_affine_bytes(),
            product
        );

        let solidus = SolidusPoint::mul_base(&scalars[i]).mul_scalar(&scalars[i]);
        let (x, y) = products[i].to_affine_bytes();
        let x = solidus416::FieldElement::from_bytes_mod_p(&x);
        let y = solidus416::FieldElement::from_bytes_mod_p(&y);
        assert_eq!(
            solidus.to_montgomery().0,
            y.mul(&x.invert()).square().to_bytes()
        );
    }
}

#[test]
fn vartime_msm_agrees_with_portable_edwards_arithmetic() {
    let g = EdwardsPoint::GENERATOR;
    let factors = [1, 3, 7, 11].map(Scalar::from_u64);
    let edwards = factors.map(|s| portable_product(g, s));
    let ifma = edwards.map(|p| {
        let (x, y) = affine(p);
        IfmaPoint::from_affine_bytes(&x, &y).unwrap()
    });
    let solidus = factors.map(|s| SolidusPoint::mul_base(&s));
    let sample = [
        Scalar::MINUS_ONE,
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::from_bytes_mod_order(&[0xb5; 52]),
    ];
    let scalars = from_fn::<_, 49, _>(|i| sample[i % 4]);
    let bytes = scalars.map(|s| s.to_bytes());
    let edwards_points = from_fn::<_, 49, _>(|i| edwards[i % 4]);
    let ifma_points = from_fn::<_, 49, _>(|i| ifma[i % 4]);
    let solidus_points = from_fn::<_, 49, _>(|i| solidus[i % 4]);

    for count in [1, 2, 17, 49] {
        let sum = (0..count).fold(Scalar::ZERO, |sum, i| sum + scalars[i] * factors[i % 4]);
        let expected = portable_product(g, sum);
        assert_eq!(
            EdwardsPoint::vartime_multiscalar_mul(&scalars[..count], &edwards_points[..count]),
            Some(expected),
            "{count} Edwards terms",
        );
        assert_eq!(
            IfmaPoint::vartime_multiscalar_mul_bytes(&bytes[..count], &ifma_points[..count])
                .unwrap()
                .to_affine_bytes(),
            affine(expected),
            "{count} IFMA terms",
        );
        assert_eq!(
            SolidusPoint::vartime_multiscalar_mul(&scalars[..count], &solidus_points[..count]),
            Some(SolidusPoint::mul_base(&sum)),
            "{count} Solidus terms",
        );
    }

    let a = sample[0];
    let b = sample[3];
    let expected = portable_product(edwards[1], a) + portable_product(g, b);
    assert_eq!(
        EdwardsPoint::vartime_double_scalar_mul_basepoint(&a, &edwards[1], &b),
        expected,
    );
    assert_eq!(
        IfmaPoint::vartime_double_scalar_mul_basepoint_bytes(&bytes[0], &ifma[1], &bytes[3])
            .to_affine_bytes(),
        affine(expected),
    );
}

#[test]
fn prime_order_ifma_api_preserves_torsion_cosets() {
    let g = EdwardsPoint::GENERATOR;
    let torsion = EdwardsPoint::from_affine(&FieldElement::ZERO, &-FieldElement::ONE).unwrap();
    let factors = [0, 1, 3, 7, 11, 19, 23, 31, 37].map(Scalar::from_u64);
    let representatives = factors.map(|k| {
        let point = portable_product(g, k);
        [point, point + torsion].map(|p| {
            let (x, y) = affine(p);
            IfmaPoint::from_affine_bytes(&x, &y).unwrap()
        })
    });
    let mut max_weight = [0; 52];
    max_weight[..16].copy_from_slice(&u128::MAX.to_le_bytes());
    let edge_scalars = [
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::MINUS_ONE,
        Scalar::from_bytes_mod_order(&max_weight),
        Scalar::from_bytes_mod_order(&[0xb5; 52]),
    ];
    let assert_coset = |actual: IfmaPoint, coefficient| {
        let expected = portable_product(g, coefficient);
        let actual = actual.to_affine_bytes();
        assert!(actual == affine(expected) || actual == affine(expected + torsion));
    };

    for factor_index in [0, 3] {
        for &point in &representatives[factor_index] {
            for (i, a) in edge_scalars.into_iter().enumerate() {
                let b = edge_scalars[edge_scalars.len() - 1 - i];
                let expected = a * factors[factor_index] + b;
                assert_coset(
                    solidus_vartime_double_scalar_mul_basepoint_bytes(
                        &a.to_bytes(),
                        &point,
                        &b.to_bytes(),
                    ),
                    expected,
                );
            }
        }
    }

    let scalars = from_fn::<_, 129, _>(|i| edge_scalars[i % edge_scalars.len()]);
    let bytes = scalars.map(|scalar| scalar.to_bytes());
    let points = from_fn::<_, 129, _>(|i| representatives[i % factors.len()][i % 2]);
    let coefficient = |count| {
        (0..count).fold(Scalar::ZERO, |sum, i| {
            sum + scalars[i] * factors[i % factors.len()]
        })
    };
    assert!(solidus_vartime_multiscalar_mul_bytes(&bytes[..1], &[]).is_none());
    for count in [0, 2, 16, 17, 48, 49, 64, 65, 128, 129] {
        let result =
            solidus_vartime_multiscalar_mul_bytes(&bytes[..count], &points[..count]).unwrap();
        assert_coset(result, coefficient(count));
    }

    let mut accumulator = SolidusPippengerAccumulator::new();
    accumulator.add_chunk_bytes(&bytes[..65], &points[..65]);
    accumulator.add_chunk_bytes(&[], &[]);
    accumulator.add_chunk_bytes(&bytes[65..], &points[65..]);
    assert_coset(accumulator.finish(), coefficient(points.len()));
}

#[test]
fn signature_batches_and_half_aggregates_cross_msm_chunks() {
    let key = sig::SigningKey::from_bytes(&[23; 52]).unwrap();
    let public = key.verifying_key();
    let messages = from_fn::<_, 49, _>(|i| [i as u8]);
    let signatures = messages.map(|message| key.sign(&message).unwrap());
    let mut batch = from_fn::<_, 49, _>(|i| -> sig::BatchEntry<'_> {
        (&public, b"", &messages[i], &signatures[i])
    });
    let mut inputs = batch.map(|(pk, ctx, msg, _)| (pk, ctx, msg));
    let weights = from_fn::<_, 49, _>(|i| u128::MAX - i as u128);
    let mut commitments = [[0; 52]; 49];
    // Two terms per signature and 64 terms per chunk. The maximum weight
    // needs the signed carry at bit 128 in a width-four Pippenger window.
    for count in [31, 32, 33, 49] {
        assert_eq!(
            sig::verify_batch(&batch[..count], &weights[..count]),
            Ok(())
        );
        let response =
            sig::aggregate_signatures(&batch[..count], &mut commitments[..count]).unwrap();
        assert_eq!(
            sig::verify_half_aggregated(&inputs[..count], &commitments[..count], &response),
            Ok(()),
        );
        if count == messages.len() {
            batch[count - 1].2 = b"changed";
            inputs[count - 1].2 = b"changed";
            assert_eq!(
                sig::verify_batch(&batch, &weights),
                Err(sig::Error::VerificationFailed)
            );
            assert_eq!(
                sig::verify_half_aggregated(&inputs, &commitments, &response),
                Err(sig::Error::VerificationFailed),
            );
        }
    }
}

#[test]
fn batched_commitment_errors_keep_input_order() {
    let key = sig::SigningKey::from_bytes(&[37; 52]).unwrap();
    let public = key.verifying_key();
    let signature = key.sign(b"batch").unwrap();
    let batch: [sig::BatchEntry<'_>; 9] = [(&public, b"", b"batch", &signature); 9];
    let inputs = batch.map(|(pk, ctx, msg, _)| (pk, ctx, msg));
    let weights = [u128::MAX; 9];
    let mut commitments = [[0; 52]; 9];
    let response = sig::aggregate_signatures(&batch, &mut commitments).unwrap();
    let mut malformed = signature;
    malformed.0[0] |= 1;

    for i in 0..batch.len() {
        let mut bad_batch = batch;
        bad_batch[i].3 = &malformed;
        assert_eq!(
            sig::verify_batch(&bad_batch, &weights),
            Err(sig::Error::InvalidSignature)
        );
        let mut bad_commitments = commitments;
        bad_commitments[i][0] |= 1;
        assert_eq!(
            sig::verify_half_aggregated(&inputs, &bad_commitments, &response),
            Err(sig::Error::InvalidSignature),
        );
    }

    let oversized_context = [0; 256];
    let mut bad_batch = batch;
    bad_batch[7].3 = &malformed;
    bad_batch[6].1 = &oversized_context;
    assert_eq!(
        sig::verify_batch(&bad_batch, &weights),
        Err(sig::Error::InvalidContext)
    );
    bad_batch[6].1 = b"";
    bad_batch[8].1 = &oversized_context;
    assert_eq!(
        sig::verify_batch(&bad_batch, &weights),
        Err(sig::Error::InvalidSignature)
    );
    let mut invalid_response = signature;
    invalid_response.0[52..].fill(255);
    bad_batch[5].3 = &invalid_response;
    bad_batch[7].1 = &oversized_context;
    assert_eq!(
        sig::verify_batch(&bad_batch, &weights),
        Err(sig::Error::InvalidSignature)
    );
    let mut bad_weights = weights;
    bad_weights[8] = 0;
    assert_eq!(
        sig::verify_batch(&bad_batch, &bad_weights),
        Err(sig::Error::InvalidBatchWeight)
    );

    let mut bad_inputs = inputs;
    bad_inputs[8].1 = &oversized_context;
    commitments[7][0] |= 1;
    assert_eq!(
        sig::verify_half_aggregated(&bad_inputs, &commitments, &response),
        Err(sig::Error::InvalidContext),
    );
    assert_eq!(
        sig::verify_half_aggregated(&bad_inputs, &commitments, &[255; 52]),
        Err(sig::Error::InvalidSignature),
    );
}

#[test]
fn protocols_preserve_specification_bytes() {
    let key = sig::SigningKey::from_bytes(&[0; 52]).unwrap();
    let public = key.verifying_key();
    assert_eq!(
        public.to_bytes(),
        hex(
            "be376103dfc0349a60ef21c48c03be07857516cc27c6ed2c489782cb1a853032a3a50b61235847ef21566dbab48cf15bb186\
             8d15"
        )
    );
    let signature = key.sign(b"").unwrap();
    assert_eq!(
        signature.to_bytes(),
        hex(
            "166e39783c665e1709060a51fc06062a9982b2558d6a7f40fff0166631752f9fd150cafa4d0c65d7316fdb74cb86d4af2436\
             399b95b9ffc0c99ca9065a11506c2af8dcaaa708b3b44f6d87d294a9ad1e5a280d64cc118073468a9c8138e57291e7c73bc\
             dc0c8a93c"
        )
    );
    assert_eq!(public.verify(b"", &signature), Ok(()));

    let secret = hex(
        "0b6b06e6d847d1667afa9e9b15fa51349595862406b370916bf558e4e6432bcbe349de92b21c2641e2966843372fb3fa54eb\
         b598",
    );
    let representative = ell2_encode_stealth(&secret, 0).unwrap();
    assert_eq!(
        representative,
        hex(
            "7a6614e7663305f7e316d61c9706a1af6e526cd0ca8ec0000ddf9aeeeb5e390f4ca90aa306c629c48efd3ef85c0ca552a219\
         08aa"
        )
    );
    assert_eq!(
        solidus416::ell2_decode(&representative).0,
        solidus416_ifma::x416_base(&secret)
    );
}
