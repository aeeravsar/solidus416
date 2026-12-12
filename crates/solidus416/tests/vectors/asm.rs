use super::{
    BatchEntry, Bytes, EdwardsPoint, Error, FieldElement, Json, Scalar, SignedMessage, SigningKey,
    VECTORS, aggregate_signatures, bytes, edwards_mul_raw, field, hex, verify_batch,
    verify_half_aggregated,
};
use core::array::from_fn;
use solidus416::Shake256;
use solidus416_asm::{AsmBackend, EdwardsPoint as AsmPoint, Limbs};

fn backend() -> Option<AsmBackend> {
    let backend = AsmBackend::detect();
    if std::env::var_os("SOLIDUS416_REQUIRE_ASM").is_some() {
        assert!(solidus416_asm::has_hardware_asm());
        assert!(backend.is_some());
    }
    backend
}

fn field_limbs(fe: FieldElement) -> Limbs {
    let bytes = fe.to_bytes();
    let mask = (1 << 52) - 1;
    let mut limbs = [0; 8];
    for (pair, bytes) in limbs
        .as_chunks_mut::<2>()
        .0
        .iter_mut()
        .zip(bytes.as_chunks::<13>().0)
    {
        let mut word = [0; 8];
        word[..7].copy_from_slice(&bytes[..7]);
        pair[0] = u64::from_le_bytes(word) & mask;
        word[..7].copy_from_slice(&bytes[6..]);
        pair[1] = u64::from_le_bytes(word) >> 4;
    }
    limbs
}

fn from_limbs(limbs: Limbs) -> FieldElement {
    assert!(limbs.iter().all(|&limb| limb < (1 << 52)));
    let mut bytes = [0; 52];
    for (pair, bytes) in limbs
        .as_chunks::<2>()
        .0
        .iter()
        .zip(bytes.as_chunks_mut::<13>().0)
    {
        bytes[..6].copy_from_slice(&pair[0].to_le_bytes()[..6]);
        let upper = (pair[0] >> 48) | (pair[1] << 4);
        bytes[6..].copy_from_slice(&upper.to_le_bytes()[..7]);
    }
    FieldElement::from_bytes_mod_p(&bytes)
}

fn asm_point(point: EdwardsPoint) -> AsmPoint {
    let (x, y, z, t) = point.to_extended();
    AsmPoint::from_extended_limbs(
        field_limbs(x),
        field_limbs(y),
        field_limbs(z),
        field_limbs(t),
    )
}

fn matches_edwards(point: AsmPoint, expected: EdwardsPoint) -> bool {
    let (x, y, z, t) = point.to_extended_limbs();
    let [x, y, z, t] = [x, y, z, t].map(from_limbs);
    let (ex, ey, ez, _) = expected.to_extended();
    z != FieldElement::ZERO && x * y == z * t && x * ez == ex * z && y * ez == ey * z
}

fn sample<const N: usize>(seed: u8) -> [u8; N] {
    let mut shake = Shake256::new();
    shake.update(&[seed]);
    let mut bytes = [0; N];
    shake.finalize_into(&mut bytes);
    bytes
}

fn edge_scalars() -> [Scalar; 11] {
    let mut ones = [255; 52];
    ones[51] = 0x1f;
    [
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::from_u64(2),
        Scalar::from_u64(15),
        Scalar::from_u64(16),
        Scalar::from_u64(17),
        Scalar::from_u64(31),
        Scalar::from_u64(32),
        Scalar::from_u64(33),
        Scalar::MINUS_ONE,
        Scalar::from_canonical_bytes(&ones).unwrap(),
    ]
}

#[test]
fn comb_and_odd_tables() {
    let Some(backend) = backend() else { return };
    let g = EdwardsPoint::GENERATOR;
    let mut powers = [g; 408];
    for i in 1..powers.len() {
        powers[i] = powers[i - 1].double();
    }
    for comb in 0..5 {
        for digit in 0..32 {
            for sign in [0, 1] {
                // Set row zero's six bits so the comb recoder selects this
                // table slot with this sign. Evaluate those bits independently.
                let mut scalar = [0; 52];
                let mut expected = EdwardsPoint::IDENTITY;
                for tooth in 0..6 {
                    let bit = comb * 84 + tooth * 14 + 1;
                    let positive_bit = if tooth == 5 { 1 } else { (digit >> tooth) & 1 };
                    if positive_bit ^ sign != 0 {
                        scalar[bit / 8] |= 1 << (bit % 8);
                        expected += powers[bit];
                    }
                }
                assert!(
                    matches_edwards(backend.mul_base_bytes(&scalar), expected),
                    "comb {comb}, digit {digit}, sign {sign}",
                );
            }
        }
    }

    let zero = Scalar::ZERO.to_bytes();
    let mut odd = g;
    let step = g.double();
    for digit in (1..128).step_by(2) {
        for (scalar, expected) in [(digit, odd), (256 - digit, powers[8] - odd)] {
            assert!(matches_edwards(
                backend.vartime_double_scalar_mul_basepoint_bytes(
                    &zero,
                    &AsmPoint::IDENTITY,
                    &Scalar::from_u64(scalar).to_bytes(),
                ),
                expected,
            ));
        }
        odd += step;
    }

    let fixed_inputs = edge_scalars().map(|scalar| scalar.to_bytes());
    for scalar in fixed_inputs
        .into_iter()
        .chain([[255; 52]])
        .chain((0..8).map(sample))
    {
        assert!(matches_edwards(
            backend.mul_base_bytes(&scalar),
            edwards_mul_raw(g, &scalar),
        ));
    }
}

#[test]
fn scalar_and_straus_products() {
    let Some(backend) = backend() else { return };
    let g = EdwardsPoint::GENERATOR;
    let torsion = EdwardsPoint::from_affine(&FieldElement::ONE, &FieldElement::ZERO).unwrap();
    let random_point = edwards_mul_raw(g, &sample(16));
    let points = [
        EdwardsPoint::IDENTITY,
        torsion,
        g,
        random_point,
        random_point + torsion,
    ];
    let scalars: Vec<_> = edge_scalars()
        .into_iter()
        .chain((8..16).map(|seed| Scalar::from_bytes_mod_order(&sample(seed))))
        .collect();
    for (i, point) in points.into_iter().enumerate() {
        let p = asm_point(point);
        for (j, scalar) in scalars.iter().enumerate() {
            let a = scalar.to_bytes();
            let expected = edwards_mul_raw(point, &a);
            assert!(
                matches_edwards(backend.mul_scalar_bytes(&p, &a), expected),
                "point {i}, scalar {j}"
            );
            assert_eq!(
                point.mul_scalar(scalar),
                expected,
                "dispatched point {i}, scalar {j}"
            );
        }
    }

    for (i, a) in scalars.iter().enumerate() {
        let b = scalars[(i * 7) % scalars.len()];
        let a_bytes = a.to_bytes();
        let b_bytes = b.to_bytes();
        let p = points[i % points.len()];
        let q = points[(i + 2) % points.len()];
        let left = edwards_mul_raw(p, &a_bytes);
        let fixed = left + edwards_mul_raw(g, &b_bytes);
        let variable = left + edwards_mul_raw(q, &b_bytes);
        assert!(matches_edwards(
            backend.vartime_double_scalar_mul_basepoint_bytes(&a_bytes, &asm_point(p), &b_bytes),
            fixed,
        ));
        assert_eq!(
            EdwardsPoint::vartime_double_scalar_mul_basepoint(a, &p, &b),
            fixed
        );
        assert!(matches_edwards(
            backend.vartime_double_scalar_mul_bytes(
                &a_bytes,
                &asm_point(p),
                &b_bytes,
                &asm_point(q)
            ),
            variable,
        ));
    }
}

#[test]
fn multiscalar_and_chunked_accumulation() {
    let Some(backend) = backend() else { return };
    let sizes = [0, 1, 2, 32, 64, 65, 96];
    let g = EdwardsPoint::GENERATOR;
    let torsion = EdwardsPoint::from_affine(&FieldElement::ONE, &FieldElement::ZERO).unwrap();
    let step = g + torsion;
    let mut point = EdwardsPoint::IDENTITY;
    let points = from_fn::<_, 96, _>(|_| {
        point += step;
        point
    });
    let asm_points = points.map(asm_point);
    let scalars = from_fn::<_, 96, _>(|i| match i % 4 {
        0 => Scalar::MINUS_ONE,
        1 => Scalar::ONE,
        2 => Scalar::ZERO,
        _ => Scalar::from_bytes_mod_order(&sample(i as u8)),
    });
    let scalar_bytes = scalars.map(|s| s.to_bytes());
    let mut expected = EdwardsPoint::IDENTITY;
    let mut offset = 0;
    let mut acc = backend.pippenger_new();
    for len in sizes {
        for i in offset..len {
            expected += edwards_mul_raw(points[i], &scalar_bytes[i]);
        }
        backend.pippenger_add_chunk(
            &mut acc,
            &scalar_bytes[offset..len],
            &asm_points[offset..len],
        );
        offset = len;
        assert!(
            matches_edwards(backend.pippenger_finish(&acc), expected),
            "chunked {len} terms"
        );
        assert!(
            matches_edwards(
                backend
                    .vartime_multiscalar_mul_bytes(&scalar_bytes[..len], &asm_points[..len])
                    .unwrap(),
                expected,
            ),
            "{len} terms"
        );
        assert_eq!(
            EdwardsPoint::vartime_multiscalar_mul(&scalars[..len], &points[..len]),
            Some(expected)
        );
    }
    assert!(
        backend
            .vartime_multiscalar_mul_bytes(&scalar_bytes, &asm_points[..95])
            .is_none()
    );
    assert!(
        backend
            .vartime_multiscalar_mul_bytes(&[], &asm_points)
            .is_none()
    );
}

#[test]
fn decaf_encodings_and_uniform_maps() {
    let Some(backend) = backend() else { return };
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("solidus");
    for case in cases.get("generator_multiples").list() {
        let expected = bytes(case, "encoding");
        let point = edwards_mul_raw(EdwardsPoint::GENERATOR, &bytes(case, "scalar"));
        assert_eq!(backend.solidus_compress_bytes(&asm_point(point)), expected);

        let (decoded, valid) = backend.solidus_decompress_bytes(&expected);
        assert!(bool::from(valid));
        let coords = case.get("decoded");
        let portable = EdwardsPoint::from_affine(&field(coords, "x"), &field(coords, "y")).unwrap();
        assert!(matches_edwards(decoded, portable));
        assert_eq!(backend.solidus_compress_bytes(&decoded), expected);
    }
    for case in cases.get("invalid_encodings").list() {
        let encoding = hex(case.get("encoding").string());
        if let Ok(encoding) = Bytes::try_from(encoding) {
            let (point, valid) = backend.solidus_decompress_bytes(&encoding);
            let reason = case.get("error").string();
            assert!(!bool::from(valid), "{reason}");
            assert!(matches_edwards(point, EdwardsPoint::IDENTITY), "{reason}");
        }
    }
    for case in cases.get("from_uniform_bytes").list() {
        let point = backend.solidus_from_uniform_bytes(&bytes(case, "input"));
        assert_eq!(
            backend.solidus_compress_bytes(&point),
            bytes(case, "encoding")
        );
    }
}

#[test]
fn signature_dispatch() {
    if backend().is_none() {
        return;
    }
    let vectors = Json::parse(VECTORS);
    let case = &vectors.get("solsig416").get("signatures").list()[0];
    let expected = SignedMessage::parse(case).unwrap();
    assert!(expected.context.is_empty());
    let signing_key = SigningKey::from_bytes(&bytes(case, "seed")).unwrap();
    let key = signing_key.verifying_key();
    assert_eq!(key, expected.key);
    let signature = signing_key.sign(&expected.message).unwrap();
    assert_eq!(signature, expected.signature);
    assert_eq!(key.verify(&expected.message, &signature), Ok(()));
    assert_eq!(
        key.verify(b"changed", &signature),
        Err(Error::VerificationFailed)
    );

    // Two terms per entry cross the 64-term chunk boundary at 33 entries.
    let mut entries: [BatchEntry<'_>; 65] = [expected.batch_entry(); 65];
    let weights = from_fn::<_, 65, _>(|i| u128::MAX - i as u128);
    let mut inputs = entries.map(|(pk, ctx, msg, _)| (pk, ctx, msg));
    let mut commitments = [[0; 52]; 65];
    let mut response = [0; 52];
    for len in [1, 32, 33, 65] {
        assert_eq!(verify_batch(&entries[..len], &weights[..len]), Ok(()));
        response = aggregate_signatures(&entries[..len], &mut commitments[..len]).unwrap();
        assert_eq!(
            verify_half_aggregated(&inputs[..len], &commitments[..len], &response),
            Ok(())
        );
    }
    entries[64].2 = b"changed";
    inputs[64].2 = b"changed";
    assert_eq!(
        verify_batch(&entries, &weights),
        Err(Error::VerificationFailed)
    );
    assert_eq!(
        verify_half_aggregated(&inputs, &commitments, &response),
        Err(Error::VerificationFailed)
    );
}
