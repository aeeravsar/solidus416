use solidus416::shake256::{RATE, expand_message_xof};
use solidus416::sig::{Error, Signature, SigningKey, VerifyingKey};
use solidus416::{CompressedSolidus, Scalar, Shake256, SolidusPoint};

#[test]
fn scalar_double_and_square_reduce_modulo_the_order() {
    let cases = [
        (Scalar::ZERO, Scalar::ZERO, Scalar::ZERO),
        (
            Scalar::from_u64(7),
            Scalar::from_u64(14),
            Scalar::from_u64(49),
        ),
        (Scalar::MINUS_ONE, -Scalar::from_u64(2), Scalar::ONE),
    ];
    for (scalar, doubled, squared) in cases {
        assert_eq!((scalar.double(), scalar.square()), (doubled, squared));
    }
}

#[test]
fn scalar_batch_invert_matches_individual_inversion_across_chunks() {
    let inputs: [Scalar; 130] = core::array::from_fn(|i| {
        if i % 7 == 3 || matches!(i, 63 | 64 | 127 | 128) {
            Scalar::ZERO
        } else {
            Scalar::from_u64(i as u64 + 2)
        }
    });
    let expected = inputs.map(|scalar| scalar.invert());
    for len in [0, 1, 63, 64, 65, 130] {
        let mut batch = inputs;
        Scalar::batch_invert(&mut batch[..len]);
        assert_eq!(batch[..len], expected[..len], "batch length {len}");
    }

    let mut zeros = [Scalar::ZERO; 65];
    Scalar::batch_invert(&mut zeros);
    assert_eq!(zeros, [Scalar::ZERO; 65]);
}

#[test]
fn shake256_clones_a_streaming_transcript_and_resets_after_squeezing() {
    // NIST SHAKE256_Msg1600, the first 64 output bytes.
    let message = [0xa3; 200];
    let expected = hex::<64>(
        "cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d\
         2d700caae7396ece96604440577da4f3aa22aeb8857f961c4cd8e06f0ae6610b",
    );
    let mut transcript = Shake256::default();
    let (prefix, rest) = message.split_at(RATE - 1);
    transcript.update(prefix);
    transcript.update(rest);

    let mut challenge = [0; 32];
    transcript.clone().finalize_into(&mut challenge);
    assert_eq!(challenge, expected[..32]);

    let mut output = [0; 64];
    transcript.finalize_into(&mut output);
    assert_eq!(output, expected);

    // NIST SHAKE256_Msg0.
    transcript.finalize_into(&mut challenge);
    assert_eq!(
        challenge,
        hex("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f")
    );
}

#[test]
fn expand_message_xof_matches_rfc9380() {
    // RFC 9380, Appendix K.6, the 32-byte expansion of "abc".
    let mut output = [0; 32];
    expand_message_xof(b"abc", b"QUUX-V01-CS02-with-expander-SHAKE256", &mut output);
    assert_eq!(
        output,
        hex("b39e493867e2767216792abce1f2676c197c0692aed061560ead251821808e07")
    );
}

#[test]
fn verifying_key_rejects_the_identity_point() {
    assert_eq!(
        VerifyingKey::from_point(SolidusPoint::IDENTITY),
        Err(Error::InvalidPublicKey)
    );
}

#[test]
fn key_points_and_signature_encodings_round_trip_through_verification() {
    let message = b"SolSig416 interoperability";
    let signing_key = SigningKey::from_bytes(&[0x33; 52]).unwrap();
    let point = signing_key.verifying_key().as_point();
    let key = VerifyingKey::from_point(point).unwrap();
    assert_eq!(key.as_point(), point);
    assert_eq!(key.as_bytes(), point.compress().as_bytes());
    assert_eq!(VerifyingKey::from_bytes(&key.to_bytes()), Ok(key));

    let bytes = signing_key.sign(message).unwrap().to_bytes();
    let signature = Signature::from_bytes(&bytes);
    key.verify(message, &signature).unwrap();

    let (r, s) = signature.as_bytes().split_at(52);
    let r = CompressedSolidus::from_slice(r).unwrap();
    let s = Scalar::from_canonical_bytes(s.try_into().unwrap()).unwrap();
    let rebuilt = Signature::from_components(r, s);
    assert_eq!(rebuilt.to_bytes(), bytes);
    key.verify(message, &rebuilt).unwrap();
}

fn hex<const N: usize>(encoded: &str) -> [u8; N] {
    assert_eq!(encoded.len(), 2 * N);
    core::array::from_fn(|i| u8::from_str_radix(&encoded[2 * i..2 * i + 2], 16).unwrap())
}
