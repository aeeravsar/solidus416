use core::array::from_fn;

use solidus416_ifma::montgomery::ladder;
use solidus416_ifma::{
    EdwardsPoint, EdwardsPoint8, Fe4, Fe8, X416_BASEPOINT_BYTES, x416, x416_base, x416_batch8,
};

type Bytes = [u8; 52];
const VECTORS: &str = include_str!("../../../spec/solidus416_test_vectors.json");

// These fixture sections are arrays of flat objects.
fn records(key: &str) -> Vec<&'static str> {
    VECTORS
        .split_once(&format!("\"{key}\": ["))
        .unwrap_or_else(|| panic!("missing fixture array {key}"))
        .1
        .split_once(']')
        .unwrap()
        .0
        .split_terminator('}')
        .filter_map(|record| record.split_once('{').map(|(_, fields)| fields))
        .collect()
}

fn value<'a>(record: &'a str, key: &str) -> &'a str {
    record
        .split_once(&format!("\"{key}\":"))
        .unwrap_or_else(|| panic!("missing fixture value {key}"))
        .1
        .trim_start()
}

fn bytes(record: &str, key: &str) -> Bytes {
    let hex = value(record, key)
        .strip_prefix('"')
        .unwrap()
        .split_once('"')
        .unwrap()
        .0;
    assert_eq!(hex.len(), 104);
    from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

#[test]
fn field_arithmetic_and_encoding_vectors() {
    let field = records("arithmetic");
    assert_eq!(field.len(), 8);
    let k = value(VECTORS, "mul_small_constant")
        .split_once(',')
        .unwrap()
        .0
        .parse()
        .unwrap();
    let a = Fe8::from_bytes_mod_p(&from_fn(|i| bytes(field[i], "a")));
    let b = Fe8::from_bytes_mod_p(&from_fn(|i| bytes(field[i], "b")));
    for (name, actual) in [
        ("add", a.add(&b).to_bytes()),
        ("sub", a.sub(&b).to_bytes()),
        ("double", a.double().to_bytes()),
        ("neg", a.neg().to_bytes()),
        ("mul", a.mul(&b).to_bytes()),
        ("square", a.square().to_bytes()),
        ("mul_small", a.mul_small(k).to_bytes()),
        ("pow_p_minus_3_div_4", a.pow_p_minus_3_div_4().to_bytes()),
        ("inverse", a.invert().to_bytes()),
    ] {
        assert_eq!(actual, from_fn(|i| bytes(field[i], name)), "{name}");
    }

    for (offset, chunk) in field.as_chunks::<4>().0.iter().enumerate() {
        let a = Fe4::from_bytes_mod_p(&from_fn(|i| bytes(chunk[i], "a")));
        let b = Fe4::from_bytes_mod_p(&from_fn(|i| bytes(chunk[i], "b")));
        for (name, actual) in [
            ("add", a.add(&b).to_bytes()),
            ("sub", a.sub(&b).to_bytes()),
            ("double", a.double().to_bytes()),
            ("neg", a.neg().to_bytes()),
            ("mul", a.mul(&b).to_bytes()),
            ("square", a.square().to_bytes()),
            ("mul_small", a.mul_small(k).to_bytes()),
            ("inverse", a.invert().to_bytes()),
        ] {
            assert_eq!(
                actual,
                from_fn(|i| bytes(chunk[i], name)),
                "{name} chunk {offset}"
            );
        }
    }

    let encodings = records("encodings");
    let enc_in: [Bytes; 8] = from_fn(|i| bytes(encodings[i % encodings.len()], "input"));
    let enc_out = from_fn(|i| bytes(encodings[i % encodings.len()], "reduced"));
    assert_eq!(Fe8::from_bytes_mod_p(&enc_in).to_bytes(), enc_out);
    for offset in [0, 4] {
        let input = from_fn(|i| enc_in[offset + i]);
        assert_eq!(
            Fe4::from_bytes_mod_p(&input).to_bytes(),
            from_fn(|i| enc_out[offset + i])
        );
    }
}

#[test]
fn montgomery_vectors() {
    let cases = records("ladder");
    assert_eq!(cases.len(), 31);
    for chunk in cases.chunks(8) {
        let scalars = from_fn(|i| bytes(chunk[i % chunk.len()], "scalar"));
        let points = from_fn(|i| bytes(chunk[i % chunk.len()], "u"));
        let batch = x416_batch8(&scalars, &points);
        for (i, record) in chunk.iter().enumerate() {
            let scalar = scalars[i];
            let point = points[i];
            assert_eq!(ladder(&scalar, &point), bytes(record, "result"));
            assert_eq!(batch[i], x416(&scalar, &point));
        }
    }

    // The key agreement fixtures include clamped results for torsion-shifted peers.
    let stealth = records("stealth_keypairs");
    let mut tested = 0;
    for record in stealth {
        let scalar = bytes(record, "secret_bytes");
        let base = bytes(record, "base_u");
        assert_eq!(x416_base(&scalar), base);
        assert_eq!(x416(&scalar, &X416_BASEPOINT_BYTES), base);
        if !record.contains("\"shared_secret\":") {
            continue;
        }
        let peer_scalar = bytes(record, "peer_secret_bytes");
        let u = bytes(record, "u");
        let expected = bytes(record, "shared_secret");
        assert_eq!(x416(&peer_scalar, &u), expected);
        assert_eq!(x416(&scalar, &x416_base(&peer_scalar)), expected);
        tested += 1;
    }
    assert_eq!(tested, 16);
}

#[test]
fn edwards_scalar_multiplication_vectors() {
    let vectors = records("edwards_scalar_mul");
    assert_eq!(vectors.len(), 9);
    let points = EdwardsPoint8::pack(&[EdwardsPoint::GENERATOR; 8]);
    let scalars = from_fn(|i| bytes(vectors[i], "scalar"));
    let fixed = EdwardsPoint8::mul_base_batch8_bytes(&scalars).unpack();
    // The final records include n and n+1. Fixed-base multiplication accepts
    // them directly. Variable-base multiplication takes canonical scalars.
    let canonical = from_fn(|i| bytes(vectors[i % 7], "scalar"));
    let variable = points.mul_scalar_batch8_bytes(&canonical).unpack();
    for (i, record) in vectors.iter().enumerate() {
        let scalar = bytes(record, "scalar");
        let expected = (bytes(record, "x"), bytes(record, "y"));
        assert_eq!(
            EdwardsPoint::mul_base_bytes(&scalar).to_affine_bytes(),
            expected
        );
        if i < 8 {
            assert_eq!(fixed[i].to_affine_bytes(), expected);
        }
        if i < 7 {
            assert_eq!(variable[i].to_affine_bytes(), expected);
            assert_eq!(
                EdwardsPoint::GENERATOR
                    .mul_scalar_bytes(&scalar)
                    .to_affine_bytes(),
                expected
            );
        }
    }
}
