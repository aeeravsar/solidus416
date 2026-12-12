// The fixture uses unescaped strings and integer literals. Borrow each token
// from the source and allocate only the arrays, objects, and decoded hex.
use std::collections::BTreeMap;
use std::ops::Index;

use liquidus416::{
    AffinePoint, CompressedPoint, ExtendedPoint, FieldElement, Scalar, SubgroupPoint,
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

#[path = "../src/shake256.rs"]
mod shake256;
#[path = "vectors/shake.rs"]
mod shake_vectors;

enum Json<'a> {
    Atom(&'a str),
    Array(Vec<Self>),
    Object(BTreeMap<&'a str, Self>),
}

impl Json<'_> {
    fn atom(&self) -> &str {
        match self {
            Self::Atom(value) => value,
            _ => panic!("expected a JSON atom"),
        }
    }

    fn array(&self) -> &[Self] {
        match self {
            Self::Array(values) => values,
            _ => panic!("expected a JSON array"),
        }
    }

    fn hex(&self) -> Vec<u8> {
        fn digit(byte: u8) -> u8 {
            (byte as char).to_digit(16).expect("expected a hex digit") as u8
        }

        let bytes = self.atom().as_bytes();
        let (pairs, remainder) = bytes.as_chunks::<2>();
        assert!(remainder.is_empty(), "expected an even hex length");
        pairs
            .iter()
            .map(|pair| (digit(pair[0]) << 4) | digit(pair[1]))
            .collect()
    }

    fn bytes<const N: usize>(&self) -> [u8; N] {
        self.hex()
            .try_into()
            .expect("unexpected vector byte length")
    }
}

impl<'a> Index<&str> for Json<'a> {
    type Output = Self;

    fn index(&self, name: &str) -> &Self {
        match self {
            Self::Object(fields) => &fields[name],
            _ => panic!("expected a JSON object containing {name}"),
        }
    }
}

struct Parser<'a> {
    rest: &'a str,
}

impl<'a> Parser<'a> {
    fn peek(&mut self) -> u8 {
        self.rest = self.rest.trim_ascii_start();
        self.rest.as_bytes().first().copied().unwrap_or_default()
    }

    fn expect(&mut self, byte: u8) {
        assert_eq!(self.peek(), byte, "unexpected JSON delimiter");
        self.rest = &self.rest[1..];
    }

    fn string(&mut self) -> &'a str {
        self.expect(b'"');
        let end = self.rest.find('"').expect("unclosed JSON string");
        let value = &self.rest[..end];
        assert!(!value.contains('\\'), "expected an unescaped JSON string");
        self.rest = &self.rest[end + 1..];
        value
    }

    fn sequence<T>(&mut self, end: u8, mut element: impl FnMut(&mut Self) -> T) -> Vec<T> {
        let mut entries = Vec::new();
        if self.peek() != end {
            entries.push(element(self));
            while self.peek() == b',' {
                self.expect(b',');
                entries.push(element(self));
            }
        }
        self.expect(end);
        entries
    }

    fn value(&mut self) -> Json<'a> {
        match self.peek() {
            b'"' => Json::Atom(self.string()),
            b'[' => {
                self.expect(b'[');
                Json::Array(self.sequence(b']', Self::value))
            }
            b'{' => {
                self.expect(b'{');
                let entries = self.sequence(b'}', |parser| {
                    let key = parser.string();
                    parser.expect(b':');
                    (key, parser.value())
                });
                let len = entries.len();
                let fields: BTreeMap<_, _> = entries.into_iter().collect();
                assert_eq!(fields.len(), len, "duplicate JSON key");
                Json::Object(fields)
            }
            b'n' | b'f' | b't' | b'-' | b'0'..=b'9' => {
                let end = self
                    .rest
                    .find(|ch: char| ch.is_ascii_whitespace() || matches!(ch, ',' | ']' | '}'))
                    .unwrap_or(self.rest.len());
                let (atom, rest) = self.rest.split_at(end);
                assert!(
                    matches!(atom, "null" | "true" | "false") || atom.parse::<i64>().is_ok(),
                    "invalid JSON literal {atom}"
                );
                self.rest = rest;
                Json::Atom(atom)
            }
            _ => panic!("expected a JSON value"),
        }
    }
}

fn vectors() -> Json<'static> {
    let mut parser = Parser {
        rest: include_str!("../../../spec/liquidus416_test_vectors.json"),
    };
    let value = parser.value();
    assert!(parser.rest.trim_ascii().is_empty(), "trailing JSON data");
    value
}

fn field(value: &Json<'_>) -> FieldElement {
    FieldElement::from_bytes_canonical(&value.bytes()).expect("noncanonical field fixture")
}

fn integer(value: &Json<'_>) -> usize {
    value.atom().parse().expect("expected an unsigned integer")
}

fn boolean(value: &Json<'_>) -> bool {
    value.atom().parse().expect("expected a boolean")
}

fn encode(x: FieldElement, y: FieldElement) -> [u8; 52] {
    let mut bytes = y.to_bytes();
    bytes[51] |= u8::from(bool::from(x.is_negative())) << 7;
    bytes
}

fn compressed(bytes: &[u8]) -> CompressedPoint {
    CompressedPoint::from_slice(bytes).expect("expected exactly 52 bytes")
}

fn from_affine_vector(coordinates: &Json<'_>) -> ExtendedPoint {
    let x = field(&coordinates["x"]);
    let y = field(&coordinates["y"]);
    let point = compressed(&encode(x, y))
        .decompress()
        .expect("valid affine vector");
    assert_eq!(point.to_affine().x(), x);
    assert_eq!(point.to_affine().y(), y);
    point
}

struct CurveParameters {
    d: FieldElement,
    montgomery_a: FieldElement,
    montgomery_b: FieldElement,
}

impl CurveParameters {
    fn new(vectors: &Json<'_>) -> Self {
        let constants = &vectors["constants"];
        Self {
            d: field(&constants["d"]),
            montgomery_a: field(&constants["A"]),
            montgomery_b: field(&constants["B"]),
        }
    }

    fn montgomery_rhs(&self, u: FieldElement) -> FieldElement {
        u * (u * (u + self.montgomery_a) + FieldElement::ONE)
    }

    fn check_point(&self, point: ExtendedPoint, expected: &Json<'_>) {
        let affine = point.to_affine();
        let (x, y) = (affine.x(), affine.y());
        assert_eq!(x.to_bytes(), expected["edwards"]["x"].bytes());
        assert_eq!(y.to_bytes(), expected["edwards"]["y"].bytes());
        assert_eq!(
            y.square() - x.square(),
            FieldElement::ONE + self.d * x.square() * y.square(),
            "Edwards curve equation"
        );

        let expected_encoding = expected["compressed"].bytes::<52>();
        let encoding = point.compress();
        assert_eq!(encoding.as_bytes(), &expected_encoding);
        assert_eq!(encoding.to_bytes(), encode(x, y));
        assert_eq!(affine.compress().to_bytes(), expected_encoding);
        assert!(bool::from(
            compressed(&expected_encoding)
                .decompress()
                .expect("valid compressed point")
                .ct_eq(&point)
        ));
        self.check_montgomery(x, y, &expected["montgomery"]);
    }

    fn check_montgomery(&self, x: FieldElement, y: FieldElement, expected: &Json<'_>) {
        if let Json::Atom("null") = expected {
            assert_eq!((x, y), (FieldElement::ZERO, FieldElement::ONE));
            return;
        }

        let (u, v) = (field(&expected["u"]), field(&expected["v"]));
        assert_eq!(self.montgomery_b * v.square(), self.montgomery_rhs(u));

        if u == FieldElement::ZERO && v == FieldElement::ZERO {
            assert_eq!((x, y), (FieldElement::ZERO, FieldElement::MINUS_ONE));
        } else {
            assert!(!bool::from(v.is_zero()));
            assert!(!bool::from((u + FieldElement::ONE).is_zero()));
            let actual_u = (FieldElement::ONE + y) * (FieldElement::ONE - y).invert();
            let actual_v = actual_u * x.invert();
            assert_eq!((actual_u, actual_v), (u, v), "Edwards to Montgomery");
            let actual_x = u * v.invert();
            let actual_y = (u - FieldElement::ONE) * (u + FieldElement::ONE).invert();
            assert_eq!((actual_x, actual_y), (x, y), "Montgomery to Edwards");
        }
    }

    fn check_subgroup(&self, point: SubgroupPoint, expected: &Json<'_>) {
        self.check_point(point.to_extended(), expected);
        let bytes = expected["compressed"].bytes();
        assert_eq!(point.to_bytes(), bytes);
        assert_eq!(point.compress().to_bytes(), bytes);
        assert_eq!(point.to_affine().compress().to_bytes(), bytes);
        assert!(bool::from(point.to_extended().is_torsion_free()));
        assert!(bool::from(
            SubgroupPoint::from_bytes(&bytes)
                .expect("valid subgroup encoding")
                .ct_eq(&point)
        ));
    }
}

// The bits here encode integers and may include the scalar modulus itself.
fn naive_mul(point: &ExtendedPoint, scalar: &[u8; 52]) -> ExtendedPoint {
    let mut result = AffinePoint::IDENTITY.to_extended();
    for byte in scalar.iter().rev() {
        for bit in (0..8).rev() {
            result = result.double();
            if (byte >> bit) & 1 != 0 {
                result = result.add(point);
            }
        }
    }
    result
}

#[test]
fn parameters_and_generator_multiples() {
    let vectors = vectors();
    assert_eq!(integer(&vectors["version"]), 1);
    assert_eq!(vectors["curve"].atom(), "liquidus416");
    assert_eq!(integer(&vectors["byte_len"]), 52);
    assert_eq!(integer(&vectors["enc_len"]), 52);
    let constants = &vectors["constants"];
    let params = CurveParameters::new(&vectors);
    let k = u32::try_from(integer(&constants["k"])).unwrap();
    let a: i32 = constants["a"].atom().parse().unwrap();
    let two = FieldElement::from_u64(2);
    let four = FieldElement::from_u64(4);
    assert_eq!(a, -1);
    assert_eq!(params.d, -FieldElement::from_u64(u64::from(k)));
    let a_minus_d = FieldElement::MINUS_ONE - params.d;
    assert_eq!(
        params.montgomery_a * a_minus_d,
        (params.d - FieldElement::ONE).double()
    );
    assert_eq!(params.montgomery_b * a_minus_d, four);
    assert_eq!(field(&constants["a24"]) * four, params.montgomery_a - two);
    let sqrt_m1 = field(&constants["sqrt_m1"]);
    let sqrt_2_div_i = field(&constants["sqrt_2_div_i"]);
    assert_eq!(FieldElement::SQRT_M1, sqrt_m1);
    assert_eq!(sqrt_m1.square(), FieldElement::MINUS_ONE);
    assert_eq!(sqrt_2_div_i.square() * sqrt_m1, two);
    assert!(!bool::from(sqrt_m1.is_negative()));
    assert!(!bool::from(sqrt_2_div_i.is_negative()));
    for non_square in [params.d, two, sqrt_m1] {
        assert!(!bool::from(
            FieldElement::sqrt_ratio_i(&non_square, &FieldElement::ONE).0
        ));
    }

    let cofactor = integer(&constants["curve_cofactor"]);
    let twist_cofactor = integer(&constants["twist_cofactor"]);
    assert_eq!(cofactor, 4);
    assert_eq!(twist_cofactor, 8);
    // The curve and twist orders sum to 2(p + 1).
    let curve_half_order = field(&constants["n"]).mul_small(cofactor as u32 / 2);
    let twist_half_order = field(&constants["n_twist"]).mul_small(twist_cofactor as u32 / 2);
    assert_eq!(curve_half_order + twist_half_order, FieldElement::ONE);

    let generator = AffinePoint::GENERATOR.to_extended();
    assert_eq!(
        generator.compress().to_bytes(),
        SubgroupPoint::GENERATOR.to_bytes()
    );
    let order = constants["n"].bytes::<52>();
    for case in vectors["generator_multiples"].array() {
        let integer = case["scalar"].bytes();
        let scalar = Scalar::from_bytes_mod_order(&integer);
        let parsed = Scalar::from_canonical_bytes(&integer);
        assert_eq!(bool::from(parsed.is_some()), integer != order);
        if integer == order {
            assert_eq!(scalar, Scalar::ZERO);
        } else {
            assert_eq!(parsed.unwrap().to_bytes(), integer);
        }

        let fixed = ExtendedPoint::mul_base(&scalar);
        params.check_point(naive_mul(&generator, &integer), case);
        assert!(bool::from(fixed.ct_eq(&generator.mul_scalar(&scalar))));
        assert_eq!(fixed.compress().to_bytes(), case["compressed"].bytes());
        params.check_subgroup(SubgroupPoint::mul_base(&scalar), case);
        assert_eq!(
            SubgroupPoint::GENERATOR.mul_scalar(&scalar).to_bytes(),
            case["compressed"].bytes()
        );
    }
}

#[test]
fn birational_map_addition_and_doubling_vectors() {
    let vectors = vectors();
    let params = CurveParameters::new(&vectors);
    for case in vectors["birational_map"].array() {
        let point = compressed(&case["compressed"].bytes::<52>())
            .decompress()
            .expect("valid birational map vector");
        params.check_point(point, case);
    }
    for case in vectors["edwards_add"].array() {
        let first = from_affine_vector(&case["first"]);
        let second = from_affine_vector(&case["second"]);
        let sum = first.add(&second);
        params.check_point(sum, &case["output"]);
        assert!(bool::from(
            first.add_affine(&second.to_affine()).ct_eq(&sum)
        ));
        assert!(bool::from(sum.sub(&second).ct_eq(&first)));
        assert!(bool::from((first + second).ct_eq(&sum)));
        assert!(bool::from((sum - second).ct_eq(&first)));
    }
    for case in vectors["edwards_double"].array() {
        let point = from_affine_vector(&case["input"]);
        let doubled = point.double();
        params.check_point(doubled, &case["output"]);
        assert!(bool::from(point.add(&point).ct_eq(&doubled)));
        assert!(bool::from(
            point
                .add(&point.neg())
                .ct_eq(&AffinePoint::IDENTITY.to_extended())
        ));
    }
}

#[test]
fn cofactor_clearing_and_torsion_vectors() {
    let vectors = vectors();
    let params = CurveParameters::new(&vectors);
    for case in vectors["cofactor_clearing"].array() {
        let point = from_affine_vector(&case["input"]["edwards"]);
        params.check_point(point, &case["input"]);
        params.check_subgroup(point.mul_by_cofactor(), &case["output"]);
    }

    let identity = AffinePoint::IDENTITY.to_extended();
    let mut all_torsion = Vec::new();
    for case in vectors["torsion"].array() {
        let point = from_affine_vector(&case["point"]["edwards"]);
        params.check_point(point, &case["point"]);
        let order = integer(&case["order"]);
        let mut multiple = identity;
        for _ in 1..order {
            multiple = multiple.add(&point);
            assert!(!bool::from(multiple.ct_eq(&identity)));
        }
        assert!(bool::from(multiple.add(&point).ct_eq(&identity)));
        assert!(!bool::from(point.is_torsion_free()));
        assert!(!bool::from(
            SubgroupPoint::from_bytes(&point.compress().to_bytes()).is_some()
        ));
        params.check_subgroup(point.mul_by_cofactor(), &case["cleared"]);
        all_torsion.push(point);
    }

    // Subgroup decoding also rejects a nonidentity torsion component added
    // to an otherwise valid prime-order point.
    let generator = SubgroupPoint::GENERATOR.to_extended();
    let order = vectors["constants"]["n"].bytes();
    for torsion in all_torsion {
        for component in [torsion, torsion.neg()] {
            let mixed = generator.add(&component);
            let raw_order_multiple = naive_mul(&mixed, &order);
            assert!(!bool::from(raw_order_multiple.ct_eq(&identity)));
            assert!(!bool::from(mixed.is_torsion_free()));
            assert!(!bool::from(
                SubgroupPoint::from_bytes(&mixed.compress().to_bytes()).is_some()
            ));
        }
    }
}

#[test]
fn rejects_invalid_encodings_and_reserved_bit() {
    let vectors = vectors();
    for case in vectors["invalid_encodings"].array() {
        let bytes = case["input"].hex();
        let reason = case["reason"].atom();
        if reason == "wrong encoding length" {
            assert!(CompressedPoint::from_slice(&bytes).is_none(), "{reason}");
        } else {
            assert!(
                !bool::from(compressed(&bytes).decompress().is_some()),
                "{reason}"
            );
            assert!(
                !bool::from(SubgroupPoint::from_bytes(&bytes.try_into().unwrap()).is_some()),
                "{reason}"
            );
        }
    }

    let mut reserved = AffinePoint::IDENTITY.compress().to_bytes();
    reserved[51] |= 0x40;
    assert!(!bool::from(compressed(&reserved).decompress().is_some()));
    assert!(!bool::from(SubgroupPoint::from_bytes(&reserved).is_some()));
}

#[test]
fn sqrt_ratio_vectors() {
    let vectors = vectors();
    for case in vectors["sqrt_ratio_i"].array() {
        let (u, v) = (field(&case["u"]), field(&case["v"]));
        let (was_square, root) = FieldElement::sqrt_ratio_i(&u, &v);
        assert_eq!(bool::from(was_square), boolean(&case["was_square"]));
        assert_eq!(root.to_bytes(), case["r"].bytes());
        assert!(!bool::from(root.is_negative()));
        if bool::from(v.is_zero()) {
            assert!(!bool::from(was_square));
            assert_eq!(root, FieldElement::ZERO);
        } else {
            let expected = if bool::from(was_square) {
                u
            } else {
                u * FieldElement::SQRT_M1
            };
            assert_eq!(root.square() * v, expected);
        }
    }
}

#[test]
fn elligator_uniform_and_hash_vectors() {
    let vectors = vectors();
    let params = CurveParameters::new(&vectors);
    let hashes = &vectors["hash_to_curve"];
    for case in hashes["map_to_curve"].array() {
        let r = field(&case["r"]);
        let point = ExtendedPoint::map_to_curve_elligator2(&r);
        params.check_point(point, case);
        let denominator = FieldElement::ONE + r.square().double();
        assert!(!bool::from(denominator.is_zero()));
        let u1 = -params.montgomery_a * denominator.invert();
        let (branch, _) =
            FieldElement::sqrt_ratio_i(&params.montgomery_rhs(u1), &params.montgomery_b);
        assert_eq!(bool::from(branch), boolean(&case["square_branch"]));
        if r != FieldElement::ZERO {
            let v = field(&case["montgomery"]["v"]);
            assert_eq!(bool::from(v.is_negative()), !bool::from(branch));
        }
    }
    for case in hashes["from_uniform_bytes"].array() {
        params.check_subgroup(
            SubgroupPoint::from_uniform_bytes(&case["input"].bytes()),
            case,
        );
    }
    for case in hashes["messages"].array() {
        let message = case["message"].hex();
        let dst = case["dst"].hex();
        let expected_bytes = case["uniform_bytes"].bytes::<104>();
        let mut expanded = [0; 104];
        shake256::expand_message_xof(&message, &dst, &mut expanded);
        assert_eq!(expanded, expected_bytes);
        let uniform = SubgroupPoint::from_uniform_bytes(&expected_bytes);
        let hashed = SubgroupPoint::hash_to_curve(&message, &dst);
        assert!(bool::from(hashed.ct_eq(&uniform)));
        params.check_subgroup(hashed, case);
    }
}

// Independent bitwise long division over little-endian bytes. The moduli
// leave at least two spare bits, so shifting a reduced remainder always fits.
fn reference_reduce(bytes: &[u8], modulus: &[u8; 52]) -> [u8; 52] {
    let mut remainder = [0u8; 52];
    for byte in bytes.iter().rev() {
        for bit in (0..8).rev() {
            let mut carry = (byte >> bit) & 1;
            for digit in &mut remainder {
                let next = *digit >> 7;
                *digit = (*digit << 1) | carry;
                carry = next;
            }
            if remainder.iter().rev().cmp(modulus.iter().rev()).is_ge() {
                let mut borrow = false;
                for (digit, subtrahend) in remainder.iter_mut().zip(modulus) {
                    let (difference, first_borrow) = digit.overflowing_sub(*subtrahend);
                    let (difference, second_borrow) = difference.overflowing_sub(u8::from(borrow));
                    *digit = difference;
                    borrow = first_borrow || second_borrow;
                }
                assert!(!borrow);
            }
        }
    }
    remainder
}

fn reference_product(left: &[u8; 52], right: &[u8; 52], modulus: &[u8; 52]) -> [u8; 52] {
    let mut columns = [0u32; 104];
    for (i, &a) in left.iter().enumerate() {
        for (j, &b) in right.iter().enumerate() {
            columns[i + j] += u32::from(a) * u32::from(b);
        }
    }
    let mut product = [0u8; 104];
    let mut carry = 0;
    for (byte, column) in product.iter_mut().zip(columns) {
        let sum = column + carry;
        *byte = sum as u8;
        carry = sum >> 8;
    }
    reference_reduce(&product, modulus)
}

fn reference_add(left: &[u8; 52], right: &[u8; 52], modulus: &[u8; 52]) -> [u8; 52] {
    let mut sum = [0u8; 53];
    let mut carry = 0;
    for (byte, (&a, &b)) in sum.iter_mut().zip(left.iter().zip(right)) {
        let column = u16::from(a) + u16::from(b) + carry;
        *byte = column as u8;
        carry = column >> 8;
    }
    sum[52] = carry as u8;
    reference_reduce(&sum, modulus)
}

#[test]
fn canonical_boundaries_and_full_width_reduction() {
    let vectors = vectors();
    let p = vectors["constants"]["p"].bytes::<52>();
    let n = vectors["constants"]["n"].bytes::<52>();
    assert_eq!((p[51] >> 5, p[0] & 7), (1, 5));
    assert_eq!((n[51] >> 3, n[0] & 7), (1, 5));
    let one = FieldElement::ONE.to_bytes();
    let mut p_minus_1 = p;
    p_minus_1[0] -= 1;
    let mut p_plus_1 = p;
    p_plus_1[0] += 1;
    let mut n_minus_1 = n;
    n_minus_1[0] -= 1;
    let mut n_plus_1 = n;
    n_plus_1[0] += 1;
    let max = [0xff; 52];

    assert_eq!(FieldElement::MINUS_ONE.to_bytes(), p_minus_1);
    assert_eq!(Scalar::MINUS_ONE.to_bytes(), n_minus_1);
    for bytes in [[0; 52], one, p_minus_1] {
        assert_eq!(
            FieldElement::from_bytes_canonical(&bytes)
                .unwrap()
                .to_bytes(),
            bytes
        );
    }
    for bytes in [[0; 52], one, n_minus_1] {
        assert_eq!(
            Scalar::from_canonical_bytes(&bytes).unwrap().to_bytes(),
            bytes
        );
    }
    for bytes in [p, p_plus_1, max] {
        assert!(!bool::from(
            FieldElement::from_bytes_canonical(&bytes).is_some()
        ));
    }
    for bytes in [n, n_plus_1, max] {
        assert!(!bool::from(Scalar::from_canonical_bytes(&bytes).is_some()));
    }

    for bytes in [
        [0; 52], one, p_minus_1, p, p_plus_1, n_minus_1, n, n_plus_1, max,
    ] {
        assert_eq!(
            FieldElement::from_bytes_mod_p(&bytes).to_bytes(),
            reference_reduce(&bytes, &p)
        );
        assert_eq!(
            Scalar::from_bytes_mod_order(&bytes).to_bytes(),
            reference_reduce(&bytes, &n)
        );
    }

    let mut cases = vec![[0; 104], [0xff; 104], [0xa5; 104]];
    let mut varied = [0u8; 104];
    for (i, byte) in varied.iter_mut().enumerate() {
        *byte = (i as u8).wrapping_mul(181).wrapping_add(79);
    }
    cases.push(varied);
    for bit in [411, 412, 413, 414, 415, 416, 823, 824, 827, 828, 831] {
        let mut bytes = [0; 104];
        bytes[bit / 8] = 1 << (bit % 8);
        cases.push(bytes);
    }
    for bytes in cases {
        assert_eq!(
            FieldElement::from_bytes_mod_p_wide(&bytes).to_bytes(),
            reference_reduce(&bytes, &p)
        );
        assert_eq!(
            Scalar::from_bytes_mod_order_wide(&bytes).to_bytes(),
            reference_reduce(&bytes, &n)
        );
    }
}

#[test]
fn field_arithmetic_and_batch_inversion() {
    let vectors = vectors();
    let p = vectors["constants"]["p"].bytes();
    let left_values = [
        FieldElement::ZERO,
        FieldElement::ONE,
        FieldElement::MINUS_ONE,
        FieldElement::from_u64(u64::MAX),
        FieldElement::from_bytes_mod_p(&[0xfa; 52]),
    ];
    let right_values = [
        FieldElement::ONE,
        FieldElement::MINUS_ONE,
        FieldElement::from_u64(0x0123_4567_89ab_cdef),
    ];
    for left in left_values {
        for right in right_values {
            let (x, y) = (left.to_bytes(), right.to_bytes());
            assert_eq!((left + right).to_bytes(), reference_add(&x, &y, &p));
            assert_eq!((left * right).to_bytes(), reference_product(&x, &y, &p));
            assert_eq!((left - right) + right, left);
        }
        let bytes = left.to_bytes();
        assert_eq!(
            left.square().to_bytes(),
            reference_product(&bytes, &bytes, &p)
        );
        assert_eq!(left.double(), left + left);
        let multiplier = FieldElement::from_u64(u64::from(u32::MAX)).to_bytes();
        assert_eq!(
            left.mul_small(u32::MAX).to_bytes(),
            reference_product(&bytes, &multiplier, &p)
        );
        assert_eq!(left + -left, FieldElement::ZERO);
        let absolute = left.ct_abs();
        assert!(!bool::from(absolute.is_negative()));
        assert!(absolute == left || absolute == -left);
        assert_eq!(bool::from(left.is_negative()), bytes[0] & 1 != 0);
    }

    // For nonzero x, x^((p-5)/8) raised to the eighth power equals x^-4.
    for value in right_values {
        let fourth_power = value.square().square();
        let power = value.pow_p_minus_5_div_8();
        assert_eq!(
            power.square().square().square() * fourth_power,
            FieldElement::ONE
        );
        assert_eq!(power, reference_field_exponent(value, p));
    }

    FieldElement::batch_invert(&mut []);
    let mut inputs = core::array::from_fn::<_, 129, _>(|i| FieldElement::from_u64(i as u64 + 1));
    for i in [0, 63, 64, 128] {
        inputs[i] = FieldElement::ZERO;
    }
    let original = inputs;
    FieldElement::batch_invert(&mut inputs);
    for (&before, &after) in original.iter().zip(&inputs) {
        assert_eq!(after, before.invert());
        if before == FieldElement::ZERO {
            assert_eq!(after, FieldElement::ZERO);
        } else {
            assert_eq!(before * after, FieldElement::ONE);
        }
    }

    let mut wiped = right_values[2];
    wiped.zeroize();
    assert!(bool::from(wiped.is_zero()));
}

fn reference_field_exponent(value: FieldElement, mut p: [u8; 52]) -> FieldElement {
    // p % 8 == 5, so shift p - 5 by three to obtain the public exponent.
    p[0] -= 5;
    let mut carry = 0;
    for byte in p.iter_mut().rev() {
        let next = *byte << 5;
        *byte = (*byte >> 3) | carry;
        carry = next;
    }
    let mut r = FieldElement::ONE;
    for byte in p.iter().rev() {
        for bit in (0..8).rev() {
            r = r.square();
            if (byte >> bit) & 1 != 0 {
                r *= value;
            }
        }
    }
    r
}

#[test]
fn scalar_arithmetic_bits_and_redaction() {
    let vectors = vectors();
    let n = vectors["constants"]["n"].bytes();
    let left_values = [
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::MINUS_ONE,
        Scalar::from_u64(u64::MAX),
        Scalar::from_bytes_mod_order(&[0xa5; 52]),
    ];
    let right_values = [
        Scalar::ONE,
        Scalar::MINUS_ONE,
        Scalar::from_u64(0x0123_4567_89ab_cdef),
    ];
    for left in left_values {
        for right in right_values {
            let (x, y) = (left.to_bytes(), right.to_bytes());
            assert_eq!((left + right).to_bytes(), reference_add(&x, &y, &n));
            assert_eq!((left * right).to_bytes(), reference_product(&x, &y, &n));
            assert_eq!((left - right) + right, left);
        }
        assert_eq!(left + -left, Scalar::ZERO);
        let inverse = left.invert();
        if bool::from(left.is_zero()) {
            assert_eq!(inverse, Scalar::ZERO);
        } else {
            assert_eq!(left * inverse, Scalar::ONE);
        }

        let bytes = left.to_bytes();
        for bit in 0..416 {
            assert_eq!(
                bool::from(left.bit(bit)),
                (bytes[bit / 8] >> (bit % 8)) & 1 != 0
            );
        }
        assert!(!bool::from(left.bit(usize::MAX)));
    }

    assert_eq!(
        format!("{:?}", Scalar::ONE),
        format!("{:?}", Scalar::MINUS_ONE)
    );
    let mut wiped = right_values[2];
    wiped.zeroize();
    assert!(bool::from(wiped.is_zero()));
}

#[test]
fn scalar_multiplication_and_group_operations() {
    let generator = SubgroupPoint::GENERATOR;
    let extended = generator.to_extended();
    let mut other_points = Vec::new();
    let mut scalars = Vec::new();
    let mut top_bit = [0; 52];
    top_bit[51] = 0x08;
    let mut state = 0x74b3_a21d_6f8e_5029u64;
    let varied = core::array::from_fn(|_| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state as u8
    });
    for (i, bytes) in [[0xa5; 52], [0x5a; 52], [0xff; 52], top_bit, varied]
        .iter()
        .enumerate()
    {
        let scalar = Scalar::from_bytes_mod_order(bytes);
        let expected = naive_mul(&extended, &scalar.to_bytes());
        assert!(bool::from(
            ExtendedPoint::mul_base(&scalar).ct_eq(&expected)
        ));
        assert!(bool::from(extended.mul_scalar(&scalar).ct_eq(&expected)));

        scalars.push(scalar);
        other_points.push(SubgroupPoint::mul_base(&Scalar::from_u64(i as u64 * 2 + 7)));
    }

    let a = scalars[0];
    let b = scalars[1];
    let point = other_points[0];
    let expected = point.mul_scalar(&a) + SubgroupPoint::mul_base(&b);
    let actual = SubgroupPoint::vartime_double_scalar_mul_basepoint(&a, &point, &b);
    assert!(bool::from(actual.ct_eq(&expected)));
    let actual = ExtendedPoint::vartime_double_scalar_mul_basepoint(&a, &point.to_extended(), &b);
    assert!(bool::from(actual.ct_eq(&expected.to_extended())));

    scalars.push(Scalar::ZERO);
    other_points.push(generator);
    scalars.push(Scalar::MINUS_ONE);
    other_points.push(SubgroupPoint::IDENTITY);
    let expected = scalars
        .iter()
        .zip(&other_points)
        .fold(SubgroupPoint::IDENTITY, |sum, (s, p)| sum + p.mul_scalar(s));
    let extended_points: Vec<_> = other_points
        .iter()
        .map(SubgroupPoint::to_extended)
        .collect();
    assert!(bool::from(
        SubgroupPoint::vartime_multiscalar_mul(&scalars, &other_points)
            .expect("matched lengths")
            .ct_eq(&expected)
    ));
    assert!(bool::from(
        ExtendedPoint::vartime_multiscalar_mul(&scalars, &extended_points)
            .expect("matched lengths")
            .ct_eq(&expected.to_extended())
    ));
    assert!(bool::from(
        SubgroupPoint::vartime_multiscalar_mul(&[], &[])
            .expect("empty multiscalar multiplication")
            .ct_eq(&SubgroupPoint::IDENTITY)
    ));
    assert!(SubgroupPoint::vartime_multiscalar_mul(&scalars, &other_points[1..]).is_none());
    assert!(ExtendedPoint::vartime_multiscalar_mul(&scalars[1..], &extended_points).is_none());

    let selected = SubgroupPoint::conditional_select(&generator, &point, Choice::from(1));
    assert!(bool::from(selected.ct_eq(&point)));
    let selected = SubgroupPoint::conditional_select(&generator, &point, Choice::from(0));
    assert!(bool::from(selected.ct_eq(&generator)));
    assert!(bool::from(((generator + point) - point).ct_eq(&generator)));
    assert!(bool::from(
        (generator + -generator).ct_eq(&SubgroupPoint::IDENTITY)
    ));
}

#[test]
fn signed_window_boundaries_on_full_group_points() {
    let order_two = compressed(&FieldElement::MINUS_ONE.to_bytes())
        .decompress()
        .expect("valid order-two point");
    let point = ExtendedPoint::GENERATOR + order_two;
    assert!(!bool::from(point.is_torsion_free()));

    let mut all_ones = [0xff; 52];
    all_ones[51] = 0x07;
    let all_ones = Scalar::from_canonical_bytes(&all_ones).expect("below the scalar order");
    for scalar in [
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::from_u64(2),
        Scalar::MINUS_ONE,
        all_ones,
    ] {
        let expected = naive_mul(&point, &scalar.to_bytes());
        assert_eq!(point.mul_scalar(&scalar), expected);
        assert_eq!(
            ExtendedPoint::vartime_multiscalar_mul(&[scalar], &[point]),
            Some(expected)
        );
    }
}

#[test]
fn variable_time_multiscalar_thresholds() {
    let scalar_patterns = [
        Scalar::MINUS_ONE,
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::from_bytes_mod_order(&[0x88; 52]),
        Scalar::from_bytes_mod_order(&[0x55; 52]),
        Scalar::from_bytes_mod_order(&[0xaa; 52]),
    ];
    let generator = SubgroupPoint::GENERATOR;
    let mut running_point = SubgroupPoint::IDENTITY;
    let mut running_scalar = Scalar::ZERO;
    let mut scalars = Vec::new();
    let mut points = Vec::new();
    let mut extended = Vec::new();
    for len in 1..=129 {
        let scalar = scalar_patterns[(len - 1) % scalar_patterns.len()];
        running_point += generator;
        running_scalar += scalar * Scalar::from_u64(len as u64);
        scalars.push(scalar);
        points.push(running_point);
        extended.push(running_point.to_extended());
        if matches!(len, 1 | 2 | 16 | 17 | 48 | 49 | 128 | 129) {
            let expected = SubgroupPoint::mul_base(&running_scalar);
            assert_eq!(
                SubgroupPoint::vartime_multiscalar_mul(&scalars, &points),
                Some(expected),
                "subgroup multiscalar length {len}"
            );
            assert_eq!(
                ExtendedPoint::vartime_multiscalar_mul(&scalars, &extended),
                Some(expected.to_extended()),
                "full-group multiscalar length {len}"
            );
        }
    }
}
