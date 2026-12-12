use solidus416::montgomery::{ell2_decode, ell2_encode, ell2_encode_stealth};
use solidus416::sig::{
    BatchEntry, Error, HalfAggEntry, Signature, SigningKey, VerifyingKey, aggregate_signatures,
    verify_batch, verify_half_aggregated,
};
use solidus416::{
    CompressedSolidus, EdwardsPoint, FieldElement, MontgomeryPoint, Scalar, SolidusPoint,
    X416_BASEPOINT_BYTES, diffie_hellman, x416, x416_base,
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

#[cfg(feature = "asm")]
#[path = "vectors/asm.rs"]
mod asm;

const VECTORS: &str = include_str!("../../../spec/solidus416_test_vectors.json");
const CERT: &str = include_str!("../../../spec/solidus416_cert.json");
const WIDTH: usize = 52;
type Bytes = [u8; WIDTH];

#[derive(Debug)]
enum Json<'a> {
    Object(Vec<(&'a str, Json<'a>)>),
    Array(Vec<Json<'a>>),
    String(&'a str),
    Number(&'a str),
    Bool(bool),
    Null,
}

impl<'a> Json<'a> {
    fn parse(text: &'a str) -> Self {
        let mut input = text;
        let value = Self::read(&mut input);
        assert!(input.trim().is_empty(), "trailing JSON");
        value
    }

    fn read(input: &mut &'a str) -> Self {
        *input = input.trim_start();
        if input.starts_with('{') {
            let pairs = Self::sequence(input, '{', '}', |input| {
                let key = Self::read_string(input);
                Self::expect(input, ':');
                (key, Self::read(input))
            });
            return Self::Object(pairs);
        }
        if input.starts_with('[') {
            return Self::Array(Self::sequence(input, '[', ']', Self::read));
        }
        if input.starts_with('"') {
            return Self::String(Self::read_string(input));
        }
        for (literal, value) in [
            ("true", Self::Bool(true)),
            ("false", Self::Bool(false)),
            ("null", Self::Null),
        ] {
            if let Some(rest) = input.strip_prefix(literal) {
                *input = rest;
                return value;
            }
        }
        let end = input
            .find(|c: char| !c.is_ascii_digit() && !matches!(c, '-' | '+' | '.' | 'E' | 'e'))
            .unwrap_or(input.len());
        assert!(end != 0, "expected a JSON value");
        let (number, rest) = input.split_at(end);
        *input = rest;
        Self::Number(number)
    }

    fn sequence<T>(
        input: &mut &'a str,
        open: char,
        close: char,
        mut read: impl FnMut(&mut &'a str) -> T,
    ) -> Vec<T> {
        Self::expect(input, open);
        let mut values = Vec::new();
        if let Some(rest) = input.trim_start().strip_prefix(close) {
            *input = rest;
            return values;
        }
        loop {
            values.push(read(input));
            if let Some(rest) = input.trim_start().strip_prefix(close) {
                *input = rest;
                return values;
            }
            Self::expect(input, ',');
        }
    }

    fn expect(input: &mut &'a str, token: char) {
        *input = input.trim_start().strip_prefix(token).unwrap();
    }

    fn read_string(input: &mut &'a str) -> &'a str {
        Self::expect(input, '"');
        let (value, rest) = input.split_once('"').expect("unterminated JSON string");
        // Both fixtures use plain ASCII text and hexadecimal strings.
        assert!(!value.contains('\\'), "escaped fixture string");
        *input = rest;
        value
    }

    fn find(&self, key: &str) -> Option<&Json<'a>> {
        let Self::Object(pairs) = self else {
            panic!("expected object, got {self:?}");
        };
        pairs
            .iter()
            .find_map(|(name, value)| (*name == key).then_some(value))
    }

    fn get(&self, key: &str) -> &Json<'a> {
        self.find(key).unwrap_or_else(|| panic!("missing {key}"))
    }

    fn list(&self) -> &[Json<'a>] {
        let Self::Array(values) = self else {
            panic!("expected array, got {self:?}");
        };
        values
    }

    fn string(&self) -> &'a str {
        let Self::String(value) = self else {
            panic!("expected string, got {self:?}");
        };
        value
    }

    fn number(&self) -> &'a str {
        let Self::Number(value) = self else {
            panic!("expected number, got {self:?}");
        };
        value
    }

    fn boolean(&self) -> bool {
        let Self::Bool(value) = self else {
            panic!("expected Boolean, got {self:?}");
        };
        *value
    }
}

fn hex(text: &str) -> Vec<u8> {
    assert_eq!(text.len() % 2, 0);
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn bytes<const N: usize>(record: &Json<'_>, key: &str) -> [u8; N] {
    hex(record.get(key).string()).try_into().unwrap()
}

fn field(record: &Json<'_>, key: &str) -> FieldElement {
    FieldElement::from_bytes_canonical(&bytes(record, key)).unwrap()
}

fn decimal(value: &Json<'_>) -> Bytes {
    let mut bytes = [0; WIDTH];
    for digit in value.number().bytes() {
        assert!(digit.is_ascii_digit());
        let mut carry = u16::from(digit - b'0');
        for byte in &mut bytes {
            carry += 10 * u16::from(*byte);
            *byte = carry as u8;
            carry >>= 8;
        }
        assert_eq!(carry, 0);
    }
    bytes
}

fn decimal_field(record: &Json<'_>, key: &str) -> FieldElement {
    FieldElement::from_bytes_canonical(&decimal(record.get(key))).unwrap()
}

fn small<T: std::str::FromStr>(record: &Json<'_>, key: &str) -> T
where
    T::Err: std::fmt::Debug,
{
    record.get(key).number().parse().unwrap()
}

fn edwards_rhs(x: FieldElement, y: FieldElement, k: u32) -> FieldElement {
    FieldElement::ONE - (x.square() * y.square()).mul_small(k)
}

fn montgomery_rhs(u: FieldElement, a: u32) -> FieldElement {
    u * (u.square() + u.mul_small(a) + FieldElement::ONE)
}

fn isogeny(point: &EdwardsPoint) -> (FieldElement, FieldElement) {
    let (x, y) = point.to_affine();
    let inv_x = x.invert();
    let u = (y * inv_x).square();
    let v = y * (FieldElement::from_u64(2) - x.square() - y.square()) * inv_x.square() * inv_x;
    (u, v)
}

fn edwards_mul_raw(mut point: EdwardsPoint, scalar: &Bytes) -> EdwardsPoint {
    let mut result = EdwardsPoint::IDENTITY;
    for byte in scalar {
        for bit in 0..8 {
            if (byte >> bit) & 1 == 1 {
                result += point;
            }
            point = point.double();
        }
    }
    result
}

#[test]
fn verified_parameters() {
    let cert = Json::parse(CERT);
    let vectors = Json::parse(VECTORS);
    let constants = vectors.get("constants");
    let p = decimal(cert.get("p"));
    let n = decimal(cert.get("n"));
    let n_twist = decimal(cert.get("n_twist"));
    let k: u32 = small(&cert, "k");
    let a: u32 = small(&cert, "A");

    assert_eq!(small::<u32>(&vectors, "version"), 1);
    assert_eq!(
        vectors.get("encoding").string(),
        "52-byte little-endian field elements and scalars, encoded as hex"
    );
    assert_eq!(cert.get("curve").string(), vectors.get("curve").string());
    assert_eq!(small::<usize>(&cert, "byte_len"), WIDTH);
    assert_eq!(small::<usize>(&vectors, "byte_len"), WIDTH);
    assert_eq!(p, bytes(&vectors, "p"));
    assert_eq!(n, bytes(&vectors, "n"));
    assert_eq!(k, small(&vectors, "k"));
    assert_eq!(small::<u32>(&cert, "a"), 1);
    assert_eq!(small::<i64>(&cert, "d"), -i64::from(k));
    assert_eq!(a, 4 * k + 2);
    assert_eq!(small::<u32>(&cert, "B"), 1);
    assert_eq!(small::<u32>(&cert, "a24"), k);
    assert_eq!(small::<u32>(&cert, "curve_cofactor"), 4);
    assert_eq!(small::<u32>(&cert, "twist_cofactor"), 4);
    assert_eq!(p[0] & 7, 7);
    assert_eq!(n[0] & 7, 5);
    assert_eq!(n[WIDTH - 1] >> 5, 1);
    assert_eq!(n_twist[WIDTH - 1] >> 5, 1);
    assert!(!bool::from(
        FieldElement::from_bytes_canonical(&p).is_some()
    ));
    assert_eq!(FieldElement::from_bytes_mod_p(&p), FieldElement::ZERO);
    assert!(!bool::from(Scalar::from_canonical_bytes(&n).is_some()));
    assert_eq!(Scalar::from_bytes_mod_order(&n), Scalar::ZERO);

    let generator = EdwardsPoint::GENERATOR;
    let edwards = constants.get("G_E");
    let (x, y) = (decimal_field(edwards, "x"), decimal_field(edwards, "y"));
    assert_eq!(generator.to_affine(), (x, y));
    assert_eq!(x.square() + y.square(), edwards_rhs(x, y, k));
    assert_ne!(generator, EdwardsPoint::IDENTITY);
    assert!(bool::from(generator.is_torsion_free()));
    assert_eq!(edwards_mul_raw(generator, &n), EdwardsPoint::IDENTITY);

    let montgomery = cert.get("basepoint");
    let (u, v) = (
        decimal_field(montgomery, "u"),
        decimal_field(montgomery, "v"),
    );
    assert_eq!(X416_BASEPOINT_BYTES, u.to_bytes());
    assert_eq!(v.square(), montgomery_rhs(u, a));
    assert_eq!(isogeny(&generator), (u, v));
    assert_eq!(SolidusPoint::GENERATOR.to_montgomery().0, u.to_bytes());
    assert_eq!(
        SolidusPoint::GENERATOR.compress().0,
        bytes(constants, "G_Decaf")
    );
    assert_eq!(
        MontgomeryPoint(u.to_bytes()).mul_unclamped(&n).0,
        [0; WIDTH]
    );

    let torsion = constants.get("Q_4");
    let (u, v) = (decimal_field(torsion, "u"), decimal_field(torsion, "v"));
    assert_eq!(u, FieldElement::MINUS_ONE);
    assert_eq!(v.square(), montgomery_rhs(u, a));
    assert_eq!(v.square(), FieldElement::from_u64(u64::from(4 * k)));
    let point = MontgomeryPoint(u.to_bytes());
    let mut factor = [0; WIDTH];
    factor[0] = 3;
    assert_eq!(point.mul_unclamped(&factor).0, point.0);
    factor[0] = 4;
    assert_eq!(point.mul_unclamped(&factor).0, [0; WIDTH]);

    let nonsquare = decimal_field(&cert, "twist_nonsquare");
    assert_eq!(nonsquare, FieldElement::MINUS_ONE);
    let witness = cert.get("witnesses").get("G_twist");
    let (twist_u, twist_v) = (decimal_field(witness, "u"), decimal_field(witness, "v"));
    assert_eq!(nonsquare * twist_v.square(), montgomery_rhs(twist_u, a));
    let twist_point = MontgomeryPoint(twist_u.to_bytes());
    assert_eq!(twist_point.mul_unclamped(&n_twist).0, [0; WIDTH]);
    assert!(bool::from(
        diffie_hellman(&[0; WIDTH], &twist_point).is_some()
    ));
    let twist_torsion = cert.get("witnesses").get("Q_twist");
    let (twist_u, twist_v) = (
        decimal_field(twist_torsion, "u"),
        decimal_field(twist_torsion, "v"),
    );
    assert_eq!(nonsquare * twist_v.square(), montgomery_rhs(twist_u, a));
    assert_eq!(
        MontgomeryPoint(twist_u.to_bytes()).mul_unclamped(&factor).0,
        [0; WIDTH]
    );

    let decaf = constants.get("decaf_constants");
    assert_eq!(small::<u32>(decaf, "minus_d"), k);
    assert_eq!(small::<u32>(decaf, "one_minus_d"), k + 1);
    assert_eq!(small::<u32>(decaf, "one_minus_two_d"), 2 * k + 1);
    let sqrt = decimal_field(decaf, "sqrt_minus_d");
    assert_eq!(sqrt.square(), FieldElement::from_u64(u64::from(k)));
    assert!(!bool::from(sqrt.is_negative()));
    assert_eq!(sqrt.invert(), decimal_field(decaf, "invsqrt_minus_d"));
    assert_eq!(v, sqrt.double());
    for nonsquare in [
        -sqrt.square(),
        -FieldElement::ONE,
        FieldElement::ONE + sqrt.square(),
    ] {
        assert!(!bool::from(
            FieldElement::sqrt_ratio_m1(&nonsquare, &FieldElement::ONE).0
        ));
    }
}

#[test]
fn field_vectors() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("field");
    let small_multiplier = small(cases, "mul_small_constant");
    for (i, case) in cases.get("arithmetic").list().iter().enumerate() {
        let (a, b) = (field(case, "a"), field(case, "b"));
        for (operation, result) in [
            ("add", a + b),
            ("sub", a - b),
            ("neg", -a),
            ("double", a.double()),
            ("mul", a * b),
            ("square", a.square()),
            ("mul_small", a.mul_small(small_multiplier)),
            ("pow_p_minus_3_div_4", a.pow_p_minus_3_div_4()),
            ("inverse", a.invert()),
            ("ct_abs", a.ct_abs()),
        ] {
            assert_eq!(
                result.to_bytes(),
                bytes(case, operation),
                "{operation} #{i}"
            );
        }
        assert_eq!(
            bool::from(a.is_zero()),
            case.get("is_zero").boolean(),
            "#{i}"
        );
        assert_eq!(
            bool::from(a.is_negative()),
            case.get("is_negative").boolean(),
            "#{i}"
        );
    }
    for (i, case) in cases.get("encodings").list().iter().enumerate() {
        let input = bytes(case, "input");
        let canonical = FieldElement::from_bytes_canonical(&input);
        assert_eq!(
            bool::from(canonical.is_some()),
            case.get("canonical").boolean(),
            "#{i}"
        );
        if let Some(canonical) = Option::from(canonical) {
            let canonical: FieldElement = canonical;
            assert_eq!(canonical.to_bytes(), input, "#{i}");
        }
        assert_eq!(
            FieldElement::from_bytes_mod_p(&input).to_bytes(),
            bytes(case, "reduced"),
            "#{i}"
        );
    }
    for (i, case) in cases.get("sqrt_ratio_m1").list().iter().enumerate() {
        let (u, v) = (field(case, "u"), field(case, "v"));
        let (square, root) = FieldElement::sqrt_ratio_m1(&u, &v);
        assert_eq!(bool::from(square), case.get("was_square").boolean(), "#{i}");
        assert_eq!(root.to_bytes(), bytes(case, "r"), "#{i}");
    }
    for (i, case) in cases.get("batch_invert").list().iter().enumerate() {
        let mut input: Vec<_> = case
            .get("input")
            .list()
            .iter()
            .map(|value| FieldElement::from_bytes_mod_p(&hex(value.string()).try_into().unwrap()))
            .collect();
        let output: Vec<Bytes> = case
            .get("output")
            .list()
            .iter()
            .map(|value| hex(value.string()).try_into().unwrap())
            .collect();
        FieldElement::batch_invert(&mut input);
        let actual: Vec<_> = input.into_iter().map(|value| value.to_bytes()).collect();
        assert_eq!(actual, output, "#{i}");
    }
}

fn reference_scalar_reduction(input: &[u8], order: Bytes) -> Bytes {
    let mut remainder = [0; WIDTH];
    for byte in input.iter().rev() {
        for bit in (0..8).rev() {
            let mut carry = (byte >> bit) & 1;
            for limb in &mut remainder {
                let next = *limb >> 7;
                *limb = (*limb << 1) | carry;
                carry = next;
            }
            assert_eq!(carry, 0);
            if remainder.iter().rev().cmp(order.iter().rev()).is_ge() {
                let mut borrow = false;
                for (limb, divisor) in remainder.iter_mut().zip(order) {
                    let (diff, b1) = limb.overflowing_sub(divisor);
                    let (diff, b2) = diff.overflowing_sub(u8::from(borrow));
                    *limb = diff;
                    borrow = b1 || b2;
                }
                assert!(!borrow);
            }
        }
    }
    remainder
}

fn wide_product(a: Bytes, b: Bytes) -> [u8; 2 * WIDTH] {
    let mut coefficients = [0u32; 2 * WIDTH];
    for (i, byte_a) in a.into_iter().enumerate() {
        for (j, byte_b) in b.into_iter().enumerate() {
            coefficients[i + j] += u32::from(byte_a) * u32::from(byte_b);
        }
    }
    let mut carry = 0;
    coefficients.map(|coefficient| {
        let value = coefficient + carry;
        carry = value >> 8;
        value as u8
    })
}

#[test]
fn scalar_boundaries_and_arithmetic() {
    let cert = Json::parse(CERT);
    let order = decimal(cert.get("n"));
    let mut below_order = order;
    below_order[0] -= 1;
    let mut above_order = order;
    above_order[0] += 1;
    let mut at_bit_414 = [0; WIDTH];
    at_bit_414[WIDTH - 1] = 0x40;

    assert_eq!(
        Scalar::from_canonical_bytes(&[0; WIDTH]).unwrap(),
        Scalar::ZERO
    );
    assert_eq!(
        Scalar::from_canonical_bytes(&below_order).unwrap(),
        Scalar::MINUS_ONE
    );
    for noncanonical in [order, above_order, at_bit_414, [0xff; WIDTH]] {
        assert!(bool::from(
            Scalar::from_canonical_bytes(&noncanonical).is_none()
        ));
    }
    assert_eq!(Scalar::from_bytes_mod_order(&above_order), Scalar::ONE);
    assert_eq!(Scalar::ZERO.invert(), Scalar::ZERO);
    assert_eq!(Scalar::MINUS_ONE.invert(), Scalar::MINUS_ONE);
    assert_eq!(Scalar::MINUS_ONE + Scalar::ONE, Scalar::ZERO);
    assert_eq!(Scalar::ZERO - Scalar::ONE, Scalar::MINUS_ONE);
    assert_eq!(Scalar::MINUS_ONE * Scalar::MINUS_ONE, Scalar::ONE);

    for bit in 0..414 {
        let mut encoding = [0; WIDTH];
        encoding[bit / 8] = 1 << (bit % 8);
        let scalar = Scalar::from_canonical_bytes(&encoding).unwrap();
        assert_eq!(scalar.to_bytes(), encoding);
        assert!(bool::from(scalar.bit(bit)));
        assert!(!bool::from(scalar.bit(bit + 1)));
    }
    assert!(!bool::from(Scalar::MINUS_ONE.bit(usize::MAX)));

    let samples = [
        [0; 2 * WIDTH],
        [0xff; 2 * WIDTH],
        std::array::from_fn(|i| (197 * i + 92) as u8),
        std::array::from_fn(|i| (43 * i + 185) as u8),
    ];
    let mut scalars = Vec::new();
    for input in samples {
        let short: Bytes = input[..WIDTH].try_into().unwrap();
        let a = Scalar::from_bytes_mod_order(&short);
        let b = Scalar::from_bytes_mod_order_wide(&input);
        assert_eq!(a.to_bytes(), reference_scalar_reduction(&short, order));
        assert_eq!(b.to_bytes(), reference_scalar_reduction(&input, order));
        scalars.extend([a, b]);
    }
    for a in &scalars {
        if !bool::from(a.is_zero()) {
            assert_eq!(*a * a.invert(), Scalar::ONE);
        }
        for b in &scalars {
            let wide = wide_product(a.to_bytes(), b.to_bytes());
            assert_eq!((a * b).to_bytes(), reference_scalar_reduction(&wide, order));
            assert_eq!((a + b) - b, *a);
        }
    }
    assert_eq!(
        Scalar::conditional_select(&Scalar::ONE, &Scalar::ZERO, Choice::from(0)),
        Scalar::ONE
    );
    assert!(bool::from(
        Scalar::conditional_select(&Scalar::ONE, &Scalar::ZERO, Choice::from(1)).is_zero()
    ));
}

#[test]
fn edwards_vectors() {
    let vectors = Json::parse(VECTORS);
    for (i, case) in vectors.get("edwards_scalar_mul").list().iter().enumerate() {
        let scalar_bytes = bytes(case, "scalar");
        let scalar = Scalar::from_bytes_mod_order(&scalar_bytes);
        let expected = (field(case, "x"), field(case, "y"));
        let fixed_base = EdwardsPoint::mul_base(&scalar);
        assert_eq!(fixed_base.to_affine(), expected, "#{i}");
        assert_eq!(
            EdwardsPoint::GENERATOR.mul_scalar(&scalar).to_affine(),
            expected,
            "#{i}"
        );
        assert_eq!(
            edwards_mul_raw(EdwardsPoint::GENERATOR, &scalar_bytes).to_affine(),
            expected,
            "#{i}"
        );
        assert!(bool::from(fixed_base.is_torsion_free()), "#{i}");
        assert_eq!(fixed_base + -fixed_base, EdwardsPoint::IDENTITY, "#{i}");
        assert_eq!(fixed_base.double(), fixed_base + fixed_base, "#{i}");
    }
}

#[test]
fn edwards_tables_and_torsion() {
    let generator = EdwardsPoint::GENERATOR;
    let zero = Scalar::ZERO;
    let one = Scalar::ONE;
    let identity = EdwardsPoint::IDENTITY;
    let mut powers = [generator; 30];
    let mut weights = [one; 30];
    for i in 1..powers.len() {
        powers[i] = powers[i - 1];
        weights[i] = weights[i - 1];
        for _ in 0..14 {
            powers[i] = powers[i].double();
            weights[i] = weights[i] + weights[i];
        }
    }
    for comb in 0..5 {
        for digit in 0..32 {
            let top = 6 * comb + 5;
            let mut scalar = weights[top];
            let mut expected = powers[top];
            for tooth in 0..5 {
                let i = 6 * comb + tooth;
                if (digit >> tooth) & 1 == 1 {
                    scalar += weights[i];
                    expected += powers[i];
                } else {
                    scalar -= weights[i];
                    expected += -powers[i];
                }
            }
            assert_eq!(
                EdwardsPoint::mul_base(&scalar),
                expected,
                "comb {comb} digit {digit}"
            );
        }
    }
    let mut odd = generator;
    for digit in (1..128).step_by(2) {
        assert_eq!(
            EdwardsPoint::vartime_double_scalar_mul_basepoint(
                &zero,
                &identity,
                &Scalar::from_u64(digit)
            ),
            odd
        );
        odd += generator.double();
    }
    let two = Scalar::from_u64(2);
    let seven = Scalar::from_u64(7);
    let p = generator.double();
    assert_eq!(
        EdwardsPoint::vartime_double_scalar_mul_basepoint(&seven, &p, &one),
        p.mul_scalar(&seven) + generator
    );
    assert_eq!(
        EdwardsPoint::vartime_multiscalar_mul(&[seven, one, zero, two], &[p, generator, p, -p]),
        Some(p.mul_scalar(&seven) + generator - p.double())
    );
    assert_eq!(
        EdwardsPoint::vartime_multiscalar_mul(&[], &[]),
        Some(identity)
    );
    assert_eq!(EdwardsPoint::vartime_multiscalar_mul(&[one], &[]), None);

    let one = FieldElement::ONE;
    let zero = FieldElement::ZERO;
    let minus_one = FieldElement::MINUS_ONE;
    assert!(bool::from(
        EdwardsPoint::from_affine(&zero, &zero).is_none()
    ));
    for (x, y, expected_double) in [
        (zero, minus_one, (zero, one)),
        (one, zero, (zero, minus_one)),
        (minus_one, zero, (zero, minus_one)),
    ] {
        let torsion = EdwardsPoint::from_affine(&x, &y).unwrap();
        assert_eq!(torsion.double().to_affine(), expected_double);
        assert!(!bool::from(torsion.is_torsion_free()));
        assert!(!bool::from((generator + torsion).is_torsion_free()));
        assert_eq!(torsion.mul_by_cofactor(), identity);
        assert_eq!(
            (generator + torsion).mul_by_cofactor(),
            generator.mul_by_cofactor()
        );
    }
}

#[test]
fn edwards_signed_window_boundaries() {
    let generator = EdwardsPoint::GENERATOR;
    let torsion = EdwardsPoint::from_affine(&FieldElement::ONE, &FieldElement::ZERO).unwrap();
    let point = generator.double() + torsion;
    let mut all_ones = [0xff; 52];
    all_ones[51] = 0x1f;
    for scalar in [
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::from_u64(2),
        Scalar::MINUS_ONE,
        Scalar::from_canonical_bytes(&all_ones).unwrap(),
    ] {
        let bytes = scalar.to_bytes();
        let actual = point.mul_scalar(&scalar);
        assert_eq!(actual, edwards_mul_raw(point, &bytes));
        assert_eq!(
            EdwardsPoint::mul_base(&scalar),
            edwards_mul_raw(generator, &bytes)
        );
        let (x, y, z, t) = actual.to_extended();
        assert_ne!(z, FieldElement::ZERO);
        assert_eq!(x * y, z * t);
    }
}

#[test]
fn edwards_multiscalar_pippenger_thresholds() {
    let generator = EdwardsPoint::GENERATOR;
    let torsion = EdwardsPoint::from_affine(&FieldElement::ONE, &FieldElement::ZERO).unwrap();
    let mut points = Vec::new();
    let mut scalars = Vec::new();
    let mut expected = EdwardsPoint::IDENTITY;
    let mut point = generator + torsion;
    for len in 1..=129 {
        let scalar = Scalar::MINUS_ONE - Scalar::from_u64(len as u64);
        expected += point.mul_scalar(&scalar);
        points.push(point);
        scalars.push(scalar);
        if [48, 49, 128, 129].contains(&len) {
            assert_eq!(
                EdwardsPoint::vartime_multiscalar_mul(&scalars, &points),
                Some(expected),
                "{len} terms"
            );
        }
        point += generator + torsion;
    }
}

#[test]
fn solidus_encodings() {
    let vectors = Json::parse(VECTORS);
    let k = small(&vectors, "k");
    let cases = vectors.get("solidus");
    for (i, case) in cases.get("generator_multiples").list().iter().enumerate() {
        let scalar = Scalar::from_bytes_mod_order(&bytes(case, "scalar"));
        let point = SolidusPoint::mul_base(&scalar);
        let encoding = bytes(case, "encoding");
        let decoded = CompressedSolidus::from_slice(&encoding)
            .unwrap()
            .decompress()
            .unwrap();
        let expected_u = bytes(case, "u");
        assert_eq!(point, SolidusPoint::GENERATOR.mul_scalar(&scalar), "#{i}");
        assert_eq!(point.compress().0, encoding, "#{i}");
        assert!(bool::from(point.ct_eq(&decoded)), "#{i}");
        assert_eq!(decoded.compress().0, encoding, "#{i}");
        assert_eq!(point.to_montgomery().0, expected_u, "#{i}");
        assert_eq!(decoded.to_montgomery().0, expected_u, "#{i}");

        // A decoded Edwards representative can differ by the kernel of the isogeny.
        let expected = case.get("decoded");
        let (x, y) = (field(expected, "x"), field(expected, "y"));
        assert_eq!(x.square() + y.square(), edwards_rhs(x, y, k), "#{i}");
        let representative = EdwardsPoint::from_affine(&x, &y).unwrap();
        assert_eq!(
            representative.double(),
            EdwardsPoint::mul_base(&scalar).double(),
            "#{i}"
        );
        assert_eq!(isogeny(&representative).0.to_bytes(), expected_u, "#{i}");
    }

    for case in cases.get("invalid_encodings").list() {
        let encoding = hex(case.get("encoding").string());
        let reason = case.get("error").string();
        let compressed = CompressedSolidus::from_slice(&encoding);
        if reason == "wrong Decaf encoding length" {
            assert!(compressed.is_none(), "{reason}");
        } else {
            assert!(
                bool::from(compressed.unwrap().decompress().is_none()),
                "{reason}"
            );
        }
    }
}

#[test]
fn solidus_maps_and_group_operations() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("solidus");
    let maps = cases.get("map").list();
    assert_eq!(bytes::<WIDTH>(&maps[0], "input"), [0; WIDTH]);
    let map_zero = CompressedSolidus(bytes(&maps[0], "encoding"))
        .decompress()
        .unwrap();
    for (i, case) in maps.iter().enumerate() {
        let mut input = [0; 2 * WIDTH];
        input[..WIDTH].copy_from_slice(&bytes::<WIDTH>(case, "input"));
        // Uniform decoding adds the two maps. Subtract the known map of zero.
        let point = SolidusPoint::from_uniform_bytes(&input) - map_zero;
        assert_eq!(point.compress().0, bytes(case, "encoding"), "map #{i}");
    }
    for (i, case) in cases.get("from_uniform_bytes").list().iter().enumerate() {
        assert_eq!(
            SolidusPoint::from_uniform_bytes(&bytes(case, "input"))
                .compress()
                .0,
            bytes(case, "encoding"),
            "uniform input #{i}"
        );
    }
    for (i, case) in cases.get("hash_to_group").list().iter().enumerate() {
        let msg = hex(case.get("message").string());
        let dst = hex(case.get("dst").string());
        let expected_uniform = bytes(case, "uniform_bytes");
        let expected_point = SolidusPoint::from_uniform_bytes(&expected_uniform);
        let point = SolidusPoint::hash_to_group(&msg, &dst);
        assert_eq!(point, expected_point, "hash #{i}");
        assert_eq!(point.compress().0, bytes(case, "encoding"), "hash #{i}");
    }

    let generator = SolidusPoint::GENERATOR;
    let identity = SolidusPoint::IDENTITY;
    let a = Scalar::from_u64(7);
    let b = Scalar::MINUS_ONE;
    assert_eq!(generator + identity, generator);
    assert_eq!(generator + -generator, identity);
    assert_eq!(generator.double(), generator + generator);
    assert_eq!(generator.mul_scalar(&b), -generator);
    assert_eq!(
        SolidusPoint::vartime_double_scalar_mul_basepoint(&a, &map_zero, &b),
        map_zero.mul_scalar(&a) - generator
    );
    assert_eq!(
        SolidusPoint::vartime_multiscalar_mul(&[a, b], &[map_zero, generator]),
        Some(map_zero.mul_scalar(&a) - generator)
    );
    assert_eq!(
        SolidusPoint::vartime_multiscalar_mul(&[], &[]),
        Some(identity)
    );
    assert_eq!(SolidusPoint::vartime_multiscalar_mul(&[a], &[]), None);
}

fn clamp(mut secret: Bytes) -> Bytes {
    secret[0] &= 0xfc;
    secret[WIDTH - 1] |= 0x80;
    secret
}

#[test]
fn montgomery_vectors() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("montgomery");
    assert_eq!(small::<usize>(cases, "scalar_bits"), 8 * WIDTH);
    for (i, case) in cases.get("ladder").list().iter().enumerate() {
        let scalar = bytes(case, "scalar");
        let peer = MontgomeryPoint(bytes(case, "u"));
        assert_eq!(peer.mul_unclamped(&scalar).0, bytes(case, "result"), "#{i}");
        assert_eq!(
            x416(&scalar, &peer.0),
            peer.mul_unclamped(&clamp(scalar)).0,
            "#{i}"
        );
    }

    let iterated = cases.get("iterated_ladder");
    let mut scalar = bytes(iterated, "initial_scalar");
    let mut u = bytes(iterated, "initial_u");
    let mut completed = 0;
    for output in iterated.get("outputs").list() {
        let iterations = small(output, "iterations");
        for _ in completed..iterations {
            (scalar, u) = (MontgomeryPoint(u).mul_unclamped(&scalar).0, scalar);
        }
        assert_eq!(scalar, bytes(output, "result"), "{iterations} iterations");
        completed = iterations;
    }
}

#[test]
fn x416_fixed_base_matches_ladder() {
    let vectors = Json::parse(VECTORS);
    let four_order = wide_product(bytes(&vectors, "n"), Scalar::from_u64(4).to_bytes());
    let four_order: Bytes = four_order[..WIDTH].try_into().unwrap();
    assert_eq!(clamp(four_order), four_order);
    assert_eq!(x416_base(&four_order), [0; WIDTH]);
    for scalar in [
        [0; WIDTH],
        [255; WIDTH],
        [0x43; WIDTH],
        [0xda; WIDTH],
        four_order,
    ] {
        assert_eq!(x416_base(&scalar), x416(&scalar, &X416_BASEPOINT_BYTES));
    }
}

#[test]
fn x416_key_agreement_and_rejection() {
    let vectors = Json::parse(VECTORS);
    let secret = [0x43; WIDTH];
    let peer_secret = [0xda; WIDTH];
    let public = MontgomeryPoint(x416_base(&secret));
    let peer = MontgomeryPoint(x416_base(&peer_secret));
    let shared = diffie_hellman(&secret, &peer).unwrap();
    assert_eq!(shared, diffie_hellman(&peer_secret, &public).unwrap());
    assert_eq!(shared.to_bytes(), x416(&secret, &peer.0));
    assert_eq!(shared.as_bytes(), &shared.to_bytes());
    let p = bytes(&vectors, "p");
    for low_order in [
        FieldElement::ZERO.to_bytes(),
        FieldElement::ONE.to_bytes(),
        FieldElement::MINUS_ONE.to_bytes(),
        p,
    ] {
        assert_eq!(x416(&secret, &low_order), [0; WIDTH]);
        assert!(bool::from(
            diffie_hellman(&secret, &MontgomeryPoint(low_order)).is_none()
        ));
    }

    let mut p_plus_two = p;
    let mut carry = 2;
    for byte in &mut p_plus_two {
        carry += u16::from(*byte);
        *byte = carry as u8;
        carry >>= 8;
    }
    assert_eq!(x416(&secret, &p_plus_two), public.0);

    let mut same_clamped_scalar = secret;
    same_clamped_scalar[0] ^= 3;
    same_clamped_scalar[WIDTH - 1] ^= 0x80;
    assert_eq!(x416_base(&same_clamped_scalar), public.0);
}

fn add_montgomery(
    point: (FieldElement, FieldElement),
    other: (FieldElement, FieldElement),
    a: u32,
) -> (FieldElement, FieldElement) {
    let (u, v) = point;
    let (other_u, other_v) = other;
    assert_ne!(u, other_u);
    let slope = (other_v - v) * (other_u - u).invert();
    let sum_u = slope.square() - u - other_u - FieldElement::from_u64(u64::from(a));
    let sum_v = slope * (u - sum_u) - v;
    (sum_u, sum_v)
}

fn expect_representative(
    fixture: &Json<'_>,
    actual: subtle::CtOption<Bytes>,
    label: &str,
    index: usize,
) {
    match fixture.get("r") {
        Json::Null => assert!(bool::from(actual.is_none()), "{label} #{index}"),
        expected => assert_eq!(
            actual.unwrap(),
            hex(expected.string()).as_slice(),
            "{label} #{index}"
        ),
    }
}

#[test]
fn elligator_vectors() {
    let vectors = Json::parse(VECTORS);
    let cert = Json::parse(CERT);
    let cases = vectors.get("elligator2");
    let a = small(&cert, "A");
    for (i, case) in cases.get("encode").list().iter().enumerate() {
        let u = field(case, "u");
        let negative = case.get("v_is_neg").boolean();
        let representative = ell2_encode(&u, Choice::from(u8::from(negative)));
        expect_representative(case, representative, "encode", i);
        if case.find("scalar").is_some() {
            let scalar = Scalar::from_bytes_mod_order(&bytes(case, "scalar"));
            let (expected_u, expected_v) = isogeny(&EdwardsPoint::mul_base(&scalar));
            let v = field(case, "v");
            assert_eq!(u, expected_u, "encode #{i}");
            assert_eq!(v.square(), montgomery_rhs(u, a), "encode #{i}");
            let signed_v = if bool::from(expected_v.is_negative()) == negative {
                expected_v
            } else {
                -expected_v
            };
            assert_eq!(v, signed_v, "encode #{i}");
        }
        if let Some(representative) = Option::from(representative) {
            assert_eq!(ell2_decode(&representative).0, u.to_bytes(), "encode #{i}");
        }
    }
    for (i, case) in cases.get("decode").list().iter().enumerate() {
        assert_eq!(
            ell2_decode(&bytes(case, "r")).0,
            bytes(case, "u"),
            "decode #{i}"
        );
    }

    let torsion = vectors.get("constants").get("Q_4");
    let torsion = (decimal_field(torsion, "u"), decimal_field(torsion, "v"));
    for (i, case) in cases.get("stealth_keypairs").list().iter().enumerate() {
        let secret = bytes(case, "secret_bytes");
        let tweak: u8 = small(case, "tweak_byte");
        let coset = small::<u8>(case, "coset");
        let sign: u8 = small(case, "sign_bit");
        let neg_p: u8 = small(case, "neg_p");
        assert_eq!(tweak & 3, coset, "stealth #{i}");
        assert_eq!((tweak >> 2) & 1, sign, "stealth #{i}");
        assert_eq!((tweak >> 3) & 1, neg_p, "stealth #{i}");
        let representative = ell2_encode_stealth(&secret, tweak);
        expect_representative(case, representative, "stealth", i);
        assert_eq!(
            Option::<Bytes>::from(ell2_encode_stealth(&secret, tweak ^ 0xf0)),
            Option::from(representative)
        );

        let base_u = bytes(case, "base_u");
        assert_eq!(x416_base(&secret), base_u, "stealth #{i}");
        let scalar = Scalar::from_bytes_mod_order(&clamp(secret));
        let mut base = isogeny(&EdwardsPoint::mul_base(&scalar));
        assert_eq!(base.0.to_bytes(), base_u, "stealth #{i}");
        if neg_p == 1 {
            base.1 = -base.1;
        }
        let (u, v) = match coset {
            0 => base,
            1 => add_montgomery(base, torsion, a),
            2 => add_montgomery(base, (FieldElement::ZERO, FieldElement::ZERO), a),
            3 => add_montgomery(base, (torsion.0, -torsion.1), a),
            _ => unreachable!(),
        };
        assert_eq!(u, field(case, "u"), "stealth #{i}");
        assert_eq!(v, field(case, "v"), "stealth #{i}");
        assert_eq!(v.square(), montgomery_rhs(u, a), "stealth #{i}");
        let square = bool::from(FieldElement::sqrt_ratio_m1(&u, &FieldElement::ONE).0);
        assert_eq!(
            if square { 1 } else { -1 },
            small::<i8>(case, "legendre_u"),
            "stealth #{i}"
        );
        if let Some(representative) = Option::from(representative) {
            let decoded = ell2_decode(&representative);
            assert_eq!(decoded.0, u.to_bytes(), "stealth #{i}");
            assert_eq!(representative[0] & 1, sign, "stealth #{i}");
            let peer_secret = bytes(case, "peer_secret_bytes");
            let expected = bytes(case, "shared_secret");
            assert_eq!(
                diffie_hellman(&peer_secret, &decoded).unwrap().to_bytes(),
                expected,
                "stealth #{i}"
            );
            let peer_public = MontgomeryPoint(x416_base(&peer_secret));
            assert_eq!(
                diffie_hellman(&secret, &peer_public).unwrap().to_bytes(),
                expected,
                "stealth #{i}"
            );
        }
    }
    let order = decimal(cert.get("n"));
    let multiple = wide_product(order, Scalar::from_u64(4).to_bytes());
    let four_order: Bytes = multiple[..WIDTH].try_into().unwrap();
    assert_eq!(clamp(four_order), four_order);
    assert_eq!(x416_base(&four_order), [0; WIDTH]);
    for tweak in 0..16 {
        assert!(bool::from(
            ell2_encode_stealth(&four_order, tweak).is_none()
        ));
    }
}

struct SignedMessage {
    key: VerifyingKey,
    context: Vec<u8>,
    message: Vec<u8>,
    signature: Signature,
}

impl SignedMessage {
    fn parse(case: &Json<'_>) -> Result<Self, Error> {
        Ok(Self {
            key: VerifyingKey::from_bytes(&bytes(case, "public_key"))?,
            context: hex(case.get("context").string()),
            message: hex(case.get("message").string()),
            signature: Signature(bytes(case, "signature")),
        })
    }

    fn verify(&self) -> Result<(), Error> {
        self.key
            .verify_with_context(&self.message, &self.context, &self.signature)
    }

    fn batch_entry(&self) -> BatchEntry<'_> {
        (&self.key, &self.context, &self.message, &self.signature)
    }

    fn half_agg_entry(&self) -> HalfAggEntry<'_> {
        (&self.key, &self.context, &self.message)
    }
}

#[test]
fn solsig_signature_vectors() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("solsig416");
    assert_eq!(cases.get("domain").string(), "Solidus416");
    assert_eq!(small::<usize>(cases, "hash_bytes"), 2 * WIDTH);
    assert_eq!(small::<usize>(cases, "prefix_bytes"), WIDTH);
    for (i, case) in cases.get("signatures").list().iter().enumerate() {
        let expected = SignedMessage::parse(case).unwrap();
        let signing_key = SigningKey::from_bytes(&bytes(case, "seed")).unwrap();
        let key = signing_key.verifying_key();
        assert_eq!(key.to_bytes(), expected.key.to_bytes(), "#{i}");
        assert_eq!(key.as_point(), expected.key.as_point(), "#{i}");
        assert_eq!(key.as_point().compress().0, key.to_bytes(), "#{i}");
        let signature = signing_key
            .sign_with_context(&expected.message, &expected.context)
            .unwrap()
            .unwrap();
        assert_eq!(signature.0, expected.signature.0, "#{i}");
        assert_eq!(expected.verify(), Ok(()), "#{i}");
        if expected.context.is_empty() {
            assert_eq!(
                signing_key.sign(&expected.message).unwrap().0,
                expected.signature.0
            );
            assert_eq!(key.verify(&expected.message, &signature), Ok(()));
        }
    }

    for (i, case) in cases.get("hedged_signatures").list().iter().enumerate() {
        let expected = SignedMessage::parse(case).unwrap();
        let signing_key = SigningKey::from_bytes(&bytes(case, "seed")).unwrap();
        let aux = bytes(case, "aux_rand");
        let key = signing_key.verifying_key();
        assert_eq!(key.to_bytes(), expected.key.to_bytes(), "#{i}");
        let signature = signing_key
            .sign_hedged_with_context(&expected.message, &expected.context, &aux)
            .unwrap()
            .unwrap();
        assert_eq!(signature.0, expected.signature.0, "#{i}");
        assert_eq!(expected.verify(), Ok(()), "#{i}");
        let contextless = signing_key.sign_hedged(&expected.message, &aux).unwrap();
        assert_eq!(key.verify(&expected.message, &contextless), Ok(()), "#{i}");
    }
}

#[test]
fn solsig_rejection_vectors() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("solsig416");
    for case in cases.get("invalid").list() {
        let name = case.get("case").string();
        let expected = match name {
            "noncanonical public key" | "identity public key forgery" => Error::InvalidPublicKey,
            "context too long" => Error::InvalidContext,
            "negative commitment"
            | "noncanonical commitment"
            | "noncanonical scalar"
            | "noncanonical equivalent scalar" => Error::InvalidSignature,
            "wrong message"
            | "wrong context"
            | "changed scalar"
            | "different public key"
            | "different commitment" => Error::VerificationFailed,
            _ => panic!("unknown rejection vector {name}"),
        };
        assert_eq!(
            SignedMessage::parse(case).and_then(|entry| entry.verify()),
            Err(expected),
            "{name}"
        );
    }
    let key = SigningKey::from_bytes(&[0; WIDTH]).unwrap();
    assert_eq!(
        key.sign_with_context(b"", &[0; 256]).err(),
        Some(Error::InvalidContext)
    );
    assert_eq!(
        key.sign_hedged_with_context(b"", &[0; 256], &[0; WIDTH])
            .err(),
        Some(Error::InvalidContext)
    );
}

#[test]
fn solsig_batch_vectors() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("solsig416").get("batch");
    let entries: Vec<_> = cases
        .get("entries")
        .list()
        .iter()
        .map(|entry| SignedMessage::parse(entry).unwrap())
        .collect();
    let weights: Vec<_> = cases
        .get("weights")
        .list()
        .iter()
        .map(|value| u128::from_le_bytes(hex(value.string()).try_into().unwrap()))
        .collect();
    let batch: Vec<_> = entries.iter().map(SignedMessage::batch_entry).collect();
    assert_eq!(verify_batch(&batch, &weights), Ok(()));
    for case in cases.get("invalid").list() {
        let index = small::<usize>(case, "index");
        let name = case.get("case").string();
        let result = SignedMessage::parse(case).and_then(|bad| {
            let mut batch = batch.clone();
            batch[index] = bad.batch_entry();
            verify_batch(&batch, &weights)
        });
        let expected = match name {
            "identity public key forgery" => Error::InvalidPublicKey,
            "changed scalar" => Error::VerificationFailed,
            _ => panic!("unknown batch rejection vector {name}"),
        };
        assert_eq!(result, Err(expected), "{name}");
    }

    assert_eq!(verify_batch(&[], &[]), Err(Error::EmptyBatch));
    assert_eq!(
        verify_batch(&batch[..1], &[]),
        Err(Error::BatchLengthMismatch)
    );
    assert_eq!(
        verify_batch(&batch[..1], &[0]),
        Err(Error::InvalidBatchWeight)
    );
    assert_eq!(verify_batch(&batch[..1], &[u128::MAX]), Ok(()));

    // Repeated valid entries still require all coefficients to be included.
    // These lengths cross the boundaries of the internal MSM chunks.
    let long_batch: Vec<_> = batch.into_iter().cycle().take(48).collect();
    let weights = [u128::MAX; 48];
    for count in [31, 32, 33, 48] {
        assert_eq!(
            verify_batch(&long_batch[..count], &weights[..count]),
            Ok(()),
            "{count} entries"
        );
    }
    let mut bad = long_batch.clone();
    bad[47].2 = b"modified final message";
    assert_eq!(verify_batch(&bad, &weights), Err(Error::VerificationFailed));
    let mut invalid_signature = *long_batch[47].3;
    invalid_signature.0[0] |= 1;
    bad[47] = long_batch[47];
    bad[47].3 = &invalid_signature;
    assert_eq!(verify_batch(&bad, &weights), Err(Error::InvalidSignature));
    let mut weights = weights;
    weights[47] = 0;
    assert_eq!(
        verify_batch(&long_batch, &weights),
        Err(Error::InvalidBatchWeight)
    );
}

#[test]
fn solsig_half_aggregation_vectors() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("solsig416").get("half_aggregation").list();
    for case in cases {
        let entries: Vec<_> = case
            .get("entries")
            .list()
            .iter()
            .map(|entry| SignedMessage::parse(entry).unwrap())
            .collect();
        let batch: Vec<_> = entries.iter().map(SignedMessage::batch_entry).collect();
        let mut commitments = vec![[0; WIDTH]; batch.len()];
        let response = aggregate_signatures(&batch, &mut commitments).unwrap();
        let expected: Vec<Bytes> = case
            .get("commitments")
            .list()
            .iter()
            .map(|value| hex(value.string()).try_into().unwrap())
            .collect();
        assert_eq!(commitments, expected);
        assert_eq!(response, bytes(case, "response"));
        let inputs: Vec<_> = entries.iter().map(SignedMessage::half_agg_entry).collect();
        assert_eq!(
            verify_half_aggregated(&inputs, &commitments, &response),
            Ok(())
        );
    }
}

#[test]
fn solsig_half_aggregation_rejections() {
    let vectors = Json::parse(VECTORS);
    let cases = vectors.get("solsig416").get("half_aggregation").list();
    let entries: Vec<_> = cases
        .last()
        .unwrap()
        .get("entries")
        .list()
        .iter()
        .map(|entry| SignedMessage::parse(entry).unwrap())
        .collect();
    let mut batch: Vec<_> = entries.iter().map(SignedMessage::batch_entry).collect();
    let inputs: Vec<_> = entries.iter().map(SignedMessage::half_agg_entry).collect();
    let mut commitments = vec![[0; WIDTH]; entries.len()];
    let response = aggregate_signatures(&batch, &mut commitments).unwrap();
    let last = entries.len() - 1;
    assert_eq!(aggregate_signatures(&[], &mut []), Err(Error::EmptyBatch));
    assert_eq!(
        verify_half_aggregated(&[], &[], &response),
        Err(Error::EmptyBatch)
    );
    assert_eq!(
        aggregate_signatures(&batch, &mut []),
        Err(Error::BatchLengthMismatch)
    );
    assert_eq!(
        verify_half_aggregated(&inputs, &commitments[..last], &response),
        Err(Error::BatchLengthMismatch)
    );

    let mut reordered_inputs = inputs.clone();
    let mut reordered_commitments = commitments.clone();
    reordered_inputs.swap(0, 1);
    reordered_commitments.swap(0, 1);
    assert_eq!(
        verify_half_aggregated(&reordered_inputs, &reordered_commitments, &response),
        Err(Error::VerificationFailed)
    );
    for replacement in [
        (inputs[0].0, inputs[last].1, inputs[last].2),
        (inputs[last].0, b"wrong context", inputs[last].2),
        (inputs[last].0, inputs[last].1, b"wrong message"),
    ] {
        let mut changed = inputs.clone();
        changed[last] = replacement;
        assert_eq!(
            verify_half_aggregated(&changed, &commitments, &response),
            Err(Error::VerificationFailed)
        );
    }

    let changed_response =
        (Scalar::from_canonical_bytes(&response).unwrap() + Scalar::ONE).to_bytes();
    assert_eq!(
        verify_half_aggregated(&inputs, &commitments, &changed_response),
        Err(Error::VerificationFailed)
    );
    let order: Bytes = bytes(&vectors, "n");
    let malleable = |s: Bytes| {
        let mut sum = [0; WIDTH];
        let mut carry = 0;
        for ((out, s_byte), n_byte) in sum.iter_mut().zip(s).zip(order) {
            carry += u16::from(s_byte) + u16::from(n_byte);
            *out = carry as u8;
            carry >>= 8;
        }
        sum
    };
    assert_eq!(
        verify_half_aggregated(&inputs, &commitments, &malleable(response)),
        Err(Error::InvalidSignature)
    );

    let oversized_context = [0; 256];
    let mut invalid_inputs = inputs.clone();
    invalid_inputs[last].1 = &oversized_context;
    assert_eq!(
        verify_half_aggregated(&invalid_inputs, &commitments, &response),
        Err(Error::InvalidContext)
    );
    let mut output = vec![[0; WIDTH]; entries.len()];
    batch[last].1 = &oversized_context;
    assert_eq!(
        aggregate_signatures(&batch, &mut output),
        Err(Error::InvalidContext)
    );

    let mut invalid_signature = entries[last].signature;
    let noncanonical = malleable(invalid_signature.0[WIDTH..].try_into().unwrap());
    invalid_signature.0[WIDTH..].copy_from_slice(&noncanonical);
    batch[last] = entries[last].batch_entry();
    batch[last].3 = &invalid_signature;
    assert_eq!(
        aggregate_signatures(&batch, &mut output),
        Err(Error::InvalidSignature)
    );
    assert_eq!(output, vec![[0; WIDTH]; entries.len()]);

    // Aggregation copies commitments without decoding them.
    let mut malformed_commitment = entries[last].signature;
    malformed_commitment.0[0] |= 1;
    batch[last].3 = &malformed_commitment;
    let invalid_response = aggregate_signatures(&batch, &mut output).unwrap();
    assert_eq!(output[last], malformed_commitment.0[..WIDTH]);
    assert_eq!(
        verify_half_aggregated(&inputs, &output, &invalid_response),
        Err(Error::InvalidSignature)
    );
}
