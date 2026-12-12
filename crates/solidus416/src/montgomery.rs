//! X416 scalar multiplication, Diffie-Hellman, and Elligator-2.

use core::fmt;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

use crate::{EdwardsPoint, FieldElement, Scalar, edwards::dispatch_hardware};

const A: FieldElement = FieldElement::from_u64(179502);
const Q4_U: FieldElement = FieldElement::MINUS_ONE;
const Q4_V: FieldElement = FieldElement([
    0xf9a165980c711,
    0x18ddb862340d3,
    0x97c1ddeaca3ac,
    0x11e6e13200312,
    0xd207b6ef8b248,
    0x56094b157a2d9,
    0x8ca6416e2afcc,
    0x6b842b66e9d9a,
]);

/// The little-endian encoding of the X416 basepoint's u-coordinate, `2`.
pub const X416_BASEPOINT_BYTES: [u8; 52] = {
    let mut bytes = [0; 52];
    bytes[0] = 2;
    bytes
};

/// A Montgomery u-coordinate encoded as 52 little-endian bytes.
///
/// Equality compares the stored bytes. Scalar multiplication interprets them
/// modulo the field prime.
#[derive(Clone, Copy, Zeroize)]
pub struct MontgomeryPoint(pub [u8; 52]);

impl MontgomeryPoint {
    /// Clamps the scalar and multiplies this point by it using X416.
    pub fn mul_clamped(&self, scalar: &[u8; 52]) -> Self {
        Self(x416(scalar, &self.0))
    }

    /// Multiplies this point by a raw 416-bit little-endian integer.
    ///
    /// Use [`diffie_hellman`] for X416 key agreement.
    pub fn mul_unclamped(&self, scalar: &[u8; 52]) -> Self {
        Self(ladder(scalar, &self.0))
    }
}

impl fmt::Debug for MontgomeryPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("MontgomeryPoint(..)")
    }
}

impl ConstantTimeEq for MontgomeryPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for MontgomeryPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut bytes = [0; 52];
        let mut i = 0;
        while i < 52 {
            bytes[i] = u8::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(bytes)
    }
}

impl PartialEq for MontgomeryPoint {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for MontgomeryPoint {}

/// Performs the differential addition and doubling in RFC 7748 §5.
/// Returns the updated projective coordinates `(x2, z2, x3, z3)`.
pub(crate) fn ladder_step(
    x1: &FieldElement,
    x2: &FieldElement,
    z2: &FieldElement,
    x3: &FieldElement,
    z3: &FieldElement,
) -> (FieldElement, FieldElement, FieldElement, FieldElement) {
    let a = x2 + z2;
    let aa = a.square();
    let b = x2 - z2;
    let bb = b.square();
    let e = aa - bb;
    let c = x3 + z3;
    let d = x3 - z3;
    let da = d * a;
    let cb = c * b;
    let x3 = (da + cb).square();
    let z3 = x1 * (da - cb).square();
    let x2 = aa * bb;
    let z2 = e * (aa + e.mul_small(44875));
    (x2, z2, x3, z3)
}

fn clamp(scalar: &[u8; 52]) -> Zeroizing<[u8; 52]> {
    let mut clamped = Zeroizing::new(*scalar);
    clamped[0] &= 0xfc;
    clamped[51] |= 0x80;
    clamped
}

/// Computes X416 and returns the canonical little-endian u-coordinate.
///
/// The scalar is clamped internally, and `u` is decoded modulo the field prime.
/// Use [`diffie_hellman`] when the all-zero result must be rejected.
pub fn x416(scalar: &[u8; 52], u: &[u8; 52]) -> [u8; 52] {
    ladder(&clamp(scalar), u)
}

fn ladder(scalar: &[u8; 52], u: &[u8; 52]) -> [u8; 52] {
    #[cfg(any(feature = "ifma", feature = "asm"))]
    if let Some(output) = hw::ladder(scalar, u) {
        return output;
    }

    let x1 = FieldElement::from_bytes_mod_p(u);
    let mut x2 = Zeroizing::new(FieldElement::ONE);
    let mut z2 = Zeroizing::new(FieldElement::ZERO);
    let mut x3 = Zeroizing::new(x1);
    let mut z3 = Zeroizing::new(FieldElement::ONE);
    let mut swap = 0u8;

    let mut t = 416usize;
    while t != 0 {
        t -= 1;
        let bit = (scalar[t >> 3] >> (t & 7)) & 1;
        let choice = Choice::from(swap ^ bit);
        FieldElement::conditional_swap(&mut x2, &mut x3, choice);
        FieldElement::conditional_swap(&mut z2, &mut z3, choice);
        swap = bit;

        (*x2, *z2, *x3, *z3) = ladder_step(&x1, &x2, &z2, &x3, &z3);
    }

    let choice = Choice::from(swap);
    swap.zeroize();
    FieldElement::conditional_swap(&mut x2, &mut x3, choice);
    FieldElement::conditional_swap(&mut z2, &mut z3, choice);
    (*x2 * z2.invert()).to_bytes()
}

/// Computes X416 with the standard basepoint.
pub fn x416_base(secret: &[u8; 52]) -> [u8; 52] {
    let clamped = dispatch_hardware!(hw::x416_base(secret), clamp(secret));
    let k = Zeroizing::new(Scalar::from_bytes_mod_order(&clamped));
    let (u, _) = EdwardsPoint::mul_base(&k).to_montgomery_affine();
    u.to_bytes()
}

/// An X416 Diffie-Hellman shared secret with constant-time equality and redacted `Debug`.
///
/// This type is `Copy` for compatibility with `subtle::CtOption` and
/// `subtle::ConditionallySelectable`. Wrap it in `zeroize::Zeroizing` to erase
/// it on drop, or call `Zeroize::zeroize` to erase it explicitly.
#[derive(Clone, Copy, Zeroize)]
pub struct SharedSecret([u8; 52]);

impl SharedSecret {
    /// Borrows the 52-byte shared secret.
    pub const fn as_bytes(&self) -> &[u8; 52] {
        &self.0
    }

    /// Returns a copy of the 52-byte shared secret.
    pub const fn to_bytes(&self) -> [u8; 52] {
        self.0
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SharedSecret(..)")
    }
}

impl ConstantTimeEq for SharedSecret {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for SharedSecret {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut bytes = [0; 52];
        let mut i = 0;
        while i < 52 {
            bytes[i] = u8::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(bytes)
    }
}

impl PartialEq for SharedSecret {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for SharedSecret {}

/// Computes an X416 shared secret and rejects an all-zero result in constant time.
pub fn diffie_hellman(secret: &[u8; 52], peer_public: &MontgomeryPoint) -> CtOption<SharedSecret> {
    let shared = Zeroizing::new(x416(secret, &peer_public.0));
    CtOption::new(SharedSecret(*shared), !shared.ct_eq(&[0; 52]))
}

/// Decodes an Elligator-2 representative to a canonical Montgomery u-coordinate.
///
/// Representatives are reduced modulo `p`. Both signs give the same point.
pub fn ell2_decode(rep: &[u8; 52]) -> MontgomeryPoint {
    dispatch_hardware!(hw::ell2_decode(rep));
    let r = FieldElement::from_bytes_mod_p(rep);
    let denominator = FieldElement::ONE - r.square();
    let u1 = -A * denominator.invert(); // A zero denominator gives u1 = 0.
    let rhs = u1 * (u1.square() + A * u1 + FieldElement::ONE);
    let (square, _) = FieldElement::sqrt_ratio_m1(&rhs, &FieldElement::ONE);
    let u = FieldElement::conditional_select(&(-u1 - A), &u1, square);
    MontgomeryPoint(u.to_bytes())
}

/// Encodes a Montgomery point as the even Elligator-2 representative, if one exists.
///
/// `v_is_neg` is the least significant bit of the canonical v-coordinate.
/// The input must be on the Montgomery curve. The coordinates `0` and `-A`
/// have no representative under this inverse.
pub fn ell2_encode(u: &FieldElement, v_is_neg: Choice) -> CtOption<[u8; 52]> {
    let (valid, r) = dispatch_hardware!(hw::encode(u, v_is_neg), ell2_encode_field(u, v_is_neg));
    CtOption::new(r.to_bytes(), valid)
}

fn ell2_encode_field(u: &FieldElement, v_is_neg: Choice) -> (Choice, FieldElement) {
    let u_plus_a = *u + A;
    let numerator = FieldElement::conditional_select(&u_plus_a, u, v_is_neg);
    let denominator = FieldElement::conditional_select(u, &u_plus_a, v_is_neg);
    let (square, mut r) = FieldElement::sqrt_ratio_m1(&numerator, &denominator);
    let valid = square & !u.is_zero() & !u_plus_a.is_zero();
    r.conditional_assign(&FieldElement::ZERO, !valid);
    (valid, r)
}

// Adds either sign of Q4 using the shared inverse of u + 1.
fn add_q4(
    u: &FieldElement,
    v: &FieldElement,
    inv_u_plus_one: &FieldElement,
    q_v: &FieldElement,
    infinity: Choice,
) -> [FieldElement; 2] {
    let slope = (v - q_v) * inv_u_plus_one;
    let shifted_u = slope.square() - A - u - Q4_U;
    let shifted_v = slope * (u - shifted_u) - v;
    [
        FieldElement::conditional_select(&shifted_u, &Q4_U, infinity),
        FieldElement::conditional_select(&shifted_v, q_v, infinity),
    ]
}

/// Encodes an X416 secret's public point in a tweak-selected torsion coset.
///
/// Sample a fresh secret on failure. Sample the low four tweak bits uniformly
/// to choose the torsion coset (`0..3`), representative sign (bit 2), and
/// prime-order point negation (bit 3). Higher bits are ignored.
pub fn ell2_encode_stealth(secret: &[u8; 52], tweak: u8) -> CtOption<[u8; 52]> {
    let clamped = clamp(secret);
    let k = Zeroizing::new(Scalar::from_bytes_mod_order(&clamped));
    let point = dispatch_hardware!(hw::stealth(&k, tweak), EdwardsPoint::mul_base(&k));
    let (mut u, mut v) = point.to_montgomery_affine();
    let neg_v = -v;
    let neg_p = Choice::from((tweak >> 3) & 1);
    v = FieldElement::conditional_select(&v, &neg_v, neg_p);
    let infinity = k.is_zero();

    // Neither denominator vanishes for a nonidentity prime-order point.
    let u_plus_one = u + FieldElement::ONE;
    let inv_product = (u * u_plus_one).invert();
    let inv_u = u_plus_one * inv_product;
    let inv_u_plus_one = u * inv_product;
    let shifts = [
        add_q4(&u, &v, &inv_u_plus_one, &Q4_V, infinity),
        [inv_u, -v * inv_u.square()],
        add_q4(&u, &v, &inv_u_plus_one, &(-Q4_V), infinity),
    ];

    let coset = tweak & 3;
    let mut i = 0usize;
    while i < shifts.len() {
        let choice = coset.ct_eq(&(i as u8 + 1));
        u = FieldElement::conditional_select(&u, &shifts[i][0], choice);
        v = FieldElement::conditional_select(&v, &shifts[i][1], choice);
        i += 1;
    }

    let (encodable, r) = ell2_encode_field(&u, v.is_negative());
    let valid = encodable & !(infinity & coset.ct_eq(&0));
    let neg_r = -r;
    let sign = Choice::from((tweak >> 2) & 1);
    let signed = FieldElement::conditional_select(&r, &neg_r, sign);
    CtOption::new(signed.to_bytes(), valid)
}

impl core::hash::Hash for MontgomeryPoint {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl AsRef<[u8]> for MontgomeryPoint {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

#[cfg(any(feature = "ifma", feature = "asm"))]
mod hw {
    use super::*;

    pub(super) fn ladder(scalar: &[u8; 52], u: &[u8; 52]) -> Option<[u8; 52]> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(solidus416_ifma::montgomery::ladder(scalar, u));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(backend.ladder(scalar, u));
        }
        let _ = (scalar, u);
        None
    }

    pub(super) fn x416_base(secret: &[u8; 52]) -> Option<[u8; 52]> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(solidus416_ifma::x416_base(secret));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(backend.x416_base(secret));
        }
        let _ = secret;
        None
    }

    pub(super) fn ell2_decode(rep: &[u8; 52]) -> Option<MontgomeryPoint> {
        // Single-element Elligator-2 is dominated by serial inversion and
        // invsqrt chains, where scalar BMI2+ADX+AVX2 assembly outperforms IFMA.
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            return Some(MontgomeryPoint(backend.ell2_decode_bytes(rep)));
        }
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            return Some(MontgomeryPoint(solidus416_ifma::ell2_decode_bytes(rep)));
        }
        let _ = rep;
        None
    }

    pub(super) fn encode(u: &FieldElement, v_is_neg: Choice) -> Option<CtOption<[u8; 52]>> {
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            let (r, valid) = backend.ell2_encode_bytes(&u.to_bytes(), v_is_neg);
            return Some(CtOption::new(r, valid));
        }
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            let (r, valid) = solidus416_ifma::ell2_encode_bytes(&u.to_bytes(), v_is_neg);
            return Some(CtOption::new(r, valid));
        }
        let _ = (u, v_is_neg);
        None
    }

    pub(super) fn stealth(k: &Scalar, tweak: u8) -> Option<CtOption<[u8; 52]>> {
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            let bytes = Zeroizing::new(k.to_bytes());
            let (r, valid) = solidus416_ifma::ell2_encode_stealth_bytes(&bytes, k.is_zero(), tweak);
            return Some(CtOption::new(r, valid));
        }
        #[cfg(feature = "asm")]
        if let Some(backend) = solidus416_asm::AsmBackend::detect() {
            let bytes = Zeroizing::new(k.to_bytes());
            let (r, valid) = backend.ell2_encode_stealth_bytes(&bytes, k.is_zero(), tweak);
            return Some(CtOption::new(r, valid));
        }
        let _ = (k, tweak);
        None
    }
}
