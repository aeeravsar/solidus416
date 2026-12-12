//! Prime-order Schnorr signatures with deterministic and hedged signing,
//! batch verification, and non-interactive half-aggregation.

use crate::{CompressedSolidus, Scalar, SolidusPoint, shake256::Shake256, solidus::MsmTerms};
use core::fmt;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

const KEY_TAG: &[u8] = b"Solidus416/key";
const NONCE_TAG: &[u8] = b"Solidus416/nonce";
const HEDGED_NONCE_TAG: &[u8] = b"Solidus416/hedged-nonce";
const CHALLENGE_TAG: &[u8] = b"Solidus416/challenge";
const HALF_AGG_TRANSCRIPT_TAG: &[u8] = b"Solidus416/half-agg-transcript";
const HALF_AGG_WEIGHT_TAG: &[u8] = b"Solidus416/half-agg-weight";

/// An expanded signing key that is zeroized on drop.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct SigningKey {
    scalar: Scalar,
    prefix: [u8; 52],
    #[zeroize(skip)]
    public: VerifyingKey,
}

/// A canonical encoding and its decoded non-identity Solidus416 point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VerifyingKey {
    point: SolidusPoint,
    bytes: [u8; 52],
}

/// A 104-byte SolSig416 signature encoding.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Zeroize)]
pub struct Signature(pub [u8; 104]);

/// A public key, context, message, and signature for batch verification.
pub type BatchEntry<'a> = (&'a VerifyingKey, &'a [u8], &'a [u8], &'a Signature);

/// A public key, context, and message for half-aggregate verification.
pub type HalfAggEntry<'a> = (&'a VerifyingKey, &'a [u8], &'a [u8]);

/// An error encountered when creating a key, signing, or verifying.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// The public key encoding is invalid or represents the identity.
    InvalidPublicKey,
    /// A signature component is invalid or the derived nonce is zero.
    InvalidSignature,
    /// The context is longer than 255 bytes.
    InvalidContext,
    /// A batch weight is zero.
    InvalidBatchWeight,
    /// The entry count differs from the weight or commitment count.
    BatchLengthMismatch,
    /// The batch contains no entries.
    EmptyBatch,
    /// The verification equation failed.
    VerificationFailed,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidPublicKey => "invalid SolSig416 public key",
            Self::InvalidSignature => "invalid SolSig416 signature",
            Self::InvalidContext => "SolSig416 context exceeds 255 bytes",
            Self::InvalidBatchWeight => "SolSig416 batch weight is zero",
            Self::BatchLengthMismatch => {
                "SolSig416 batch entry count differs from weight or commitment count"
            }
            Self::EmptyBatch => "SolSig416 batch is empty",
            Self::VerificationFailed => "SolSig416 verification failed",
        })
    }
}

impl core::error::Error for Error {}

impl fmt::Debug for SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SigningKey(..)")
    }
}

impl SigningKey {
    /// Derives a signing key from a 52-byte seed in constant time.
    ///
    /// Rejects a zero secret scalar (`Choice(0)`), which occurs with probability `2^-414`.
    pub fn from_bytes(seed: &[u8; 52]) -> CtOption<Self> {
        let mut shake = Shake256::new();
        shake.update(seed);
        let mut hash = Zeroizing::new([0; 156]);
        shake.finalize_xof_dst(KEY_TAG, &mut hash);

        let wide = Zeroizing::new(first_104(&hash));
        let a = Zeroizing::new(Scalar::from_bytes_mod_order_wide(&wide));
        let valid = !a.is_zero();
        let point = Zeroizing::new(SolidusPoint::mul_base(&a));
        let encoded = point.compress().0;
        let prefix = mask_prefix(&hash, valid);
        let public_bytes = mask_bytes_52(&encoded, valid);
        let key = Self {
            scalar: Scalar::conditional_select(&Scalar::ZERO, &a, valid),
            prefix,
            public: VerifyingKey {
                point: CompressedSolidus(public_bytes)
                    .decompress()
                    .unwrap_or(SolidusPoint::IDENTITY),
                bytes: public_bytes,
            },
        };
        CtOption::new(key, valid)
    }

    /// Returns this signing key's public key.
    pub const fn verifying_key(&self) -> VerifyingKey {
        self.public
    }

    /// Signs a message deterministically with an empty context in constant time.
    ///
    /// Returns none only if the derived nonce or secret scalar is zero.
    pub fn sign(&self, msg: &[u8]) -> CtOption<Signature> {
        let mut nonce = Shake256::new();
        nonce.update(&self.prefix);
        self.sign_inner(msg, &[], [0], nonce, NONCE_TAG)
    }

    /// Signs a message deterministically with a context of at most 255 bytes.
    ///
    /// Returns `Err(Error::InvalidContext)` if `ctx.len() > 255`.
    pub fn sign_with_context(&self, msg: &[u8], ctx: &[u8]) -> Result<CtOption<Signature>, Error> {
        let ctx_len = context_len(ctx)?;
        let mut nonce = Shake256::new();
        nonce.update(&self.prefix);
        Ok(self.sign_inner(msg, ctx, ctx_len, nonce, NONCE_TAG))
    }

    /// Signs a message with 52 fresh random bytes and an empty context in constant time.
    ///
    /// Returns none only if the derived nonce or secret scalar is zero.
    pub fn sign_hedged(&self, msg: &[u8], aux: &[u8; 52]) -> CtOption<Signature> {
        let mut nonce = Shake256::new();
        nonce.update(&self.prefix);
        nonce.update(aux);
        self.sign_inner(msg, &[], [0], nonce, HEDGED_NONCE_TAG)
    }

    /// Signs with 52 fresh random bytes and a context of at most 255 bytes.
    ///
    /// Returns `Err(Error::InvalidContext)` if `ctx.len() > 255`.
    pub fn sign_hedged_with_context(
        &self,
        msg: &[u8],
        ctx: &[u8],
        aux: &[u8; 52],
    ) -> Result<CtOption<Signature>, Error> {
        let ctx_len = context_len(ctx)?;
        let mut nonce = Shake256::new();
        nonce.update(&self.prefix);
        nonce.update(aux);
        Ok(self.sign_inner(msg, ctx, ctx_len, nonce, HEDGED_NONCE_TAG))
    }

    fn sign_inner(
        &self,
        msg: &[u8],
        ctx: &[u8],
        ctx_len: [u8; 1],
        mut nonce: Shake256,
        nonce_tag: &[u8],
    ) -> CtOption<Signature> {
        nonce.update(&self.public.bytes);
        nonce.update(&ctx_len);
        nonce.update(ctx);
        nonce.update(msg);
        let mut hash = Zeroizing::new([0; 104]);
        nonce.finalize_xof_dst(nonce_tag, &mut hash);
        let r = Zeroizing::new(Scalar::from_bytes_mod_order_wide(&hash));
        let r_point = Zeroizing::new(SolidusPoint::mul_base(&r));
        let encoded_r = r_point.compress().0;
        let c = challenge(&encoded_r, &self.public.bytes, msg, ctx, ctx_len);
        let ca = Zeroizing::new(Scalar::mul(&c, &self.scalar));
        let s = Scalar::add(&r, &ca);
        let scalar_bytes = s.to_bytes();
        let valid = !(r.is_zero() | self.scalar.is_zero());
        let mut bytes = [0; 104];
        let mut i = 0;
        while i < 52 {
            bytes[i] = u8::conditional_select(&0, &encoded_r[i], valid);
            bytes[52 + i] = u8::conditional_select(&0, &scalar_bytes[i], valid);
            i += 1;
        }
        CtOption::new(Signature(bytes), valid)
    }
}

impl VerifyingKey {
    /// Decodes a canonical Solidus416 public key and rejects the identity.
    pub fn from_bytes(bytes: &[u8; 52]) -> Result<Self, Error> {
        let decoded = CompressedSolidus(*bytes).decompress();
        if !bool::from(decoded.is_some()) {
            return Err(Error::InvalidPublicKey);
        }
        let point = decoded.unwrap_or(SolidusPoint::IDENTITY);
        if bool::from(SolidusPoint::ct_eq(&point, &SolidusPoint::IDENTITY)) {
            return Err(Error::InvalidPublicKey);
        }
        Ok(Self {
            point,
            bytes: *bytes,
        })
    }

    /// Constructs a public key from a Solidus416 point and rejects the identity.
    pub fn from_point(point: SolidusPoint) -> Result<Self, Error> {
        if bool::from(SolidusPoint::ct_eq(&point, &SolidusPoint::IDENTITY)) {
            return Err(Error::InvalidPublicKey);
        }
        Ok(Self {
            point,
            bytes: point.compress().to_bytes(),
        })
    }

    /// Borrows the canonical public key encoding.
    pub const fn as_bytes(&self) -> &[u8; 52] {
        &self.bytes
    }

    /// Returns the canonical public key encoding.
    pub const fn to_bytes(&self) -> [u8; 52] {
        self.bytes
    }

    /// Returns the decoded public key point.
    pub const fn as_point(&self) -> SolidusPoint {
        self.point
    }

    /// Verifies a signature over a message with an empty context.
    pub fn verify(&self, msg: &[u8], signature: &Signature) -> Result<(), Error> {
        self.verify_with_context(msg, &[], signature)
    }

    /// Verifies a signature with a context of at most 255 bytes.
    ///
    /// The verification transcript is processed in variable time.
    pub fn verify_with_context(
        &self,
        msg: &[u8],
        ctx: &[u8],
        signature: &Signature,
    ) -> Result<(), Error> {
        let (r, s, c) = verification_terms(self, msg, ctx, signature)?;
        let expected_r = SolidusPoint::vartime_double_scalar_mul_basepoint(&-c, &self.point, &s);
        if bool::from(expected_r.ct_eq(&r)) {
            Ok(())
        } else {
            Err(Error::VerificationFailed)
        }
    }
}

impl Signature {
    /// Wraps an encoding whose components are checked during verification.
    pub const fn from_bytes(bytes: &[u8; 104]) -> Self {
        Self(*bytes)
    }

    /// Encodes a compressed commitment and a canonical response scalar.
    /// The commitment is checked during verification.
    pub fn from_components(r: CompressedSolidus, s: Scalar) -> Self {
        let commitment = r.as_bytes();
        let response = s.to_bytes();
        let mut bytes = [0; 104];
        let mut i = 0;
        while i < 52 {
            bytes[i] = commitment[i];
            bytes[52 + i] = response[i];
            i += 1;
        }
        Self(bytes)
    }

    /// Borrows the signature encoding.
    pub const fn as_bytes(&self) -> &[u8; 104] {
        &self.0
    }

    /// Returns the signature encoding.
    pub const fn to_bytes(&self) -> [u8; 104] {
        self.0
    }
}

impl ConstantTimeEq for Signature {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.as_slice().ct_eq(other.0.as_slice())
    }
}

impl ConditionallySelectable for Signature {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut bytes = [0; 104];
        let mut i = 0;
        while i < 104 {
            bytes[i] = u8::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(bytes)
    }
}

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsRef<[u8]> for VerifyingKey {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

/// Verifies a nonempty batch with one independent, uniform, nonzero weight per entry.
///
/// Generate fresh random weights after fixing the batch. This check runs in
/// variable time.
pub fn verify_batch(entries: &[BatchEntry<'_>], weights: &[u128]) -> Result<(), Error> {
    if entries.is_empty() {
        return Err(Error::EmptyBatch);
    }
    if entries.len() != weights.len() {
        return Err(Error::BatchLengthMismatch);
    }
    let mut i = 0;
    while i < weights.len() {
        if weights[i] == 0 {
            return Err(Error::InvalidBatchWeight);
        }
        i += 1;
    }

    let mut terms = BatchTerms {
        entries,
        weights,
        index: 0,
        base_scalar: Scalar::ZERO,
        pending_key: None,
        #[cfg(feature = "ifma")]
        commitments: BatchCommitments::new(),
    };
    let residual = SolidusPoint::vartime_multiscalar_mul_from(&mut terms, entries.len() * 2)?;
    let residual = residual + SolidusPoint::mul_base(&terms.base_scalar);
    if bool::from(residual.ct_eq(&SolidusPoint::IDENTITY)) {
        Ok(())
    } else {
        Err(Error::VerificationFailed)
    }
}

struct BatchTerms<'a> {
    entries: &'a [BatchEntry<'a>],
    weights: &'a [u128],
    index: usize,
    base_scalar: Scalar,
    pending_key: Option<(Scalar, SolidusPoint)>,
    #[cfg(feature = "ifma")]
    commitments: BatchCommitments,
}

impl MsmTerms for BatchTerms<'_> {
    type Error = Error;

    fn next_term(&mut self) -> Result<Option<(Scalar, SolidusPoint)>, Error> {
        if let Some(term) = self.pending_key.take() {
            return Ok(Some(term));
        }
        if self.index == self.entries.len() {
            return Ok(None);
        }

        let terms = self.entry_terms()?;
        self.base_scalar += terms.base_scalar;
        self.pending_key = Some((terms.key_scalar, terms.key_point));
        self.index += 1;
        Ok(Some((terms.commitment_scalar, -terms.commitment_point)))
    }
}

pub(crate) struct BatchEntryTerms {
    pub(crate) base_scalar: Scalar,
    pub(crate) key_scalar: Scalar,
    pub(crate) key_point: SolidusPoint,
    pub(crate) commitment_scalar: Scalar,
    pub(crate) commitment_point: SolidusPoint,
}

pub(crate) fn batch_entry_terms(
    key: &VerifyingKey,
    msg: &[u8],
    ctx: &[u8],
    signature: &Signature,
    weight: u128,
) -> Result<BatchEntryTerms, Error> {
    let (r, s, c) = verification_terms(key, msg, ctx, signature)?;
    let mut weight_bytes = [0; 52];
    let weight_le = weight.to_le_bytes();
    let mut i = 0;
    while i < 16 {
        weight_bytes[i] = weight_le[i];
        i += 1;
    }
    let z = Scalar::from_bytes_mod_order(&weight_bytes);
    Ok(BatchEntryTerms {
        base_scalar: z * s,
        key_scalar: -(z * c),
        key_point: key.point,
        commitment_scalar: -z,
        commitment_point: r,
    })
}

/// Half-aggregates a nonempty batch, returning the canonical response scalar.
///
/// The caller provides one output commitment per entry. This checks contexts
/// and response encodings, then copies the commitments in input order. It
/// performs no elliptic-curve operations. Use [`verify_half_aggregated`] to
/// verify the resulting aggregate.
pub fn aggregate_signatures(
    entries: &[BatchEntry<'_>],
    out_r: &mut [[u8; 52]],
) -> Result<[u8; 52], Error> {
    check_batch_lengths(entries.len(), out_r.len())?;
    let mut shake = half_agg_transcript(entries.len());
    let mut i = 0;
    while i < entries.len() {
        let (key, ctx, msg, signature) = entries[i];
        let r = signature_commitment(signature);
        half_agg_transcript_entry(&mut shake, key, ctx, msg, &r)?;
        i += 1;
    }
    let mut transcript = [0; 64];
    shake.finalize_xof_dst(HALF_AGG_TRANSCRIPT_TAG, &mut transcript);

    let mut sum = Scalar::ZERO;
    i = 0;
    while i < entries.len() {
        let (_, _, _, signature) = entries[i];
        let s = signature_response(signature)?;
        let z = half_agg_weight(&transcript, i);
        sum += z * s;
        i += 1;
    }

    i = 0;
    while i < entries.len() {
        let (_, _, _, signature) = entries[i];
        out_r[i] = signature_commitment(signature);
        i += 1;
    }
    Ok(sum.to_bytes())
}

/// Verifies a nonempty half-aggregate in variable time.
///
/// Provide public keys, contexts, messages, and commitments in aggregation order.
pub fn verify_half_aggregated(
    entries: &[HalfAggEntry<'_>],
    r_encodings: &[[u8; 52]],
    s_agg: &[u8; 52],
) -> Result<(), Error> {
    check_batch_lengths(entries.len(), r_encodings.len())?;
    let s = decode_response(s_agg)?;
    let mut shake = half_agg_transcript(entries.len());
    let mut i = 0;
    while i < entries.len() {
        let (key, ctx, msg) = entries[i];
        let r = &r_encodings[i];
        half_agg_transcript_entry(&mut shake, key, ctx, msg, r)?;
        i += 1;
    }
    let mut transcript = [0; 64];
    shake.finalize_xof_dst(HALF_AGG_TRANSCRIPT_TAG, &mut transcript);

    let mut terms = HalfAggTerms {
        entries,
        r_encodings,
        transcript,
        index: 0,
        pending_key: None,
        #[cfg(feature = "ifma")]
        commitments: BatchCommitments::new(),
    };
    let residual = SolidusPoint::vartime_multiscalar_mul_from(&mut terms, entries.len() * 2)?;
    // The generator has its own fixed-base multiplication table.
    let residual = residual + SolidusPoint::mul_base(&s);
    if bool::from(residual.ct_eq(&SolidusPoint::IDENTITY)) {
        Ok(())
    } else {
        Err(Error::VerificationFailed)
    }
}

struct HalfAggTerms<'a> {
    entries: &'a [HalfAggEntry<'a>],
    r_encodings: &'a [[u8; 52]],
    transcript: [u8; 64],
    index: usize,
    pending_key: Option<(Scalar, SolidusPoint)>,
    #[cfg(feature = "ifma")]
    commitments: BatchCommitments,
}

impl MsmTerms for HalfAggTerms<'_> {
    type Error = Error;

    fn next_term(&mut self) -> Result<Option<(Scalar, SolidusPoint)>, Error> {
        if let Some(term) = self.pending_key.take() {
            return Ok(Some(term));
        }
        if self.index == self.entries.len() {
            return Ok(None);
        }

        let (key, ctx, msg) = self.entries[self.index];
        // The transcript already checked every context in input order.
        let z = half_agg_weight(&self.transcript, self.index);
        let (r, weighted_challenge) = self.entry_terms(key, ctx, msg, z)?;
        self.pending_key = Some((-weighted_challenge, key.point));
        self.index += 1;
        Ok(Some((-z, r)))
    }
}

fn check_batch_lengths(entries: usize, commitments: usize) -> Result<(), Error> {
    if entries == 0 {
        return Err(Error::EmptyBatch);
    }
    if entries != commitments {
        return Err(Error::BatchLengthMismatch);
    }
    Ok(())
}

fn half_agg_transcript(count: usize) -> Shake256 {
    let mut shake = Shake256::new();
    let count_bytes = (count as u64).to_le_bytes();
    shake.update(&count_bytes);
    shake
}

fn half_agg_transcript_entry(
    shake: &mut Shake256,
    key: &VerifyingKey,
    ctx: &[u8],
    msg: &[u8],
    r: &[u8; 52],
) -> Result<(), Error> {
    let ctx_len = context_len(ctx)?;
    let msg_len = (msg.len() as u64).to_le_bytes();
    shake.update(&key.bytes);
    shake.update(r);
    shake.update(&ctx_len);
    shake.update(ctx);
    shake.update(&msg_len);
    shake.update(msg);
    Ok(())
}

fn half_agg_weight(transcript: &[u8; 64], index: usize) -> Scalar {
    let mut shake = Shake256::new();
    shake.update(transcript);
    let index_bytes = (index as u64).to_le_bytes();
    shake.update(&index_bytes);
    let mut wide = [0; 104];
    shake.finalize_xof_dst(HALF_AGG_WEIGHT_TAG, &mut wide);
    Scalar::from_bytes_mod_order_wide(&wide)
}

fn half_agg_entry_terms(
    key: &VerifyingKey,
    ctx: &[u8],
    msg: &[u8],
    r_bytes: &[u8; 52],
    z: Scalar,
) -> Result<(SolidusPoint, Scalar), Error> {
    let ctx_len = context_len(ctx)?;
    let r = decode_commitment(r_bytes)?;
    let c = challenge(r_bytes, &key.bytes, msg, ctx, ctx_len);
    Ok((r, z * c))
}

fn first_104(hash: &[u8; 156]) -> [u8; 104] {
    let mut wide = [0; 104];
    let mut i = 0;
    while i < 104 {
        wide[i] = hash[i];
        i += 1;
    }
    wide
}

fn mask_prefix(hash: &[u8; 156], valid: Choice) -> [u8; 52] {
    let mut out = [0; 52];
    let mut i = 0;
    while i < 52 {
        out[i] = u8::conditional_select(&0, &hash[104 + i], valid);
        i += 1;
    }
    out
}

fn mask_bytes_52(bytes: &[u8; 52], valid: Choice) -> [u8; 52] {
    let mut out = [0; 52];
    let mut i = 0;
    while i < 52 {
        out[i] = u8::conditional_select(&0, &bytes[i], valid);
        i += 1;
    }
    out
}

fn context_len(ctx: &[u8]) -> Result<[u8; 1], Error> {
    if ctx.len() > u8::MAX as usize {
        return Err(Error::InvalidContext);
    }
    Ok([ctx.len() as u8])
}

fn challenge(r: &[u8; 52], pk: &[u8; 52], msg: &[u8], ctx: &[u8], ctx_len: [u8; 1]) -> Scalar {
    let mut shake = Shake256::new();
    shake.update(r);
    shake.update(pk);
    shake.update(&ctx_len);
    shake.update(ctx);
    shake.update(msg);
    let mut hash = [0; 104];
    shake.finalize_xof_dst(CHALLENGE_TAG, &mut hash);
    Scalar::from_bytes_mod_order_wide(&hash)
}

fn signature_commitment(signature: &Signature) -> [u8; 52] {
    let mut bytes = [0; 52];
    let mut i = 0;
    while i < 52 {
        bytes[i] = signature.0[i];
        i += 1;
    }
    bytes
}

fn signature_response(signature: &Signature) -> Result<Scalar, Error> {
    let mut bytes = [0; 52];
    let mut i = 0;
    while i < 52 {
        bytes[i] = signature.0[52 + i];
        i += 1;
    }
    decode_response(&bytes)
}

fn decode_commitment(bytes: &[u8; 52]) -> Result<SolidusPoint, Error> {
    let decoded = CompressedSolidus(*bytes).decompress();
    if bool::from(decoded.is_some()) {
        Ok(decoded.unwrap_or(SolidusPoint::IDENTITY))
    } else {
        Err(Error::InvalidSignature)
    }
}

fn decode_response(bytes: &[u8; 52]) -> Result<Scalar, Error> {
    let decoded = Scalar::from_canonical_bytes(bytes);
    if bool::from(decoded.is_some()) {
        Ok(decoded.unwrap_or(Scalar::ZERO))
    } else {
        Err(Error::InvalidSignature)
    }
}

fn verification_terms(
    key: &VerifyingKey,
    msg: &[u8],
    ctx: &[u8],
    signature: &Signature,
) -> Result<(SolidusPoint, Scalar, Scalar), Error> {
    let ctx_len = context_len(ctx)?;
    let r_bytes = signature_commitment(signature);
    let r = decode_commitment(&r_bytes)?;
    let s = signature_response(signature)?;
    let c = challenge(&r_bytes, &key.bytes, msg, ctx, ctx_len);
    Ok((r, s, c))
}

impl BatchTerms<'_> {
    fn entry_terms(&mut self) -> Result<BatchEntryTerms, Error> {
        let (key, ctx, msg, signature) = self.entries[self.index];
        let weight = self.weights[self.index];
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            let ctx_len = context_len(ctx)?;
            let r = self.commitments.get(self.index, self.entries.len(), |i| {
                signature_commitment(self.entries[i].3)
            })?;
            let s = signature_response(signature)?;
            let c = challenge(
                &signature_commitment(signature),
                &key.bytes,
                msg,
                ctx,
                ctx_len,
            );
            let z = Scalar([weight as u64, (weight >> 64) as u64, 0, 0, 0, 0, 0]);
            return Ok(BatchEntryTerms {
                base_scalar: z * s,
                key_scalar: -(z * c),
                key_point: key.point,
                commitment_scalar: z,
                commitment_point: r,
            });
        }
        let mut terms = batch_entry_terms(key, msg, ctx, signature, weight)?;
        terms.commitment_scalar = -terms.commitment_scalar;
        Ok(terms)
    }
}

impl HalfAggTerms<'_> {
    fn entry_terms(
        &mut self,
        key: &VerifyingKey,
        ctx: &[u8],
        msg: &[u8],
        z: Scalar,
    ) -> Result<(SolidusPoint, Scalar), Error> {
        let r_bytes = &self.r_encodings[self.index];
        #[cfg(feature = "ifma")]
        if solidus416_ifma::has_hardware_ifma() {
            let ctx_len = context_len(ctx)?;
            let r = self
                .commitments
                .get(self.index, self.entries.len(), |i| self.r_encodings[i])?;
            let c = challenge(r_bytes, &key.bytes, msg, ctx, ctx_len);
            return Ok((r, z * c));
        }
        half_agg_entry_terms(key, ctx, msg, r_bytes, z)
    }
}

#[cfg(feature = "ifma")]
struct BatchCommitments([(SolidusPoint, Choice); 8]);

#[cfg(feature = "ifma")]
impl BatchCommitments {
    fn new() -> Self {
        Self([(SolidusPoint::IDENTITY, Choice::from(0)); 8])
    }

    fn get(
        &mut self,
        index: usize,
        len: usize,
        encoding: impl Fn(usize) -> [u8; 52],
    ) -> Result<SolidusPoint, Error> {
        let lane = index % 8;
        if lane == 0 {
            let mut bytes = [[0; 52]; 8];
            for (offset, slot) in bytes.iter_mut().take(len - index).enumerate() {
                *slot = encoding(index + offset);
            }
            self.0 = CompressedSolidus::decompress_batch8(&bytes);
        }
        // Report errors only when the iterator reaches this entry.
        let (point, valid) = self.0[lane];
        if bool::from(valid) {
            Ok(point)
        } else {
            Err(Error::InvalidSignature)
        }
    }
}
