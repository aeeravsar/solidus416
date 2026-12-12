import Solidus416Core.ContractBridge

/-! # Solidus416 soundness contract

Each `= ok` assertion describes an extracted Rust MIR operation. The
representation predicates express the invariants of values constructed by Rust.
-/

open Aeneas Aeneas.Std Result solidus416
open scoped BigOperators Classical

namespace Solidus416Core.SoundnessContract

set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 60000
set_option exponentiation.threshold 1024

attribute [local irreducible] Solidus416Math.Shake256.shake256 Solidus416Math.Shake256.absorbByte
  Solidus416Math.Decaf.compress Solidus416Math.Decaf.decompress Solidus416Math.Edwards.scalarAction

def p : Nat := 2 ^ 416 - 2 ^ 208 - 1

def n : Nat :=
  42307582002575910332922579714097346549017899709713998034217522710281512856295463049753891817547981643775955664749539200474189

def leBytes {size : Usize} (bs : Array U8 size) : Nat :=
  ∑ i ∈ Finset.range size.val, bs[i]!.val * 256 ^ i

def fieldVal (a : field.FieldElement) : Nat :=
  ∑ i ∈ Finset.range 8, a[i]!.val * 2 ^ (52 * i)

def validField (a : field.FieldElement) : Prop := ∀ i < 8, a[i]!.val < 2 ^ 52

def scalarVal (s : scalar.Scalar) : Nat :=
  ∑ i ∈ Finset.range 7, s[i]!.val * 2 ^ (64 * i)

def validScalar (s : scalar.Scalar) : Prop := scalarVal s < n

def onEdwardsCurve (P : edwards.EdwardsPoint) : Prop :=
  validField P.x ∧ validField P.y ∧ validField P.z ∧ validField P.t ∧ fieldVal P.z % p ≠ 0 ∧
    ((fieldVal P.x ^ 2 + fieldVal P.y ^ 2) * fieldVal P.z ^ 2 +
      44875 * fieldVal P.x ^ 2 * fieldVal P.y ^ 2) % p = fieldVal P.z ^ 4 % p ∧
    (fieldVal P.x * fieldVal P.y) % p = (fieldVal P.z * fieldVal P.t) % p

def edwardsEq (P Q : edwards.EdwardsPoint) : Prop :=
  (fieldVal P.x * fieldVal Q.z) % p = (fieldVal Q.x * fieldVal P.z) % p ∧
  (fieldVal P.y * fieldVal Q.z) % p = (fieldVal Q.y * fieldVal P.z) % p

def solidusEq (P Q : solidus.SolidusPoint) : Prop :=
  (fieldVal P.x * fieldVal Q.y) % p = (fieldVal P.y * fieldVal Q.x) % p

def validSolidus (P : solidus.SolidusPoint) : Prop :=
  onEdwardsCurve P ∧ ∃ Q : edwards.EdwardsPoint, onEdwardsCurve Q ∧
    ∃ D, edwards.EdwardsPoint.double Q = ok D ∧ solidusEq P D

open ContractBridge

private theorem modulus_eq : Solidus416Math.p = p := rfl
private theorem order_eq : Solidus416Math.n = n := rfl

private theorem field_repr (a : field.FieldElement) : FieldProofs.ValidRust a ↔ validField a := Iff.rfl

private theorem scalar_repr (s : scalar.Scalar) : ScalarProofs.ValidRust s ↔ validScalar s := by
  simp only [ScalarProofs.ValidRust, scalar_sum, order_eq, validScalar, scalarVal]

private theorem on_curve_repr (P : edwards.EdwardsPoint) :
    EdwardsCoreProofs.OnCurveRust P ↔ onEdwardsCurve P := by
  simpa only [onEdwardsCurve, field_repr, field_sum, fieldVal, and_assoc, modulus_eq] using on_curve P

private theorem edwards_repr (P Q : edwards.EdwardsPoint) :
    Solidus416Math.Edwards.ProjEq (EdwardsCoreProofs.toModelPoint P) (EdwardsCoreProofs.toModelPoint Q) ↔
      edwardsEq P Q := by
  simpa only [edwardsEq, fieldVal, field_sum, modulus_eq] using edwards_eq P Q

private theorem solidus_repr (P Q : solidus.SolidusPoint) :
    Solidus416Math.Decaf.DecafEq (EdwardsCoreProofs.toModelPoint P) (EdwardsCoreProofs.toModelPoint Q) ↔
      solidusEq P Q := by
  simpa only [solidusEq, fieldVal, field_sum, modulus_eq] using solidus_eq P Q

private theorem valid_solidus_repr (P : solidus.SolidusPoint) :
    SolidusProofs.ValidSolidusRust P ↔ validSolidus P := by
  simpa only [validSolidus, on_curve_repr, solidus_repr] using solidus_valid P

theorem field_modulus_prime : ∀ k, 1 < k → k < p → ¬ k ∣ p :=
  Solidus416Math.PrimeP.p_prime

theorem subgroup_order_prime : ∀ k, 1 < k → k < n → ¬ k ∣ n :=
  Solidus416Math.n_prime

local macro "field_spec" t:term : tactic =>
  `(tactic| simpa only [FieldProofs.toField, ← Solidus416Math.PrimeP.res_pow,
    ← Solidus416Math.PrimeP.res_add, ← Solidus416Math.PrimeP.res_mul, residue_neg, residue_sub,
    ne_eq, residue_zero, residue_one, Solidus416Math.PrimeP.residue_eq, field_repr, field_sum, fieldVal,
    field_bytes, bytes_sum, leBytes, modulus_eq] using! $t)

local macro "scalar_spec" t:term : tactic =>
  `(tactic| simpa only [scalar_repr, scalar_sum, scalarVal, field_bytes, bytes_sum, leBytes] using! $t)

open field (FieldElement)
open scalar (Scalar)

theorem field_add (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.add a b = ok r ∧ validField r ∧ fieldVal r % p = (fieldVal a + fieldVal b) % p := by
  field_spec (FieldProofs.rust_add_spec a b ((field_repr a).mpr ha) ((field_repr b).mpr hb))

theorem field_sub (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.sub a b = ok r ∧ validField r ∧ (fieldVal r + fieldVal b) % p = fieldVal a % p := by
  field_spec (FieldProofs.rust_sub_spec a b ((field_repr a).mpr ha) ((field_repr b).mpr hb))

theorem field_neg (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.neg a = ok r ∧ validField r ∧ (fieldVal r + fieldVal a) % p = 0 := by
  field_spec (FieldProofs.rust_neg_spec a ((field_repr a).mpr ha))

theorem field_mul (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.mul a b = ok r ∧ validField r ∧ fieldVal r % p = (fieldVal a * fieldVal b) % p := by
  field_spec (FieldProofs.rust_mul_spec a b ((field_repr a).mpr ha) ((field_repr b).mpr hb))

theorem field_square (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.square a = ok r ∧ validField r ∧ fieldVal r % p = fieldVal a ^ 2 % p := by
  field_spec (FieldProofs.rust_square_spec a ((field_repr a).mpr ha))

theorem field_invert (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.invert a = ok r ∧ validField r ∧
      fieldVal r % p = fieldVal a ^ (p - 2) % p ∧
      (fieldVal a % p ≠ 0 → fieldVal a * fieldVal r % p = 1) ∧
      (fieldVal a % p = 0 → fieldVal r % p = 0) := by
  field_spec (FieldCompleteProofs.rust_invert_spec a ((field_repr a).mpr ha))

theorem field_batch_invert (inputs : Slice FieldElement) (hv : ∀ i < inputs.val.length, validField inputs.val[i]!) :
    ∃ out, FieldElement.batch_invert inputs = ok out ∧ out.val.length = inputs.val.length ∧
      (∀ i < out.val.length, validField out.val[i]!) ∧
      ∀ i < inputs.val.length, fieldVal out.val[i]! % p = fieldVal inputs.val[i]! ^ (p - 2) % p := by
  field_spec (FieldCompleteProofs.rust_batch_invert_spec inputs fun i hi => (field_repr _).mpr (hv i hi))

theorem field_from_bytes_mod_p (bs : Array U8 52#usize) :
    ∃ r, FieldElement.from_bytes_mod_p bs = ok r ∧ validField r ∧ fieldVal r % p = leBytes bs % p := by
  obtain ⟨r, e, valid, value⟩ := FieldProofs.rust_from_bytes_mod_p_spec bs
  have a : fieldVal r = FieldProofs.toNatRust r := (field_sum r).symm
  have b : FieldProofs.bytesToNat bs = leBytes bs := (field_bytes bs).trans (bytes_sum bs)
  have exactValue : fieldVal r = leBytes bs := a.trans (value.trans b)
  exact ⟨r, e, valid, congrArg (fun k : Nat => k % p) exactValue⟩

theorem field_to_bytes (a : FieldElement) (ha : validField a) :
    ∃ bs, FieldElement.to_bytes a = ok bs ∧ leBytes bs = fieldVal a % p := by
  simpa only [FieldProofs.toField_val, field_bytes, field_sum, bytes_sum, leBytes, fieldVal]
    using! FieldProofs.rust_to_bytes_spec a ((field_repr a).mpr ha)

theorem scalar_add (a b : Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, Scalar.add a b = ok r ∧ validScalar r ∧ scalarVal r = (scalarVal a + scalarVal b) % n := by
  scalar_spec (ScalarProofs.rust_scalar_add_spec ((scalar_repr a).mpr ha) ((scalar_repr b).mpr hb))

theorem scalar_mul (a b : Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, Scalar.mul a b = ok r ∧ validScalar r ∧ scalarVal r = (scalarVal a * scalarVal b) % n := by
  scalar_spec (ScalarProofs.rust_scalar_mul_spec ((scalar_repr a).mpr ha) ((scalar_repr b).mpr hb))

theorem scalar_double (a : Scalar) (ha : validScalar a) :
    ∃ r, Scalar.double a = ok r ∧ validScalar r ∧
      scalarVal r = (scalarVal a + scalarVal a) % n := by
  scalar_spec
    (ScalarProofs.rust_scalar_double_spec a ((scalar_repr a).mpr ha))

theorem scalar_square (a : Scalar) (ha : validScalar a) :
    ∃ r, Scalar.square a = ok r ∧ validScalar r ∧
      scalarVal r = (scalarVal a * scalarVal a) % n := by
  scalar_spec
    (ScalarProofs.rust_scalar_square_spec a ((scalar_repr a).mpr ha))

theorem scalar_neg (a : Scalar) (ha : validScalar a) :
    ∃ r, Scalar.Insts.CoreOpsArithNegScalar.neg a = ok r ∧ validScalar r ∧ (scalarVal r + scalarVal a) % n = 0 := by
  scalar_spec (ScalarCompleteProofs.rust_scalar_neg_trait_spec ((scalar_repr a).mpr ha))

theorem scalar_invert (a : Scalar) (ha : validScalar a) :
    ∃ r, Scalar.invert a = ok r ∧ validScalar r ∧ scalarVal r = scalarVal a ^ (n - 2) % n := by
  scalar_spec (ScalarProofs.spec_exists (ScalarCompleteProofs.rust_scalar_invert_power_spec a ((scalar_repr a).mpr ha)))

theorem scalar_batch_invert (inputs : Slice Scalar)
    (hv : ∀ i < inputs.val.length, validScalar inputs.val[i]!) :
    ∃ out, Scalar.batch_invert inputs = ok out ∧ out.val.length = inputs.val.length ∧
      (∀ i < out.val.length, validScalar out.val[i]!) ∧
      ∀ i < inputs.val.length,
        if scalarVal inputs.val[i]! = 0 then scalarVal out.val[i]! = 0
        else (scalarVal out.val[i]! * scalarVal inputs.val[i]!) % n = 1 := by
  scalar_spec
    (ScalarCompleteProofs.rust_scalar_batch_invert_spec inputs fun i hi => (scalar_repr _).mpr (hv i hi))

theorem scalar_from_bytes_mod_order (bs : Array U8 52#usize) :
    ∃ s, Scalar.from_bytes_mod_order bs = ok s ∧ validScalar s ∧ scalarVal s = leBytes bs % n := by
  scalar_spec (ScalarCompleteProofs.rust_scalar_from_bytes_mod_order_spec bs)

theorem scalar_from_bytes_mod_order_wide (bs : Array U8 104#usize) :
    ∃ s, Scalar.from_bytes_mod_order_wide bs = ok s ∧ validScalar s ∧ scalarVal s = leBytes bs % n := by
  scalar_spec (ScalarCompleteProofs.rust_scalar_from_bytes_mod_order_wide_spec bs)

theorem scalar_to_bytes (s : Scalar) (hs : validScalar s) :
    ∃ bs, Scalar.to_bytes s = ok bs ∧ leBytes bs = scalarVal s := by
  scalar_spec (ScalarCompleteProofs.rust_scalar_to_bytes_spec s ((scalar_repr s).mpr hs))

theorem x416 (k u : Array U8 52#usize) :
    ∃ out, montgomery.x416 k u = ok out ∧ leBytes out = Solidus416Math.Montgomery.x416 (leBytes k) (leBytes u) ∧
      leBytes out < p := by
  scalar_spec (MontgomeryProofs.rust_x416_spec k u)

theorem diffie_hellman (k : Array U8 52#usize) (u : montgomery.MontgomeryPoint) :
    ∃ result out, montgomery.diffie_hellman k u = ok result ∧ montgomery.x416 k u = ok out ∧
      result.value = out ∧ leBytes out = Solidus416Math.Montgomery.x416 (leBytes k) (leBytes u) ∧
      leBytes out < p ∧ (result.flag = 1#u8 ↔ out ≠ Array.repeat 52#usize 0#u8) ∧
      (result.flag = 0#u8 ↔ out = Array.repeat 52#usize 0#u8) := by
  scalar_spec (MontgomeryProofs.rust_diffie_hellman_spec k u)

theorem ell2_decode (rep : Array U8 52#usize) :
    ∃ out, montgomery.ell2_decode rep = ok out ∧ leBytes out < p ∧
      leBytes out = (Solidus416Math.Montgomery.ell2_decode (Solidus416Math.PrimeP.residue (leBytes rep))).val ∧
      ∃ v, Solidus416Math.Montgomery.OnMontgomery (Solidus416Math.PrimeP.residue (leBytes out)) v := by
  scalar_spec (MontgomeryProofs.rust_ell2_decode_spec rep)

theorem solidus_prime_order (P : solidus.SolidusPoint) (hP : validSolidus P) :
    n • SolidusProofs.quotientPoint P ((valid_solidus_repr P).mpr hP) = 0 :=
  SigProofs.decaf_period _


theorem field_from_bytes_canonical (bs : Array U8 52#usize) :
    ∃ out, FieldElement.from_bytes_canonical bs = ok out ∧
      (out.flag = 1#u8 ↔ leBytes bs < p) ∧
      (leBytes bs < p → validField out.value ∧ fieldVal out.value = leBytes bs) ∧
      validField out.value ∧ (out.flag = 0#u8 ∨ out.flag = 1#u8) ∧
      (p ≤ leBytes bs → out.value = FieldElement.ZERO) := by
  field_spec (FieldCompleteProofs.rust_from_bytes_canonical_spec bs)

theorem field_sqrt_ratio_m1 (u v : FieldElement) (hu : validField u) (hv : validField v) :
    ∃ flag r, FieldElement.sqrt_ratio_m1 u v = ok (flag, r) ∧ validField r ∧
      (flag = 0#u8 ∨ flag = 1#u8) ∧ fieldVal r % p % 2 = 0 ∧
      (flag = 1#u8 ↔ fieldVal v % p ≠ 0 ∧ ∃ x : Nat, fieldVal v * x ^ 2 % p = fieldVal u % p) ∧
      (flag = 1#u8 → fieldVal v * fieldVal r ^ 2 % p = fieldVal u % p) ∧
      (flag = 0#u8 → fieldVal v % p ≠ 0 → (fieldVal v * fieldVal r ^ 2 + fieldVal u) % p = 0) ∧
      (fieldVal v % p = 0 → flag = 0#u8 ∧ fieldVal r % p = 0) := by
  field_spec (field_sqrt_arithmetic u v ((field_repr u).mpr hu) ((field_repr v).mpr hv))

theorem scalar_sub (a b : Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, Scalar.sub a b = ok r ∧ validScalar r ∧ (scalarVal r + scalarVal b) % n = scalarVal a % n := by
  scalar_spec (ScalarProofs.rust_scalar_sub_spec ((scalar_repr a).mpr ha) ((scalar_repr b).mpr hb))

theorem scalar_from_canonical_bytes (bs : Array U8 52#usize) :
    ∃ out, Scalar.from_canonical_bytes bs = ok out ∧ validScalar out.value ∧
      out.flag = (if leBytes bs < n then 1#u8 else 0#u8) ∧
      scalarVal out.value = (if leBytes bs < n then leBytes bs else 0) ∧
      (n ≤ leBytes bs → out.value = Array.repeat 7#usize 0#u64) := by
  scalar_spec (ScalarCompleteProofs.rust_scalar_from_canonical_bytes_spec bs)

theorem scalar_reduce_wide (limbs : Array U64 14#usize) (h : limbs[13]!.val = 0) :
    ∃ r, scalar.reduce_wide limbs = ok r ∧ validScalar r ∧
      scalarVal r = (∑ i ∈ Finset.range 14, limbs[i]!.val * 2 ^ (64 * i)) % n := by
  simpa only [scalar_repr, scalar_sum, scalarVal, scalar_wide_sum] using!
    ScalarProofs.rust_scalar_reduce_wide_spec limbs
      (by simpa only [ScalarProofs.digit, Array.getElem!_Nat_eq] using h)

theorem ell2_encode (u : FieldElement) (hu : validField u) (negative : Bool) :
    ∃ out, montgomery.ell2_encode u (if negative then 1#u8 else 0#u8) = ok out ∧
      (out.flag = 0#u8 ∨ out.flag = 1#u8) ∧ leBytes out.value < p ∧
      (if out.flag = 1#u8 then some (Solidus416Math.PrimeP.residue (leBytes out.value)) else none) =
        Solidus416Math.Montgomery.ell2_encode (Solidus416Math.PrimeP.residue (fieldVal u)) negative ∧
      (∀ v, Solidus416Math.Montgomery.OnMontgomery (Solidus416Math.PrimeP.residue (fieldVal u)) v →
        out.flag = 1#u8 → ∃ decoded, montgomery.ell2_decode out.value = ok decoded ∧
          leBytes decoded = fieldVal u % p) := by
  simpa only [MontgomeryProofs.choiceOf, MontgomeryProofs.fieldOption, FieldProofs.toField,
    FieldProofs.toField_val, field_bytes, field_sum, bytes_sum, fieldVal, leBytes] using!
    MontgomeryProofs.rust_ell2_encode_spec u ((field_repr u).mpr hu) negative

theorem ell2_encode_stealth (secret : Array U8 52#usize) (tweak : U8) :
    ∃ out, montgomery.ell2_encode_stealth secret tweak = ok out ∧
      (out.flag = 0#u8 ∨ out.flag = 1#u8) ∧ leBytes out.value < p ∧
      (out.flag = 1#u8 → ∃ dec, montgomery.ell2_decode out.value = ok dec ∧
        leBytes dec = (Solidus416Math.Montgomery.mU (MontgomeryProofs.stealthShiftedPoint secret tweak)).val) := by
  scalar_spec (MontgomeryProofs.rust_ell2_encode_stealth_spec secret tweak)

theorem ell2_stealth_shared_secret (secret peer : Array U8 52#usize) (tweak : U8)
    (out : subtle.CtOption (Array U8 52#usize)) (run : montgomery.ell2_encode_stealth secret tweak = ok out)
    (accepted : out.flag = 1#u8) :
    ∃ decoded shared, montgomery.ell2_decode out.value = ok decoded ∧ montgomery.x416 peer decoded = ok shared ∧
      leBytes shared = (Solidus416Math.Montgomery.mU
        (Solidus416Math.Montgomery.mMul (Solidus416Math.Montgomery.clamp416 (leBytes peer))
          (MontgomeryProofs.stealthBasePoint secret))).val := by
  scalar_spec (MontgomeryProofs.rust_ell2_encode_stealth_x416_spec secret peer tweak out run accepted)

theorem ell2_stealth_x416_invariance (secret peer base : Array U8 52#usize) (tweak : U8)
    (out : subtle.CtOption (Array U8 52#usize))
    (run : montgomery.ell2_encode_stealth secret tweak = ok out) (accepted : out.flag = 1#u8)
    (baseEncoding : leBytes base = (Solidus416Math.Montgomery.mU (MontgomeryProofs.stealthBasePoint secret)).val) :
    ∃ decoded shared, montgomery.ell2_decode out.value = ok decoded ∧
      montgomery.x416 peer decoded = ok shared ∧ montgomery.x416 peer base = ok shared := by
  obtain ⟨decoded, shared, ed, es, value⟩ := ell2_stealth_shared_secret secret peer tweak out run accepted
  obtain ⟨other, eo, val, _⟩ := x416 peer base
  have basePoint : Solidus416Math.Montgomery.mU (MontgomeryProofs.stealthBasePoint secret) =
      Solidus416Math.PrimeP.residue (leBytes base) := by
    rw [baseEncoding]
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (Fin.isLt _)).symm
  have same : leBytes shared = leBytes other :=
    value.trans ((Solidus416Math.Montgomery.x416_spec _ _ _ basePoint).symm.trans val.symm)
  have equal : shared = other :=
    bytes52_injective (by simpa only [field_bytes, bytes_sum, leBytes] using same)
  exact ⟨decoded, shared, ed, es, equal.symm ▸ eo⟩

open Solidus416Math
open EdwardsCoreProofs (toModelPoint)
open edwards (EdwardsPoint)
open solidus (SolidusPoint CompressedSolidus)

theorem edwards_ct_eq (P Q : EdwardsPoint) (hP : onEdwardsCurve P) (hQ : onEdwardsCurve Q) :
    EdwardsPoint.Insts.SubtleConstantTimeEq.ct_eq P Q = ok (if edwardsEq P Q then 1#u8 else 0#u8) := by
  simpa only [edwards_repr] using EdwardsCoreProofs.rust_edwards_ct_eq_spec P Q
    ((on_curve_repr P).mpr hP) ((on_curve_repr Q).mpr hQ)

theorem solidus_ct_eq (P Q : SolidusPoint) (hP : validSolidus P) (hQ : validSolidus Q) :
    SolidusPoint.Insts.SubtleConstantTimeEq.ct_eq P Q = ok (if solidusEq P Q then 1#u8 else 0#u8) := by
  simpa only [solidus_repr] using SolidusProofs.rust_solidus_ct_eq_spec P Q
    ((valid_solidus_repr P).mpr hP) ((valid_solidus_repr Q).mpr hQ)

theorem solidus_generator :
    ∃ G bs, SolidusPoint.GENERATOR = ok G ∧ toModelPoint G = Decaf.generator ∧
      SolidusPoint.to_montgomery G = ok bs ∧ leBytes bs = 2 ∧
      ∃ hG : validSolidus G, addOrderOf (SolidusProofs.quotientPoint G ((valid_solidus_repr G).mpr hG)) = n := by
  obtain ⟨G, bs, e, hG, model, _, _, _, mont, eq, _⟩ := SolidusProofs.rust_solidus_generator_spec
  refine ⟨G, bs, e, model, mont, ?_, (valid_solidus_repr G).mp hG, ?_⟩
  · have value := congrArg Solidus416Math.PrimeP.leBytes eq
    rw [FieldProofs.leBytes_toByteVector, field_bytes, bytes_sum,
      Solidus416Math.PrimeP.leBytes_toLEBytes (by decide)] at value
    exact value
  · rw [show SolidusProofs.quotientPoint G hG = SigProofs.generator from
      (SigProofs.decafClass_eq hG.1.2 Decaf.generator_onCurve hG.2 Decaf.even_generator).mpr
        (by rw [model]; exact Decaf.decafEq_refl _)]
    exact SigProofs.generator_order

theorem shake256 (size : Usize) (data : Slice U8) (initial : Array U8 size) :
    ∃ out, (do let st ← shake256.Shake256.new
               let st ← shake256.Shake256.update st data
               shake256.Shake256.finalize_into st initial) = ok (Shake256Proofs.empty, out) ∧
      out.val = SigProofs.shakeBytes data.val size.val :=
  Shake256Proofs.one_shot size data initial

theorem shake256_new :
    shake256.Shake256.new = ok Shake256Proofs.empty ∧
      Shake256Proofs.ValidSponge Shake256Proofs.empty [] :=
  Shake256Proofs.new_spec

theorem shake256_default :
    shake256.Shake256.Insts.CoreDefaultDefault.default = ok Shake256Proofs.empty ∧
      Shake256Proofs.ValidSponge Shake256Proofs.empty [] :=
  Shake256Proofs.default_spec

theorem shake256_update (st : shake256.Shake256) (absorbed : List U8) (data : Slice U8)
    (state : Shake256Proofs.ValidSponge st absorbed) :
    ∃ out, shake256.Shake256.update st data = ok out ∧
      Shake256Proofs.ValidSponge out (absorbed ++ data.val) :=
  Shake256Proofs.update_spec st absorbed data state

theorem shake256_finalize {size : Usize} (st : shake256.Shake256) (initial : Array U8 size)
    (absorbed : List U8) (state : Shake256Proofs.ValidSponge st absorbed) :
    ∃ out, shake256.Shake256.finalize_into st initial = ok (Shake256Proofs.empty, out) ∧
      out.val = SigProofs.shakeBytes absorbed size.val :=
  Shake256Proofs.finalize_into_spec size st initial absorbed state

theorem expand_message_xof {size : Usize} (msg dst : Slice U8) (initial : Array U8 size)
    (bound : size.val ≤ 65535) :
    ∃ out, shake256.expand_message_xof msg dst initial = ok out ∧
      Solidus416Math.Shake256.expandMessageXof (msg.val.map Shake256Proofs.toByte)
        (dst.val.map Shake256Proofs.toByte) size.val = some (out.val.map Shake256Proofs.toByte) :=
  Shake256Proofs.expand_message_xof_spec msg dst initial bound




/-! ## Field and scalar primitives -/
theorem field_from_u64 : ∀ (v : U64),
    ∃ r, FieldElement.from_u64 v = ok r ∧ validField r ∧ fieldVal r = v.val := by
  simpa only [field_repr, field_sum, fieldVal] using! @FieldProofs.rust_from_u64_spec

theorem field_double (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.double a = ok r ∧ validField r ∧ fieldVal r % p = (fieldVal a + fieldVal a) % p := by
  field_spec (FieldProofs.rust_double_spec a ((field_repr a).mpr ha))

theorem field_mul_small (a : FieldElement) (ha : validField a) (k : U32) :
    ∃ r, FieldElement.mul_small a k = ok r ∧ validField r ∧
      fieldVal r % p = fieldVal a * k.val % p := by
  obtain ⟨r, run, hr, eq⟩ := FieldProofs.rust_mul_small_spec a ((field_repr a).mpr ha) k
  have model : Solidus416Math.PrimeP.residue (FieldProofs.toNatRust r) =
      Solidus416Math.PrimeP.residue (FieldProofs.toNatRust a * k.val) :=
    eq.trans (Solidus416Math.PrimeP.res_mul (FieldProofs.toNatRust a) k.val).symm
  exact ⟨r, run, hr, by
    simpa only [field_sum, fieldVal, modulus_eq] using Solidus416Math.PrimeP.residue_eq.mp model⟩

theorem field_normalize : ∀ (a : FieldElement) (_ha : validField a),
    ∃ r, FieldElement.canonical a = ok r ∧ validField r ∧ fieldVal r < p ∧
      fieldVal r = fieldVal a % p := by
  simpa only [field_repr, field_sum, fieldVal] using! @FieldProofs.rust_canonical_spec

theorem field_zeroize : ∀ (a : FieldElement),
    FieldElement.Insts.ZeroizeZeroize.zeroize a = ok FieldElement.ZERO := by
  simpa only [field_repr, field_sum, fieldVal] using! @FieldProofs.rust_zeroize_spec

theorem field_square_n (a : FieldElement) (count : Usize) (ha : validField a) :
    ∃ r, FieldElement.square_n a count = ok r ∧ validField r ∧
      fieldVal r % p = fieldVal a ^ (2 ^ count.val) % p := by
  field_spec (FieldCompleteProofs.rust_square_n_spec a count ((field_repr a).mpr ha))

theorem field_abs (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.ct_abs a = ok r ∧ validField r ∧ fieldVal r % p % 2 = 0 ∧
      (fieldVal r % p = fieldVal a % p ∨ (fieldVal r + fieldVal a) % p = 0) := by
  obtain ⟨r, run, hr, eq⟩ := FieldCompleteProofs.rust_ct_abs_spec a ((field_repr a).mpr ha)
  refine ⟨r, run, hr, ?_, ?_⟩
  · have h := Solidus416Math.PrimeP.abs_even (FieldProofs.toField a)
    rw [← eq, FieldProofs.toField_val, field_sum] at h
    exact h
  · have h := Solidus416Math.PrimeP.abs_cases (FieldProofs.toField a)
    rw [← eq] at h
    field_spec h

theorem field_pow_p_minus_3_div_4 (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.pow_p_minus_3_div_4 a = ok r ∧ validField r ∧
      fieldVal r % p = fieldVal a ^ ((p - 3) / 4) % p := by
  field_spec (FieldCompleteProofs.rust_pow_p_minus_3_div_4_spec a ((field_repr a).mpr ha))

theorem field_conditional_assign : ∀ (a b : FieldElement) (choice : U8)
    (_ha : validField a) (_hb : validField b),
    ∃ r, subtle.ConditionallySelectable.conditional_assign.default
        FieldElement.Insts.SubtleConditionallySelectable a b choice = ok r ∧
      validField r ∧ (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) := by
  simpa only [field_repr, field_sum, fieldVal, Solidus416Math.PrimeP.abs] using! @FieldCompleteProofs.rust_conditional_assign_spec

theorem field_conditional_swap : ∀ (a b : FieldElement) (choice : U8)
    (_ha : validField a) (_hb : validField b),
    ∃ r, subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable a b choice = ok r ∧
      validField r.1 ∧ validField r.2 ∧ (choice = 0#u8 → r = (a, b)) ∧
      (choice = 1#u8 → r = (b, a)) := by
  simpa only [field_repr, field_sum, fieldVal, Solidus416Math.PrimeP.abs] using! @FieldCompleteProofs.rust_conditional_swap_spec

theorem scalar_zero :
    ∃ r, scalar.Scalar.ZERO = ok r ∧ validScalar r ∧ scalarVal r = 0 := by
  simpa only [scalar_repr, scalar_sum, scalarVal] using! @ScalarCompleteProofs.rust_scalar_zero_spec

theorem scalar_one :
    ∃ r, scalar.Scalar.ONE = ok r ∧ validScalar r ∧ scalarVal r = 1 := by
  simpa only [scalar_repr, scalar_sum, scalarVal] using! @ScalarCompleteProofs.rust_scalar_one_spec

theorem scalar_zeroize : ∀ (a : scalar.Scalar),
    ∃ r, scalar.Scalar.Insts.ZeroizeZeroize.zeroize a = ok r ∧ validScalar r ∧ scalarVal r = 0 := by
  simpa only [scalar_repr, scalar_sum, scalarVal] using! @ScalarCompleteProofs.rust_scalar_zeroize_spec

theorem scalar_select : ∀ {a b : scalar.Scalar} (_ha : validScalar a)
    (_hb : validScalar b) {choice : subtle.Choice} (_hc : choice = 0#u8 ∨ choice = 1#u8),
    ∃ r, scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ∧ validScalar r := by
  simpa only [scalar_repr, scalar_sum, scalarVal] using! @ScalarCompleteProofs.rust_scalar_conditional_select_spec

theorem scalar_bit : ∀ (a : scalar.Scalar) (_ha : validScalar a) (i : Usize),
    scalar.Scalar.bit a i =
      ok (if (scalarVal a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  simpa only [scalar_repr, scalar_sum, scalarVal] using! @ScalarCompleteProofs.rust_scalar_bit_spec

theorem scalar_ct_eq : ∀ (a b : scalar.Scalar),
    scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if scalarVal a = scalarVal b then 1#u8 else 0#u8) := by
  simpa only [scalar_repr, scalar_sum, scalarVal] using! @ScalarCompleteProofs.rust_scalar_ct_eq_spec

theorem scalar_is_zero : ∀ (a : scalar.Scalar),
    scalar.Scalar.is_zero a = ok (if scalarVal a = 0 then 1#u8 else 0#u8) := by
  simpa only [scalar_repr, scalar_sum, scalarVal] using! @ScalarCompleteProofs.rust_scalar_is_zero_spec


/-! ## Montgomery ladder and Elligator -/
theorem x416_base : ∀ (scalar : Array U8 52#usize),
    ∃ out, montgomery.x416_base scalar = ok out ∧
      montgomery.x416 scalar MontgomeryProofs.x416BasepointBytes = ok out ∧
      leBytes out = Solidus416Math.Montgomery.x416 (leBytes scalar) 2 ∧ leBytes out < p := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_x416_base_spec

theorem montgomery_point_mul_clamped : ∀ (point : montgomery.MontgomeryPoint) (scalar : Array U8 52#usize),
    ∃ out, montgomery.MontgomeryPoint.mul_clamped point scalar = ok out ∧
      montgomery.x416 scalar point = ok out ∧
      leBytes out = Solidus416Math.Montgomery.x416 (leBytes scalar) (leBytes point) ∧
      leBytes out < p := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_montgomery_point_mul_clamped_spec

theorem montgomery_point_mul_unclamped : ∀ (point : montgomery.MontgomeryPoint) (scalar : Array U8 52#usize),
    ∃ out, montgomery.MontgomeryPoint.mul_unclamped point scalar = ok out ∧
      leBytes out = (MontgomeryProofs.ladderValue (leBytes scalar) (leBytes point)).val ∧
      leBytes out < p := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_montgomery_point_mul_unclamped_spec

theorem montgomery_point_ct_eq : ∀ (a b : montgomery.MontgomeryPoint),
    montgomery.MontgomeryPoint.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_montgomery_point_ct_eq_spec

theorem shared_secret_ct_eq : ∀ (a b : montgomery.SharedSecret),
    montgomery.SharedSecret.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_shared_secret_ct_eq_spec

theorem montgomery_point_conditional_select : ∀ (a b : montgomery.MontgomeryPoint) (c : U8),
    ∃ r, montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select a b c = ok r ∧
      (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_montgomery_point_conditional_select_spec

theorem shared_secret_conditional_select : ∀ (a b : montgomery.SharedSecret) (c : U8),
    ∃ r, montgomery.SharedSecret.Insts.SubtleConditionallySelectable.conditional_select a b c = ok r ∧
      (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_shared_secret_conditional_select_spec

theorem ell2_encode_stealth_bits : ∀ (secret : Array U8 52#usize) (tweak : U8),
    ∃ opt, montgomery.ell2_encode_stealth secret tweak = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧ leBytes opt.value < p ∧
      let P := MontgomeryProofs.stealthBaseCoords secret
      let infinity := decide (Solidus416Math.Montgomery.clamp416 (leBytes secret) % n = 0)
      let shifted := MontgomeryProofs.stealthCoordinates P.1 P.2 infinity tweak
      let rep := Solidus416Math.Montgomery.ell2_encode shifted.1 (decide (shifted.2.val % 2 = 1))
      MontgomeryProofs.fieldOption opt.flag (Solidus416Math.PrimeP.residue (leBytes opt.value)) =
        (if infinity && decide (MontgomeryProofs.stealthCoset tweak = 0#u8) then none
          else rep.map (fun r => if tweak.val.testBit 2 then -r else r)) := by
  simpa only [field_bytes, bytes_sum, leBytes] using! @MontgomeryProofs.rust_ell2_encode_stealth_raw_spec


/-! ## Edwards group and multiscalar multiplication -/
theorem edwards_identity :
    ∃ R, edwards.EdwardsPoint.IDENTITY = ok R ∧ onEdwardsCurve R ∧ toModelPoint R = Solidus416Math.Edwards.identity := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_identity_spec

theorem edwards_generator :
    ∃ G, edwards.EdwardsPoint.GENERATOR = ok G ∧ onEdwardsCurve G ∧
      toModelPoint G = Edwards.basepoint ∧
      Edwards.ProjEq (Edwards.scalarAction Solidus416Math.n (toModelPoint G)) Edwards.identity ∧
      ∀ m, 0 < m → m < Solidus416Math.n → ¬ Edwards.ProjEq (Edwards.scalarAction m (toModelPoint G)) Edwards.identity := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_generator_spec

theorem edwards_add : ∀ (P Q : EdwardsPoint) (_hp : onEdwardsCurve P) (_hq : onEdwardsCurve Q),
    ∃ R, edwards.EdwardsPoint.add P Q = ok R ∧ onEdwardsCurve R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.add (toModelPoint P) (toModelPoint Q)) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_add_onCurve

theorem edwards_sub : ∀ (P Q : EdwardsPoint) (_hP : onEdwardsCurve P) (_hQ : onEdwardsCurve Q),
    ∃ R, edwards.EdwardsPoint.sub P Q = ok R ∧ onEdwardsCurve R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.add (toModelPoint P) (Edwards.neg (toModelPoint Q))) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_sub_onCurve

theorem edwards_double (P : EdwardsPoint) (hP : onEdwardsCurve P) :
    ∃ R, edwards.EdwardsPoint.double P = ok R ∧ onEdwardsCurve R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.double (toModelPoint P)) := by
  obtain ⟨R, e, hR, model⟩ := EdwardsCoreProofs.rust_edwards_double_onCurve P ((on_curve_repr P).mpr hP)
  exact ⟨R, e, (on_curve_repr R).mp hR, by rw [model]; exact Edwards.projEq_refl _⟩

theorem edwards_neg : ∀ (P : EdwardsPoint) (_hP : onEdwardsCurve P),
    ∃ R, edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧
      onEdwardsCurve R ∧ toModelPoint R = Edwards.neg (toModelPoint P) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_neg_onCurve

theorem edwards_add_assign : ∀ (P Q : EdwardsPoint) (_hP : onEdwardsCurve P) (_hQ : onEdwardsCurve Q),
    ∃ R, edwards.EdwardsPoint.Insts.CoreOpsArithAddAssignEdwardsPoint.add_assign P Q = ok R ∧
      onEdwardsCurve R ∧ Edwards.ProjEq (toModelPoint R) (Edwards.add (toModelPoint P) (toModelPoint Q)) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_add_assign_spec

theorem edwards_conditional_select : ∀ (P Q : EdwardsPoint) (c : U8)
    (_hP : onEdwardsCurve P) (_hQ : onEdwardsCurve Q) (_hc : c = 0#u8 ∨ c = 1#u8),
    ∃ R, edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select P Q c = ok R ∧
      onEdwardsCurve R ∧ (c = 0#u8 → R = P) ∧ (c = 1#u8 → R = Q) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_conditional_select_onCurve

theorem edwards_zeroize : ∀ (P : EdwardsPoint),
    ∃ R, edwards.EdwardsPoint.Insts.ZeroizeZeroize.zeroize P = ok R ∧
      onEdwardsCurve R ∧ toModelPoint R = Edwards.identity := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_zeroize_onCurve

theorem edwards_mul_by_cofactor : ∀ (P : EdwardsPoint) (_hP : onEdwardsCurve P),
    ∃ R, edwards.EdwardsPoint.mul_by_cofactor P = ok R ∧ onEdwardsCurve R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.scalarAction 4 (toModelPoint P)) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_mul_by_cofactor_onCurve

theorem edwards_is_torsion_free : ∀ (P : EdwardsPoint) (_hp : onEdwardsCurve P),
    ∃ c, edwards.EdwardsPoint.is_torsion_free P = ok c ∧
      (c = 1#u8 ↔ Edwards.ProjEq (Edwards.scalarAction Solidus416Math.n (toModelPoint P)) Solidus416Math.Edwards.identity) ∧
      (c = 0#u8 ∨ c = 1#u8) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_is_torsion_free_spec

theorem edwards_to_affine : ∀ (P : EdwardsPoint) (_hP : onEdwardsCurve P),
    ∃ x y, edwards.EdwardsPoint.to_affine P = ok (x, y) ∧
      validField x ∧ validField y ∧
      (FieldProofs.toField x, FieldProofs.toField y) = EdwardsCoreProofs.affineChart (toModelPoint P) ∧
      Edwards.AffineCurve (FieldProofs.toField x) (FieldProofs.toField y) ∧
      Edwards.ProjEq (Edwards.affine (FieldProofs.toField x) (FieldProofs.toField y)) (toModelPoint P) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_to_affine_spec

theorem edwards_to_extended : ∀ (P : EdwardsPoint) (_hP : onEdwardsCurve P),
    ∃ x y z t, edwards.EdwardsPoint.to_extended P = ok (x, y, z, t) ∧
      validField x ∧ validField y ∧
      validField z ∧ validField t ∧
      (⟨FieldProofs.toField x, FieldProofs.toField y, FieldProofs.toField z, FieldProofs.toField t⟩ : Edwards.ExtendedCoords) =
        EdwardsCoreProofs.toExtendedModel P ∧
      Edwards.ExtendedOnCurve ⟨FieldProofs.toField x, FieldProofs.toField y, FieldProofs.toField z, FieldProofs.toField t⟩ := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_to_extended_onCurve

theorem edwards_from_affine : ∀ (x y : FieldElement)
    (_hx : validField x) (_hy : validField y),
    ∃ opt I, edwards.EdwardsPoint.from_affine x y = ok opt ∧
      edwards.EdwardsPoint.IDENTITY = ok I ∧ onEdwardsCurve opt.value ∧
      (opt.flag = 1#u8 ↔ Edwards.AffineCurve (FieldProofs.toField x) (FieldProofs.toField y)) ∧
      (opt.flag = 1#u8 → toModelPoint opt.value = Edwards.affine (FieldProofs.toField x) (FieldProofs.toField y)) ∧
      (¬ Edwards.AffineCurve (FieldProofs.toField x) (FieldProofs.toField y) → opt.value = I) ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_from_affine_spec

theorem edwards_from_extended : ∀ (x y z t : FieldElement)
    (_hx : validField x) (_hy : validField y) (_hz : validField z) (_ht : validField t)
    (_h : Edwards.ExtendedOnCurve ⟨FieldProofs.toField x, FieldProofs.toField y, FieldProofs.toField z, FieldProofs.toField t⟩),
    edwards.EdwardsPoint.from_extended x y z t = ok ⟨x, y, z, t⟩ ∧
      onEdwardsCurve ⟨x, y, z, t⟩ := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_from_extended_onCurve

theorem edwards_to_montgomery_affine : ∀ (P : EdwardsPoint) (_hP : onEdwardsCurve P),
    ∃ u v, edwards.EdwardsPoint.to_montgomery_affine P = ok (u, v) ∧
      validField u ∧ validField v ∧
      (FieldProofs.toField u, FieldProofs.toField v) =
        EdwardsCoreProofs.montgomeryIsogeny (EdwardsCoreProofs.affineChart (toModelPoint P)).1 (EdwardsCoreProofs.affineChart (toModelPoint P)).2 ∧
      Solidus416Math.Montgomery.OnMontgomery (FieldProofs.toField u) (FieldProofs.toField v) := by
  simpa only [on_curve_repr, field_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_to_montgomery_affine_spec

theorem edwards_mul_base : ∀ (s : scalar.Scalar) (_hs : validScalar s),
    ∃ R, edwards.EdwardsPoint.mul_base s = ok R ∧ onEdwardsCurve R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.scalarAction (scalarVal s) Solidus416Math.Edwards.basepoint) := by
  simpa only [on_curve_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsBaseProofs.rust_edwards_mul_base_spec

theorem edwards_vartime_double_scalar_mul_basepoint : ∀ (a : scalar.Scalar) (P : EdwardsPoint) (b : scalar.Scalar) (_hp : onEdwardsCurve P)
    (_ha : validScalar a) (_hb : validScalar b),
    ∃ R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ onEdwardsCurve R ∧
      Edwards.ProjEq (toModelPoint R)
        (Solidus416Math.Edwards.add (Edwards.scalarAction (scalarVal a) (toModelPoint P))
          (Edwards.scalarAction (scalarVal b) Solidus416Math.Edwards.basepoint)) := by
  simpa only [on_curve_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsBaseProofs.rust_edwards_vartime_double_scalar_mul_basepoint_spec

theorem edwards_mul_scalar : ∀ (P : EdwardsPoint) (s : scalar.Scalar)
    (_hP : onEdwardsCurve P) (_hs : validScalar s),
    ∃ R, edwards.EdwardsPoint.mul_scalar P s = ok R ∧ onEdwardsCurve R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.scalarAction (scalarVal s) (toModelPoint P)) := by
  simpa only [on_curve_repr, scalar_repr, scalar_sum, scalarVal] using! @EdwardsCoreProofs.rust_edwards_mul_scalar_spec

theorem edwards_vartime_multiscalar_mul : ∀ (scalars : Slice scalar.Scalar) (points : Slice EdwardsPoint)
    (_hs : ∀ i < scalars.val.length, validScalar scalars.val[i]!)
    (_hp : ∀ i < points.val.length, onEdwardsCurve points.val[i]!),
    (edwards.EdwardsPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, edwards.EdwardsPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        onEdwardsCurve R ∧ Edwards.ProjEq (toModelPoint R) (EdwardsMSMProofs.multiScalarSum scalars points)) := by
  simpa only [on_curve_repr, scalar_repr] using! @EdwardsMSMProofs.rust_edwards_vartime_multiscalar_mul_spec

theorem pippenger_new :
    ∃ acc, edwards.PippengerAccumulator.new = ok acc ∧ EdwardsMSMProofs.WindowAccumulator acc (fun _ => 0) :=
  @EdwardsMSMProofs.pippenger_accumulator_new_spec

theorem pippenger_add_chunk : ∀ {T : Type} (inst : edwards.EdwardsRepresentative T)
    (acc : edwards.PippengerAccumulator) (old : Nat → EdwardsCoreProofs.EdwardsGroup) (_hAcc : EdwardsMSMProofs.WindowAccumulator acc old)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → EdwardsPoint)
    (_hl : scalars.val.length = points.val.length)
    (_rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, EdwardsCoreProofs.OnCurveRust (ps i)),
    ∃ out, edwards.PippengerAccumulator.add_chunk inst acc scalars points = ok out ∧
      EdwardsMSMProofs.WindowAccumulator out (fun k => old k + EdwardsMSMProofs.chunkWindowSums scalars ps points.val.length hc k) :=
  @EdwardsMSMProofs.pippenger_accumulator_add_chunk_spec

theorem pippenger_finish : ∀ (acc : edwards.PippengerAccumulator)
    (windows : Nat → EdwardsCoreProofs.EdwardsGroup) (_hAcc : EdwardsMSMProofs.WindowAccumulator acc windows),
    ∃ R, edwards.PippengerAccumulator.finish acc = ok R ∧
      ∃ hR : EdwardsCoreProofs.OnCurveRust R, EdwardsCoreProofs.rustClass R hR = EdwardsMSMProofs.accumulatedSum windows :=
  @EdwardsMSMProofs.pippenger_accumulator_finish_spec

theorem pippenger_sum : ∀ (scalars : Slice scalar.Scalar) (points : Nat → EdwardsPoint)
    (hc : ∀ i < scalars.val.length, EdwardsCoreProofs.OnCurveRust (points i))
    (_hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (old : Nat → EdwardsCoreProofs.EdwardsGroup),
    EdwardsMSMProofs.accumulatedSum (fun k => old k + EdwardsMSMProofs.chunkWindowSums scalars points scalars.val.length hc k) =
      EdwardsMSMProofs.accumulatedSum old + EdwardsCoreProofs.pointClass (EdwardsMSMProofs.multiScalarPrefix scalars points scalars.val.length)
        (EdwardsMSMProofs.multiScalarPrefix_onCurve scalars points scalars.val.length hc) :=
  @EdwardsMSMProofs.accumulated_sum_add_chunk


/-! ## Solidus quotient and canonical encodings -/
theorem solidus_identity :
    ∃ I, solidus.SolidusPoint.IDENTITY = ok I ∧ validSolidus I ∧
      toModelPoint I = Edwards.identity := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_identity_spec

theorem solidus_add : ∀ (P Q : SolidusPoint) (_hp : validSolidus P) (_hq : validSolidus Q),
    ∃ R, solidus.SolidusPoint.add P Q = ok R ∧ validSolidus R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.add (toModelPoint P) (toModelPoint Q)) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_add_spec

theorem solidus_sub : ∀ (P Q : SolidusPoint) (_hp : validSolidus P) (_hq : validSolidus Q),
    ∃ R, solidus.SolidusPoint.sub P Q = ok R ∧ validSolidus R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.add (toModelPoint P) (Edwards.neg (toModelPoint Q))) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_sub_spec

theorem solidus_double : ∀ (P : SolidusPoint) (_hp : validSolidus P),
    ∃ R, solidus.SolidusPoint.double P = ok R ∧ validSolidus R ∧
      toModelPoint R = Edwards.double (toModelPoint P) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_double_spec

theorem solidus_neg : ∀ (P : SolidusPoint) (_hp : validSolidus P),
    ∃ R, solidus.SolidusPoint.neg P = ok R ∧ validSolidus R ∧
      toModelPoint R = Edwards.neg (toModelPoint P) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_neg_spec

theorem solidus_mul_scalar : ∀ (P : SolidusPoint) (s : scalar.Scalar)
    (_hp : validSolidus P) (_hs : validScalar s),
    ∃ R, solidus.SolidusPoint.mul_scalar P s = ok R ∧ validSolidus R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.scalarAction (scalarVal s) (toModelPoint P)) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_mul_scalar_spec

theorem solidus_mul_base : ∀ (s : scalar.Scalar) (_hs : validScalar s),
    ∃ R, solidus.SolidusPoint.mul_base s = ok R ∧ validSolidus R ∧
      Edwards.ProjEq (toModelPoint R) (Edwards.scalarAction (scalarVal s) Decaf.generator) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_mul_base_spec

theorem solidus_vartime_double_scalar_mul_basepoint : ∀ (a : scalar.Scalar) (P : SolidusPoint) (b : scalar.Scalar) (_hp : validSolidus P)
    (_ha : validScalar a) (_hb : validScalar b),
    ∃ R, solidus.SolidusPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧
      validSolidus R ∧ Edwards.ProjEq (toModelPoint R)
        (Edwards.add (Edwards.scalarAction (scalarVal a) (toModelPoint P))
          (Edwards.scalarAction (scalarVal b) Decaf.generator)) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_vartime_double_scalar_mul_basepoint_spec

theorem solidus_conditional_select : ∀ (P Q : SolidusPoint) (choice : U8)
    (_hp : validSolidus P) (_hq : validSolidus Q) (_hc : choice = 0#u8 ∨ choice = 1#u8),
    solidus.SolidusPoint.Insts.SubtleConditionallySelectable.conditional_select P Q choice =
      ok (if choice = 1#u8 then Q else P) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_conditional_select_spec

theorem compressed_solidus_ct_eq : ∀ (a b : CompressedSolidus),
    solidus.CompressedSolidus.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_compressed_solidus_ct_eq_spec

theorem compressed_solidus_conditional_select : ∀ (a b : CompressedSolidus) (choice : U8)
    (_hc : choice = 0#u8 ∨ choice = 1#u8),
    solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select a b choice =
      ok (if choice = 1#u8 then b else a) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_compressed_solidus_conditional_select_spec

theorem solidus_compress : ∀ (P : SolidusPoint) (_hp : validSolidus P),
    ∃ bs, solidus.SolidusPoint.compress P = ok bs ∧ FieldProofs.toByteVector bs = Decaf.compress (toModelPoint P) ∧
      ∀ Q : SolidusPoint, validSolidus Q → solidusEq P Q →
        solidus.SolidusPoint.compress P = solidus.SolidusPoint.compress Q := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_compress_spec

theorem solidus_decompress : ∀ (bs : Array U8 52#usize),
    ∃ opt, solidus.CompressedSolidus.decompress bs = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
        Decaf.decompress (FieldProofs.toByteVector bs) ∧
      (opt.flag = 1#u8 ↔ (Decaf.decompress (FieldProofs.toByteVector bs)).isSome = true) ∧
      (opt.flag = 1#u8 → leBytes bs < p ∧ leBytes bs % 2 = 0 ∧
        validSolidus opt.value ∧ solidus.SolidusPoint.compress opt.value = ok bs) ∧
      (opt.flag = 0#u8 → solidus.SolidusPoint.IDENTITY = ok opt.value ∧ validSolidus opt.value) := by
  simpa only [valid_solidus_repr, field_bytes, bytes_sum, leBytes] using!
    @SolidusProofs.rust_solidus_decompress_spec

theorem solidus_decompress_flag : ∀ (bs : CompressedSolidus),
    ∃ opt, solidus.CompressedSolidus.decompress bs = ok opt ∧
      (let value := leBytes bs
       let s := Solidus416Math.PrimeP.residue value
       let u := 1 + s ^ 2
       let v := u ^ 2 + 179500 * s ^ 2
       opt.flag = 1#u8 ↔ value < p ∧ s.val % 2 = 0 ∧
         (Solidus416Math.PrimeP.sqrtRatioM1 1 (v * u ^ 2)).1 = true) := by
  simpa only [field_bytes, bytes_sum, leBytes, Solidus416Math.PrimeP.isNeg_false]
    using! @SolidusProofs.rust_solidus_decompress_flag_spec

theorem solidus_codec_roundtrip : ∀ (P : SolidusPoint) (_hp : validSolidus P),
    ∃ bs opt, solidus.SolidusPoint.compress P = ok bs ∧ solidus.CompressedSolidus.decompress bs = ok opt ∧
      opt.flag = 1#u8 ∧ solidusEq opt.value P := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_compress_decompress_roundtrip

theorem solidus_map : ∀ (bs : Array U8 52#usize),
    ∃ P, solidus.SolidusPoint.map bs = ok P ∧ validSolidus P ∧
      toModelPoint P = Decaf.map (Solidus416Math.PrimeP.residue (Solidus416Math.PrimeP.leBytes (FieldProofs.toByteVector bs))) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_map_spec

theorem solidus_from_uniform_bytes : ∀ (bs : Array U8 104#usize),
    ∃ P, solidus.SolidusPoint.from_uniform_bytes bs = ok P ∧ validSolidus P ∧
      Edwards.ProjEq (toModelPoint P) (Decaf.fromUniformBytes (Vector.ofFn fun i => ⟨bs[i.val]!.bv⟩)) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_from_uniform_bytes_spec

theorem solidus_to_montgomery : ∀ (P : SolidusPoint) (_hp : validSolidus P),
    ∃ bs, solidus.SolidusPoint.to_montgomery P = ok bs ∧
      FieldProofs.toByteVector bs = Solidus416Math.PrimeP.toLEBytes 52 (Decaf.to_montgomery (toModelPoint P)).val ∧
      ∀ Q : SolidusPoint, validSolidus Q → solidusEq P Q →
        Decaf.to_montgomery (toModelPoint P) = Decaf.to_montgomery (toModelPoint Q) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_to_montgomery_spec

theorem solidus_hash_to_group : ∀ (msg dst : Slice U8),
    ∃ P bs, solidus.SolidusPoint.hash_to_group msg dst = ok P ∧ validSolidus P ∧
      Solidus416Math.Shake256.expandMessageXof (msg.val.map Shake256Proofs.toByte)
        (dst.val.map Shake256Proofs.toByte) 104 = some bs.toList ∧
      Edwards.ProjEq (toModelPoint P) (Decaf.fromUniformBytes bs) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_hash_to_group_spec

theorem solidus_vartime_multiscalar_mul : ∀ (scalars : Slice scalar.Scalar) (points : Slice SolidusPoint)
    (_hs : ∀ i < scalars.val.length, validScalar scalars.val[i]!)
    (_hp : ∀ i < points.val.length, validSolidus points.val[i]!),
    (solidus.SolidusPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, solidus.SolidusPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        validSolidus R ∧ Edwards.ProjEq (toModelPoint R) (EdwardsMSMProofs.multiScalarSum scalars points)) := by
  simpa only [valid_solidus_repr, scalar_repr, scalar_sum, scalarVal, solidus_repr] using! @SolidusProofs.rust_solidus_vartime_multiscalar_mul_spec


/-! ## SolSig416 -/
open SigProofs (Bytes52 DerivedKey ValidKey SigningSpec CheckTerms InvalidEncoding Commitment ascii
  hashScalar signatureChallenge window le64 halfAggEntry emptyContext)
open Shake256Proofs (ValidSponge)
theorem signing_key_from_bytes : ∀ (seed : Bytes52),
    ∃ opt, ∃ hash : Array U8 156#usize, sig.SigningKey.from_bytes seed = ok opt ∧
      hash.val = SigProofs.deriveKey seed ∧
      let a := leBytes (window hash 0 104#usize) % n
      opt.flag = (if a = 0 then 0#u8 else 1#u8) ∧
      scalarVal opt.value.scalar = a ∧
      opt.value.prefix = SigProofs.byteArray 52#usize (fun i => SigProofs.mask opt.flag hash[104 + i]!) ∧
      DerivedKey opt.value ∧
      (∃ decoded, solidus.CompressedSolidus.decompress opt.value.public.bytes = ok decoded ∧
        decoded.flag = 1#u8 ∧ decoded.value = opt.value.public.point) ∧
      (opt.flag = 0#u8 → opt.value.public.bytes = Array.repeat 52#usize 0#u8) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.signing_key_from_bytes_spec

theorem signing_key_verifying_key : ∀ (key : sig.SigningKey),
    sig.SigningKey.verifying_key key = ok key.public := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.signing_key_verifying_key

theorem verifying_key_from_bytes : ∀ (bytes : Bytes52),
    (∃ key, sig.VerifyingKey.from_bytes bytes = ok (.Ok key) ∧ key.bytes = bytes ∧ ValidKey key) ∨
    (sig.VerifyingKey.from_bytes bytes = ok (.Err .InvalidPublicKey) ∧
      (Solidus416Math.Decaf.decompress (FieldProofs.toByteVector bytes) = none ∨
        ∃ I, solidus.SolidusPoint.IDENTITY = ok I ∧ solidus.SolidusPoint.compress I = ok bytes)) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.verifying_key_from_bytes_spec

theorem verifying_key_to_bytes : ∀ (key : sig.VerifyingKey),
    sig.VerifyingKey.to_bytes key = ok key.bytes := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.verifying_key_to_bytes

theorem verifying_key_from_point (point : SolidusPoint) (hp : validSolidus point) :
    let q := SolidusProofs.quotientPoint point ((valid_solidus_repr point).mpr hp)
    (sig.VerifyingKey.from_point point = ok (.Err .InvalidPublicKey) ↔ q = 0) ∧
    (q ≠ 0 → ∃ key, sig.VerifyingKey.from_point point = ok (.Ok key) ∧ key.point = point ∧
      SolidusPoint.compress point = ok key.bytes) :=
  SigProofs.verifying_key_from_point_spec point ((valid_solidus_repr point).mpr hp)

theorem verifying_key_as_bytes (key : sig.VerifyingKey) :
    sig.VerifyingKey.as_bytes key = ok key.bytes :=
  SigProofs.verifying_key_as_bytes key

theorem verifying_key_as_point : ∀ (key : sig.VerifyingKey),
    sig.VerifyingKey.as_point key = ok key.point := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.verifying_key_as_point

theorem signature_from_bytes : ∀ (bs : Array U8 104#usize), sig.Signature.from_bytes bs = ok bs := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.signature_from_bytes

theorem signature_to_bytes : ∀ (signature : sig.Signature), sig.Signature.to_bytes signature = ok signature := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.signature_to_bytes

theorem signature_from_components (r : CompressedSolidus) (s : Scalar) (hs : validScalar s) :
    ∃ signature response, sig.Signature.from_components r s = ok signature ∧
      Scalar.to_bytes s = ok response ∧ leBytes response = scalarVal s ∧
      window signature 0 52#usize = r ∧ window signature 52 52#usize = response := by
  scalar_spec (SigProofs.signature_from_components_spec r s ((scalar_repr s).mpr hs))

theorem signature_from_point_components (point : SolidusPoint) (s : Scalar)
    (hp : validSolidus point) (hs : validScalar s) :
    ∃ r signature response, SolidusPoint.compress point = ok r ∧
      sig.Signature.from_components r s = ok signature ∧ Scalar.to_bytes s = ok response ∧
      leBytes response = scalarVal s ∧ window signature 0 52#usize = r ∧
      window signature 52 52#usize = response := by
  scalar_spec (SigProofs.signature_from_point_components_spec point s
    ((valid_solidus_repr point).mpr hp) ((scalar_repr s).mpr hs))

theorem signature_as_bytes (signature : sig.Signature) :
    sig.Signature.as_bytes signature = ok signature :=
  SigProofs.signature_as_bytes signature

theorem signature_commitment : ∀ (signature : sig.Signature),
    sig.signature_commitment signature = ok (window signature 0 52#usize) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.signature_commitment_spec

theorem signature_response : ∀ (signature : sig.Signature),
    sig.signature_response signature = sig.decode_response (window signature 52 52#usize) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.signature_response_spec

theorem sign : ∀ (key : sig.SigningKey) (msg : Slice U8) (_hk : validScalar key.scalar),
    ∃ out, key.sign msg = ok out ∧ SigningSpec key msg emptyContext none out := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_spec

theorem sign_with_context : ∀ (key : sig.SigningKey) (msg ctx : Slice U8) (_hk : validScalar key.scalar),
    if 255 < ctx.val.length then key.sign_with_context msg ctx = ok (.Err .InvalidContext)
    else ∃ out, key.sign_with_context msg ctx = ok (.Ok out) ∧ SigningSpec key msg ctx none out := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_with_context_spec

theorem sign_hedged : ∀ (key : sig.SigningKey) (msg : Slice U8) (aux : Bytes52)
    (_hk : validScalar key.scalar),
    ∃ out, key.sign_hedged msg aux = ok out ∧ SigningSpec key msg emptyContext (some aux) out := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_hedged_spec

theorem sign_hedged_with_context : ∀ (key : sig.SigningKey) (msg ctx : Slice U8) (aux : Bytes52)
    (_hk : validScalar key.scalar),
    if 255 < ctx.val.length then key.sign_hedged_with_context msg ctx aux = ok (.Err .InvalidContext)
    else ∃ out, key.sign_hedged_with_context msg ctx aux = ok (.Ok out) ∧
      SigningSpec key msg ctx (some aux) out := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_hedged_with_context_spec

theorem verify : ∀ (key : sig.VerifyingKey) (msg : Slice U8) (signature : sig.Signature),
    sig.VerifyingKey.verify key msg signature =
      sig.VerifyingKey.verify_with_context key msg emptyContext signature := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.verify_spec

attribute [local irreducible] sig.VerifyingKey.verify_with_context SigProofs.CheckTerms
  SigProofs.InvalidEncoding SigProofs.hashScalar

theorem verify_with_context (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (hA : SolidusProofs.ValidSolidusRust key.point) :
    if 255 < ctx.val.length then key.verify_with_context msg ctx signature = ok (.Err .InvalidContext)
    else if InvalidEncoding signature then key.verify_with_context msg ctx signature = ok (.Err .InvalidSignature)
    else ∃ R s c, ∃ hR : SolidusProofs.ValidSolidusRust R, CheckTerms key msg ctx signature R s c ∧
      key.verify_with_context msg ctx signature =
        ok (if scalarVal s • SigProofs.generator = SolidusProofs.quotientPoint R hR + scalarVal c • SolidusProofs.quotientPoint key.point hA
          then .Ok () else .Err .VerificationFailed) := by
  have result := SigProofs.verify_with_context_spec key msg ctx signature hA
  by_cases tooLong : 255 < ctx.val.length
  · rw [ite_eq_left tooLong] at result ⊢
    exact result
  rw [ite_eq_right tooLong] at result ⊢
  by_cases invalid : InvalidEncoding signature
  · rw [ite_eq_left invalid] at result ⊢
    exact result
  rw [ite_eq_right invalid] at result ⊢
  obtain ⟨R, s, c, hR, terms, equation⟩ := result
  refine ⟨R, s, c, hR, terms, ?_⟩
  have sv : SigProofs.scalarVal s = scalarVal s := scalar_sum s
  have cv : SigProofs.scalarVal c = scalarVal c := scalar_sum c
  simpa only [sv, cv] using equation

theorem batch_entry_terms : ∀ (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (weight : U128),
    if 255 < ctx.val.length then sig.batch_entry_terms key msg ctx signature weight = ok (.Err .InvalidContext)
    else if InvalidEncoding signature then sig.batch_entry_terms key msg ctx signature weight = ok (.Err .InvalidSignature)
    else ∃ R s c out, sig.batch_entry_terms key msg ctx signature weight = ok (.Ok out) ∧
      CheckTerms key msg ctx signature R s c ∧
      out.key_point = key.point ∧ out.commitment_point = R ∧
      validScalar out.base_scalar ∧ validScalar out.key_scalar ∧ validScalar out.commitment_scalar ∧
      scalarVal out.base_scalar = (weight.val * scalarVal s) % n ∧
      (scalarVal out.key_scalar + weight.val * scalarVal c) % n = 0 ∧
      (scalarVal out.commitment_scalar + weight.val) % n = 0 := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.batch_entry_terms_spec

theorem half_agg_transcript : ∀ (count : Usize),
    ∃ st, sig.half_agg_transcript count = ok st ∧
      ValidSponge st (le64 count) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.half_agg_transcript_spec

theorem half_agg_transcript_entry : ∀ (st : shake256.Shake256) (acc : List U8) (_h : ValidSponge st acc)
    (key : sig.VerifyingKey) (ctx msg : Slice U8) (r : Bytes52),
    if 255 < ctx.val.length then sig.half_agg_transcript_entry st key ctx msg r = ok (.Err .InvalidContext, st)
    else ∃ out, sig.half_agg_transcript_entry st key ctx msg r = ok (.Ok (), out) ∧
      ValidSponge out (acc ++ halfAggEntry key ctx msg r) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.half_agg_transcript_entry_spec

theorem half_agg_weight : ∀ (transcript : Array U8 64#usize) (idx : Usize),
    ∃ z, sig.half_agg_weight transcript idx = ok z ∧ validScalar z ∧
      scalarVal z = hashScalar (ascii "Solidus416/half-agg-weight") (transcript.val ++ le64 idx) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.half_agg_weight_spec

theorem half_agg_entry_terms : ∀ (key : sig.VerifyingKey) (ctx msg : Slice U8)
    (r : Bytes52) (z : scalar.Scalar) (_hz : validScalar z),
    if 255 < ctx.val.length then sig.half_agg_entry_terms key ctx msg r z = ok (.Err .InvalidContext)
    else if Decaf.decompress (FieldProofs.toByteVector r) = none then
      sig.half_agg_entry_terms key ctx msg r z = ok (.Err .InvalidSignature)
    else ∃ R zc, sig.half_agg_entry_terms key ctx msg r z = ok (.Ok (R, zc)) ∧
      Commitment r R ∧ validScalar zc ∧ scalarVal zc = (scalarVal z * signatureChallenge r key msg ctx) % n := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.half_agg_entry_terms_spec

theorem sign_verify : ∀ (key : sig.SigningKey) (msg : Slice U8)
    (_hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (_run : key.sign msg = ok out) (_accepted : out.flag = 1#u8),
    key.public.verify msg out.value = ok (.Ok ()) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_verify_completeness

theorem sign_hedged_verify : ∀ (key : sig.SigningKey) (msg : Slice U8) (aux : Bytes52)
    (_hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (_run : key.sign_hedged msg aux = ok out) (_accepted : out.flag = 1#u8),
    key.public.verify msg out.value = ok (.Ok ()) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_hedged_verify_completeness

theorem sign_with_context_verify : ∀ (key : sig.SigningKey) (msg ctx : Slice U8)
    (_hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (_run : key.sign_with_context msg ctx = ok (.Ok out)) (_accepted : out.flag = 1#u8),
    key.public.verify_with_context msg ctx out.value = ok (.Ok ()) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_with_context_verify_completeness

theorem sign_hedged_with_context_verify : ∀ (key : sig.SigningKey) (msg ctx : Slice U8)
    (aux : Bytes52) (_hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (_run : key.sign_hedged_with_context msg ctx aux = ok (.Ok out)) (_accepted : out.flag = 1#u8),
    key.public.verify_with_context msg ctx out.value = ok (.Ok ()) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sign_hedged_with_context_verify_completeness

theorem batch_equation : ∀ (weight s c b k r : Nat) (R A : Decaf.Point)
    (_base : b = weight * s % n) (_key : (k + weight * c) % n = 0) (_commit : (r + weight) % n = 0),
    b • SigProofs.generator + k • A + r • R = weight • (s • SigProofs.generator - (R + c • A)) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.batch_weighted_equation

theorem half_aggregation_equation : ∀ {ι : Type} (indices : Finset ι) (z s c : ι → Nat)
    (R A : ι → Decaf.Point)
    (_equation : ∀ i ∈ indices, s i • SigProofs.generator = R i + c i • A i),
    ((∑ i ∈ indices, z i * s i) % n) • SigProofs.generator =
      (∑ i ∈ indices, z i • R i) + (∑ i ∈ indices, (z i * c i) • A i) := by
  simpa only [SigProofs.ValidScalar, SigProofs.scalarVal, scalar_repr, scalar_sum, scalarVal, bytes_sum, leBytes] using! @SigProofs.sum_weighted_equations


/-! ## Constants, predicates, and Rust trait entry points -/

theorem field_zero : validField FieldElement.ZERO ∧ fieldVal FieldElement.ZERO = 0 :=
  ⟨FieldProofs.rust_zero_valid, (field_sum _).symm.trans FieldProofs.rust_zero_nat⟩

theorem field_one :
    ∃ r, FieldElement.ONE = ok r ∧ validField r ∧ fieldVal r % p = 1 := by
  field_spec FieldCompleteProofs.rust_one_spec

theorem field_minus_one :
    ∃ r, FieldElement.MINUS_ONE = ok r ∧ validField r ∧ (fieldVal r + 1) % p = 0 := by
  obtain ⟨r, e, hr, eq, _⟩ := FieldProofs.rust_minus_one_spec
  have value : fieldVal r = p - 1 := (field_sum r).symm.trans eq
  refine ⟨r, e, hr, ?_⟩
  rw [value]
  decide

theorem field_ct_eq (a b : FieldElement) (ha : validField a) (hb : validField b) :
    FieldElement.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if fieldVal a % p = fieldVal b % p then 1#u8 else 0#u8) := by
  field_spec (FieldCompleteProofs.rust_ct_eq_spec a b ((field_repr a).mpr ha) ((field_repr b).mpr hb))

theorem field_is_zero (a : FieldElement) (ha : validField a) :
    FieldElement.is_zero a = ok (if fieldVal a % p = 0 then 1#u8 else 0#u8) := by
  field_spec (FieldCompleteProofs.rust_is_zero_spec a ((field_repr a).mpr ha))

theorem field_is_negative (a : FieldElement) (ha : validField a) :
    FieldElement.is_negative a = ok (if fieldVal a % p % 2 = 1 then 1#u8 else 0#u8) := by
  have value : (FieldProofs.toField a).val = fieldVal a % p := by
    rw [FieldProofs.toField_val, field_sum, modulus_eq]
    rfl
  have parity := congrArg (fun x : Nat => x % 2 = 1) value
  have run := FieldCompleteProofs.rust_is_negative_spec a ((field_repr a).mpr ha)
  by_cases negative : fieldVal a % p % 2 = 1
  · have h : (FieldProofs.toField a).val % 2 = 1 := Eq.mpr parity negative
    rw [ite_eq_left h] at run
    rw [ite_eq_left negative]
    exact run
  · have h : (FieldProofs.toField a).val % 2 ≠ 1 := mt (Eq.mp parity) negative
    rw [ite_eq_right h] at run
    rw [ite_eq_right negative]
    exact run

theorem field_select (a b : FieldElement) (choice : U8) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      validField r ∧ (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) :=
  FieldProofs.rust_conditional_select_spec a b choice ha hb

theorem scalar_from_u64 (value : U64) :
    ∃ s, Scalar.from_u64 value = ok s ∧ validScalar s ∧ scalarVal s = value.val := by
  scalar_spec (ScalarProofs.rust_scalar_from_u64_spec value)

theorem scalar_minus_one :
    ∃ s, Scalar.MINUS_ONE = ok s ∧ validScalar s ∧ scalarVal s = n - 1 := by
  scalar_spec ScalarCompleteProofs.rust_scalar_minus_one_spec

theorem clone_entry_points (a : FieldElement) (s : Scalar) (P : EdwardsPoint) (Q : SolidusPoint) :
    FieldElement.Insts.CoreCloneClone.clone a = ok a ∧
    Scalar.Insts.CoreCloneClone.clone s = ok s ∧
    EdwardsPoint.Insts.CoreCloneClone.clone P = ok P ∧
    SolidusPoint.Insts.CoreCloneClone.clone Q = ok Q :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem solidus_zeroize (P : SolidusPoint) :
    SolidusPoint.Insts.ZeroizeZeroize.zeroize P = SolidusPoint.IDENTITY := by
  simp only [SolidusPoint.Insts.ZeroizeZeroize.zeroize, SolidusPoint.IDENTITY.eq_def,
    EdwardsCoreProofs.rust_edwards_zeroize_spec]

theorem field_add_traits (a b : FieldElement) :
    FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add a b = FieldElement.add a b ∧
    Shared0FieldElement.Insts.CoreOpsArithAddShared0FieldElementFieldElement.add a b = FieldElement.add a b :=
  ⟨rfl, rfl⟩

theorem field_sub_traits (a b : FieldElement) :
    FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub a b = FieldElement.sub a b ∧
    Shared0FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub a b = FieldElement.sub a b ∧
    FieldElement.Insts.CoreOpsArithSubShared0FieldElementFieldElement.sub a b = FieldElement.sub a b ∧
    Shared0FieldElement.Insts.CoreOpsArithSubShared0FieldElementFieldElement.sub a b = FieldElement.sub a b :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem field_mul_traits (a b : FieldElement) :
    FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul a b = FieldElement.mul a b ∧
    Shared0FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul a b = FieldElement.mul a b ∧
    FieldElement.Insts.CoreOpsArithMulShared0FieldElementFieldElement.mul a b = FieldElement.mul a b ∧
    FieldElement.Insts.CoreOpsArithMulAssignFieldElement.mul_assign a b = FieldElement.mul a b :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem field_neg_trait (a : FieldElement) :
    FieldElement.Insts.CoreOpsArithNegFieldElement.neg a = FieldElement.neg a := rfl

theorem scalar_arithmetic_traits (a b : Scalar) :
    Scalar.Insts.CoreOpsArithSubShared0ScalarScalar.sub a b = Scalar.sub a b ∧
    Scalar.Insts.CoreOpsArithMulScalarScalar.mul a b = Scalar.mul a b ∧
    Scalar.Insts.CoreOpsArithNegScalar.neg a = Scalar.neg a :=
  ⟨rfl, rfl, rfl⟩

theorem edwards_arithmetic_traits (P Q : EdwardsPoint) :
    Shared0EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P =
      EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P ∧
    Shared1EdwardsPoint.Insts.CoreOpsArithSubShared0EdwardsPointEdwardsPoint.sub P Q = EdwardsPoint.sub P Q ∧
    EdwardsPoint.Insts.CoreOpsArithSubEdwardsPointEdwardsPoint.sub P Q = EdwardsPoint.sub P Q ∧
    EdwardsPoint.Insts.CoreOpsArithSubShared0EdwardsPointEdwardsPoint.sub P Q = EdwardsPoint.sub P Q :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem shake256_zeroize (st : shake256.Shake256) :
    shake256.Shake256.Insts.ZeroizeZeroize.zeroize st = ok Shake256Proofs.empty :=
  Shake256Proofs.zeroize_spec st

theorem shake256_drop (st : shake256.Shake256) :
    shake256.Shake256.Insts.CoreOpsDropDrop.drop st = ok Shake256Proofs.empty :=
  Shake256Proofs.drop_spec st

theorem signing_key_drop (key : sig.SigningKey) :
    sig.SigningKey.Insts.CoreOpsDropDrop.drop key =
      ok {key with scalar := Array.repeat 7#usize 0#u64, «prefix» := Array.repeat 52#usize 0#u8} :=
  ContractBridge.signing_key_drop key

theorem signature_identity_key_rejected (I : SolidusPoint) (bytes : Bytes52)
    (identity : SolidusPoint.IDENTITY = ok I) (encoding : SolidusPoint.compress I = ok bytes) :
    sig.VerifyingKey.from_bytes bytes = ok (.Err .InvalidPublicKey) :=
  ContractBridge.signature_identity_key_rejected I bytes identity encoding



/-! ## Group laws -/

abbrev EdwardsClass := EdwardsCoreProofs.EdwardsGroup
abbrev SolidusClass := Decaf.Point

def edwardsClass (P : EdwardsPoint) (hP : onEdwardsCurve P) : EdwardsClass :=
  EdwardsCoreProofs.rustClass P ((on_curve_repr P).mpr hP)

def solidusClass (P : SolidusPoint) (hP : validSolidus P) : SolidusClass :=
  SolidusProofs.quotientPoint P ((valid_solidus_repr P).mpr hP)

theorem edwards_class_equality {P Q : EdwardsPoint} (hP : onEdwardsCurve P) (hQ : onEdwardsCurve Q) :
    edwardsClass P hP = edwardsClass Q hQ ↔ edwardsEq P Q :=
  EdwardsCoreProofs.pointClass_eq.trans (edwards_repr P Q)

theorem solidus_class_equality {P Q : SolidusPoint} (hP : validSolidus P) (hQ : validSolidus Q) :
    solidusClass P hP = solidusClass Q hQ ↔ solidusEq P Q :=
  (SolidusProofs.quotientPoint_eq ((valid_solidus_repr P).mpr hP)
    ((valid_solidus_repr Q).mpr hQ)).trans (solidus_repr P Q)

theorem edwards_add_class (P Q : EdwardsPoint) (hP : onEdwardsCurve P) (hQ : onEdwardsCurve Q) :
    ∃ R, EdwardsPoint.add P Q = ok R ∧ ∃ hR : onEdwardsCurve R,
      edwardsClass R hR = edwardsClass P hP + edwardsClass Q hQ := by
  obtain ⟨R, e, hR, model⟩ := edwards_add P Q hP hQ
  refine ⟨R, e, hR, ?_⟩
  exact EdwardsCoreProofs.pointClass_eq.mpr model

theorem solidus_add_class (P Q : SolidusPoint) (hP : validSolidus P) (hQ : validSolidus Q) :
    ∃ R, SolidusPoint.add P Q = ok R ∧ ∃ hR : validSolidus R,
      solidusClass R hR = solidusClass P hP + solidusClass Q hQ := by
  obtain ⟨R, e, hR, model⟩ := solidus_add P Q hP hQ
  let p := (valid_solidus_repr P).mpr hP
  let q := (valid_solidus_repr Q).mpr hQ
  let r := (valid_solidus_repr R).mpr hR
  refine ⟨R, e, hR, (SigProofs.decafClass_eq r.1.2 (Edwards.add_complete p.1.2 q.1.2) r.2
    (Decaf.even_add p.1.2 q.1.2 p.2 q.2)).mpr ?_⟩
  exact (Decaf.decafEq_iff_torsion r.1.2 (Edwards.add_complete p.1.2 q.1.2)).mpr (Or.inl model)

theorem solidus_mul_base_class (s : Scalar) (hs : validScalar s) :
    ∃ R, SolidusPoint.mul_base s = ok R ∧ ∃ hR : validSolidus R,
      solidusClass R hR = scalarVal s • SigProofs.generator := by
  obtain ⟨R, e, hR, eq⟩ := SigProofs.quotient_mul_base s ((scalar_repr s).mpr hs)
  refine ⟨R, e, (valid_solidus_repr R).mp hR, ?_⟩
  simpa only [solidusClass, SigProofs.scalarVal, scalar_sum, scalarVal] using eq

theorem edwards_group_laws (P Q R : EdwardsClass) :
    (P + Q) + R = P + (Q + R) ∧ P + Q = Q + P ∧ P + 0 = P ∧ P + (-P) = 0 :=
  ⟨add_assoc P Q R, add_comm P Q, add_zero P, add_neg_cancel P⟩

theorem solidus_group_laws (P Q R : SolidusClass) :
    (P + Q) + R = P + (Q + R) ∧ P + Q = Q + P ∧ P + 0 = P ∧ P + (-P) = 0 ∧ n • P = 0 :=
  ⟨add_assoc P Q R, add_comm P Q, add_zero P, add_neg_cancel P, SigProofs.decaf_period P⟩

theorem signature_verify_rejects_context (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (tooLong : 255 < ctx.val.length) :
    key.verify_with_context msg ctx signature = ok (.Err .InvalidContext) :=
  SigProofs.verify_with_context_rejects_context key msg ctx signature tooLong

theorem signature_verify_rejects_noncanonical (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (hCtx : ctx.val.length ≤ 255)
    (bad : Decaf.decompress (FieldProofs.toByteVector (window signature 0 52#usize)) = none ∨
      n ≤ leBytes (window signature 52 52#usize)) :
    key.verify_with_context msg ctx signature = ok (.Err .InvalidSignature) := by
  apply SigProofs.verify_with_context_rejects_encoding key msg ctx signature hCtx
  simpa only [InvalidEncoding, bytes_sum, leBytes, order_eq] using bad



theorem signature_verify_plain_equation (key : sig.VerifyingKey) (msg : Slice U8)
    (signature : sig.Signature) (hA : validSolidus key.point) :
    (if InvalidEncoding signature then key.verify msg signature = ok (.Err .InvalidSignature)
    else ∃ R s c, ∃ hR : validSolidus R, CheckTerms key msg emptyContext signature R s c ∧
      key.verify msg signature =
        ok (if scalarVal s • SigProofs.generator = solidusClass R hR + scalarVal c • solidusClass key.point hA
          then .Ok () else .Err .VerificationFailed)) := by
  rw [SigProofs.verify_spec]
  have spec := SigProofs.verify_with_context_spec key msg emptyContext signature ((valid_solidus_repr _).mpr hA)
  have len : ¬ 255 < emptyContext.val.length := by decide
  rw [ite_eq_right len] at spec
  by_cases bad : InvalidEncoding signature
  · rw [ite_eq_left bad] at spec ⊢
    exact spec
  · rw [ite_eq_right bad] at spec ⊢
    obtain ⟨R, s, c, hR, terms, check⟩ := spec
    refine ⟨R, s, c, (valid_solidus_repr R).mp hR, terms, ?_⟩
    have sValue : SigProofs.scalarVal s = scalarVal s := scalar_sum s
    have cValue : SigProofs.scalarVal c = scalarVal c := scalar_sum c
    have converted : key.verify_with_context msg emptyContext signature =
        ok (if SigProofs.scalarVal s • SigProofs.generator =
          solidusClass R ((valid_solidus_repr R).mp hR) +
            SigProofs.scalarVal c • solidusClass key.point hA
          then .Ok () else .Err .VerificationFailed) := check
    simpa only [sValue, cValue] using converted


theorem half_aggregation_reduced_equation {ι : Type} (indices : Finset ι) (z s c : ι → Nat)
    (R A : ι → SolidusClass)
    (each : ∀ i ∈ indices, s i • SigProofs.generator = R i + c i • A i) :
    ((∑ i ∈ indices, z i * s i) % n) • SigProofs.generator =
      (∑ i ∈ indices, z i • R i) + (∑ i ∈ indices, ((z i * c i) % n) • A i) := by
  have sumEq : (∑ i ∈ indices, ((z i * c i) % n) • A i) = ∑ i ∈ indices, (z i * c i) • A i := by
    apply Finset.sum_congr rfl
    intro i _
    exact SigProofs.nsmul_mod (SigProofs.decaf_period (A i)) _
  rw [sumEq]
  exact SigProofs.sum_weighted_equations indices z s c R A each

theorem valid_signatures_satisfy_half_aggregation {count : Nat} (digest : Array U8 64#usize)
    (keys : Fin count → sig.VerifyingKey) (messages contexts : Fin count → Slice U8)
    (signatures : Fin count → sig.Signature) (indices : Fin count → Usize)
    (_indexValue : ∀ i, (indices i).val = i.val)
    (hKeys : ∀ i, validSolidus (keys i).point)
    (verified : ∀ i, (keys i).verify_with_context (messages i) (contexts i) (signatures i) = ok (.Ok ())) :
    ∃ (R : Fin count → SolidusPoint) (s z zc : Fin count → scalar.Scalar),
      ∃ hR : ∀ i, validSolidus (R i),
        (∀ i, sig.half_agg_weight digest (indices i) = ok (z i) ∧
          sig.signature_response (signatures i) = ok (.Ok (s i)) ∧
          sig.half_agg_entry_terms (keys i) (contexts i) (messages i)
            (window (signatures i) 0 52#usize) (z i) = ok (.Ok (R i, zc i))) ∧
        ((∑ i, scalarVal (z i) * scalarVal (s i)) % n) • SigProofs.generator =
          (∑ i, scalarVal (z i) • solidusClass (R i) (hR i)) +
          (∑ i, scalarVal (zc i) • solidusClass (keys i).point (hKeys i)) := by
  obtain ⟨R, s, z, zc, hR, runs, equation⟩ :=
    ContractBridge.verified_half_aggregation digest keys messages contexts signatures indices
      (fun i => (valid_solidus_repr _).mpr (hKeys i)) verified
  refine ⟨R, s, z, zc, fun i => (valid_solidus_repr _).mp (hR i), runs, ?_⟩
  have value (t : scalar.Scalar) : SigProofs.scalarVal t = scalarVal t := scalar_sum t
  have converted : ((∑ i, SigProofs.scalarVal (z i) * SigProofs.scalarVal (s i)) % n) • SigProofs.generator =
      (∑ i, SigProofs.scalarVal (z i) • solidusClass (R i) ((valid_solidus_repr _).mp (hR i))) +
      (∑ i, SigProofs.scalarVal (zc i) • solidusClass (keys i).point (hKeys i)) := equation
  simpa only [value] using converted

theorem x416_basepoint :
    ∃ u, montgomery.X416_BASEPOINT_BYTES = ok u ∧ leBytes u = 2 := by
  refine ⟨MontgomeryProofs.x416BasepointBytes, ?_, ?_⟩
  · rw [montgomery.X416_BASEPOINT_BYTES.eq_def]
    exact FieldProofs.update_ok _ _ _ (by decide)
  · simpa only [field_bytes, bytes_sum, leBytes] using MontgomeryProofs.x416_basepoint_value



private def halfAggTranscriptDst : Slice U8 :=
  (Array.make 30#usize (ascii "Solidus416/half-agg-transcript") (by decide)).to_slice

/-- The protocol transcript includes the entry count and the length of each message. -/
theorem half_aggregation_transcript (count : Usize)
    (entries : List (sig.VerifyingKey × Slice U8 × Slice U8 × Bytes52))
    (_count : count.val = entries.length)
    (contexts : ∀ entry ∈ entries, entry.2.1.val.length ≤ 255) :
    ∃ digest, (do
      let st ← sig.half_agg_transcript count
      let st ← entries.foldlM (fun st (entry : sig.VerifyingKey × Slice U8 × Slice U8 × Bytes52) => do
        let (_, st) ← sig.half_agg_transcript_entry st entry.1 entry.2.1 entry.2.2.1 entry.2.2.2
        ok st) st
      shake256.Shake256.finalize_xof_dst st halfAggTranscriptDst (Array.repeat 64#usize 0#u8)) =
      ok digest ∧
      Solidus416Math.Shake256.expandMessageXof
        ((le64 count ++ entries.flatMap
          (fun entry => halfAggEntry entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)).map Shake256Proofs.toByte)
        ((ascii "Solidus416/half-agg-transcript").map Shake256Proofs.toByte) 64 =
        some (digest.val.map Shake256Proofs.toByte) := by
  obtain ⟨start, run, hStart⟩ := SigProofs.half_agg_transcript_spec count
  let update (st : shake256.Shake256) (entry : sig.VerifyingKey × Slice U8 × Slice U8 × Bytes52) := do
    let (_, st) ← sig.half_agg_transcript_entry st entry.1 entry.2.1 entry.2.2.1 entry.2.2.2
    ok st
  let wire (entry : sig.VerifyingKey × Slice U8 × Slice U8 × Bytes52) :=
    halfAggEntry entry.1 entry.2.1 entry.2.2.1 entry.2.2.2
  have read (entries : List (sig.VerifyingKey × Slice U8 × Slice U8 × Bytes52))
      (st : shake256.Shake256) (acc : List U8) (hst : ValidSponge st acc)
      (valid : ∀ entry ∈ entries, entry.2.1.val.length ≤ 255) :
      ∃ out, entries.foldlM update st = ok out ∧ ValidSponge out (acc ++ entries.flatMap wire) := by
    induction entries generalizing st acc with
    | nil => exact ⟨st, rfl, by simpa only [List.flatMap_nil, List.append_nil] using hst⟩
    | cons e es ih =>
      have guard := valid e (by simp)
      have step := SigProofs.half_agg_transcript_entry_spec st acc hst e.1 e.2.1 e.2.2.1 e.2.2.2
      rw [ite_eq_right (Nat.not_lt.mpr guard)] at step
      obtain ⟨next, en, hn⟩ := step
      obtain ⟨out, eo, ho⟩ := ih next (acc ++ wire e) hn (fun x hx => valid x (List.mem_cons_of_mem _ hx))
      have one : update st e = ok next := by
        change Std.bind (sig.half_agg_transcript_entry st e.1 e.2.1 e.2.2.1 e.2.2.2)
          (fun pair => ok pair.2) = _
        rw [en, bind_ok]
      refine ⟨out, ?_, ?_⟩
      · rw [List.foldlM_cons, one]
        change Std.bind (ok next) _ = _
        rwa [bind_ok]
      · simpa only [List.flatMap_cons, List.append_assoc] using ho
  obtain ⟨st, es, hs⟩ := read entries start _ hStart contexts
  obtain ⟨digest, ed, ld⟩ := Shake256Proofs.finalize_xof_dst_spec _ _ halfAggTranscriptDst
    (Array.repeat 64#usize 0#u8) hs (by decide) (by decide)
  refine ⟨digest, ?_, ?_⟩
  · change Std.bind (sig.half_agg_transcript count) (fun st =>
      Std.bind (entries.foldlM update st) _) = _
    rw [run, bind_ok, es, bind_ok]
    exact ed
  · simpa only [halfAggTranscriptDst, Array.val_to_slice, Array.make_val, wire,
      show (64#usize : Usize).val = 64 from rfl] using ld

end Solidus416Core.SoundnessContract
