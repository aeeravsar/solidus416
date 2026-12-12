import Solidus416Core.MathlibBridge
import Solidus416Core.MontgomeryProofs
import Solidus416Core.SigProofs

/-! Representation changes used in the public arithmetic contract. -/

open Aeneas Aeneas.Std Result solidus416
open Solidus416Math
open scoped BigOperators Classical

namespace Solidus416Core.ContractBridge

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

open PrimeP (residue residue_eq res_add res_mul res_pow d)
open EdwardsCoreProofs (toModelPoint OnCurveRust onCurveRust_iff)
open SolidusProofs (ValidSolidusRust)

theorem field_sum (a : field.FieldElement) :
    FieldProofs.toNatRust a = ∑ i ∈ Finset.range 8, a[i]!.val * 2 ^ (52 * i) := by
  let B := 2 ^ 52
  change a[0]!.val + B * (a[1]!.val + B * (a[2]!.val + B * (a[3]!.val +
    B * (a[4]!.val + B * (a[5]!.val + B * (a[6]!.val + B * a[7]!.val)))))) = _
  simp only [B, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul, Nat.reducePow]
  omega

theorem scalar_sum (s : scalar.Scalar) :
    ScalarProofs.toNatRust s = ∑ i ∈ Finset.range 7, s[i]!.val * 2 ^ (64 * i) := by
  change ScalarProofs.decode (ScalarProofs.digit s) 7 = _
  simpa only [ScalarProofs.digit, Array.getElem!_Nat_eq] using
    ScalarProofs.decode_eq_sum (ScalarProofs.digit s) 7

theorem bytes_sum {size : Usize} (bs : Array U8 size) :
    ScalarCompleteProofs.bytesToNat bs = ∑ i ∈ Finset.range size.val, bs[i]!.val * 256 ^ i := by
  unfold ScalarCompleteProofs.bytesToNat
  induction size.val with
  | zero => simp only [ScalarCompleteProofs.digits, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [ScalarCompleteProofs.digits, Finset.sum_range_succ, ih, Nat.mul_comm (256 ^ k)]
    simp only [ScalarCompleteProofs.byte, Array.getElem!_Nat_eq]

theorem field_bytes {size : Usize} (bs : Array U8 size) :
    FieldProofs.bytesToNat bs = ScalarCompleteProofs.bytesToNat bs := by
  rw [SigProofs.bytes_nat_list]
  simp only [FieldProofs.decodeBytes_leDigits, Array.property, FieldProofs.bytesToNat, Array.getElem!_Nat_eq]

theorem bytes52_injective : Function.Injective (FieldProofs.bytesToNat (n := 52#usize)) := by
  intro a b h
  have wire : FieldProofs.toByteVector a = FieldProofs.toByteVector b := by
    have eq := congrArg (PrimeP.toLEBytes 52) h
    rw [← FieldProofs.leBytes_toByteVector a, ← FieldProofs.leBytes_toByteVector b,
      PrimeP.toLEBytes_leBytes, PrimeP.toLEBytes_leBytes] at eq
    exact eq
  apply FieldProofs.array_ext_of_reads
  intro i hi
  change i < 52 at hi
  apply UScalar.eq_of_val_eq
  have byte := congrArg (fun v : Vector UInt8 52 => v[i]) wire
  rw [FieldProofs.vector_byte a i hi, FieldProofs.vector_byte b i hi] at byte
  exact congrArg UInt8.toNat byte

theorem field_valid (a : field.FieldElement) :
    FieldProofs.ValidRust a ↔ ∀ i < 8, a[i]!.val < 2 ^ 52 := Iff.rfl

theorem residue_zero (k : Nat) : residue k = 0 ↔ k % p = 0 := residue_eq

theorem residue_one (k : Nat) : residue k = 1 ↔ k % p = 1 := residue_eq

theorem residue_neg {r a : Nat} :
    residue r = -residue a ↔ (r + a) % p = 0 := by
  rw [← residue_zero, res_add]
  constructor <;> intro h <;> grobner

theorem residue_sub {r a b : Nat} :
    residue r = residue a - residue b ↔ (r + b) % p = a % p := by
  rw [← residue_eq, res_add]
  constructor <;> intro h <;> grobner

theorem on_curve (P : edwards.EdwardsPoint) :
    OnCurveRust P ↔
      (FieldProofs.ValidRust P.x ∧ FieldProofs.ValidRust P.y ∧
        FieldProofs.ValidRust P.z ∧ FieldProofs.ValidRust P.t) ∧
      (FieldProofs.toNatRust P.z % p ≠ 0 ∧
      ((FieldProofs.toNatRust P.x ^ 2 + FieldProofs.toNatRust P.y ^ 2) * FieldProofs.toNatRust P.z ^ 2 +
        44875 * FieldProofs.toNatRust P.x ^ 2 * FieldProofs.toNatRust P.y ^ 2) % p =
        FieldProofs.toNatRust P.z ^ 4 % p) ∧
      (FieldProofs.toNatRust P.x * FieldProofs.toNatRust P.y) % p =
        (FieldProofs.toNatRust P.z * FieldProofs.toNatRust P.t) % p := by
  let X := FieldProofs.toNatRust P.x
  let Y := FieldProofs.toNatRust P.y
  let Z := FieldProofs.toNatRust P.z
  let T := FieldProofs.toNatRust P.t
  rw [onCurveRust_iff]
  change _ ∧ ((residue Z ≠ 0 ∧
    residue Z ^ 2 * (residue X ^ 2 + residue Y ^ 2) =
      residue Z ^ 4 + d * residue X ^ 2 * residue Y ^ 2) ∧
    residue X * residue Y = residue Z * residue T) ↔ _
  rw [ne_eq, residue_zero, ← res_mul, ← res_mul, residue_eq]
  apply and_congr_right
  intro _
  apply and_congr_left'
  apply and_congr_right
  intro _
  change _ ↔ ((X ^ 2 + Y ^ 2) * Z ^ 2 + 44875 * X ^ 2 * Y ^ 2) % p = Z ^ 4 % p
  rw [← residue_eq]
  simp only [res_pow, res_add, res_mul]
  change _ ↔ _ + (-d) * _ * _ = _
  constructor <;> intro h <;> grobner

theorem edwards_eq (P Q : edwards.EdwardsPoint) :
    Edwards.ProjEq (toModelPoint P) (toModelPoint Q) ↔
      (FieldProofs.toNatRust P.x * FieldProofs.toNatRust Q.z) % p =
        (FieldProofs.toNatRust Q.x * FieldProofs.toNatRust P.z) % p ∧
      (FieldProofs.toNatRust P.y * FieldProofs.toNatRust Q.z) % p =
        (FieldProofs.toNatRust Q.y * FieldProofs.toNatRust P.z) % p := by
  simp only [Edwards.ProjEq, toModelPoint, FieldProofs.toField, ← res_mul, residue_eq]

theorem solidus_eq (P Q : solidus.SolidusPoint) :
    Decaf.DecafEq (toModelPoint P) (toModelPoint Q) ↔
      (FieldProofs.toNatRust P.x * FieldProofs.toNatRust Q.y) % p =
        (FieldProofs.toNatRust P.y * FieldProofs.toNatRust Q.x) % p := by
  simp only [Decaf.DecafEq, toModelPoint, FieldProofs.toField, ← res_mul, residue_eq]

private theorem represent_field (x : PrimeP.F) :
    ∃ a : field.FieldElement, FieldProofs.ValidRust a ∧ FieldProofs.toField a = x := by
  let v := PrimeP.toLEBytes 52 x.val
  let bs := SigProofs.byteArray 52#usize (fun i => Shake256Proofs.fromByte v[i]!)
  have bytes : FieldProofs.toByteVector bs = v := by
    apply Vector.ext
    intro i hi
    rw [FieldProofs.vector_byte bs i hi, SigProofs.byteArray_get _ _ _ hi]
    change Shake256Proofs.toByte (Shake256Proofs.fromByte v[i]!) = _
    rw [Shake256Proofs.toByte_fromByte, getElem!_pos v i hi]
  obtain ⟨a, _, ha, eq⟩ := FieldCompleteProofs.rust_from_bytes_mod_p_math_spec bs
  refine ⟨a, ha, ?_⟩
  rw [eq, bytes, PrimeP.leBytes_toLEBytes (x.isLt.trans (by decide : p < 256^52))]
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

attribute [local irreducible] Edwards.double edwards.EdwardsPoint.double
  PrimeP.sqrt_ratio_m1 PrimeP.sqrtRatioM1 field.FieldElement.sqrt_ratio_m1
  Decaf.compress Decaf.decompress solidus.SolidusPoint.compress

theorem solidus_valid (P : solidus.SolidusPoint) :
    ValidSolidusRust P ↔ OnCurveRust P ∧
      ∃ R : edwards.EdwardsPoint, OnCurveRust R ∧
        ∃ D, edwards.EdwardsPoint.double R = ok D ∧ Decaf.DecafEq (toModelPoint P) (toModelPoint D) := by
  constructor
  · rintro ⟨hp, R, hr, eq⟩
    obtain ⟨X, hx, ex⟩ := represent_field R.x
    obtain ⟨Y, hy, ey⟩ := represent_field R.y
    obtain ⟨Z, hz, ez⟩ := represent_field R.z
    obtain ⟨T, ht, et⟩ := represent_field (R.x * R.y * PrimeP.inv R.z)
    let r : edwards.EdwardsPoint := ⟨X, Y, Z, T⟩
    have model : toModelPoint r = R := by
      change Edwards.Coords.mk (FieldProofs.toField X) (FieldProofs.toField Y) (FieldProofs.toField Z) = R
      rw [ex, ey, ez]
    have valid : OnCurveRust r := by
      refine ⟨⟨hx, hy, hz, ht⟩, model.symm ▸ hr, ?_⟩
      change FieldProofs.toField X * FieldProofs.toField Y = FieldProofs.toField Z * FieldProofs.toField T
      rw [ex, ey, ez, et]
      have inv : R.z * PrimeP.inv R.z = 1 := PrimeP.inv_mul hr.1
      rw [mul_comm (R.x * R.y) (PrimeP.inv R.z), ← mul_assoc, inv, one_mul]
    obtain ⟨D, ed, _, eqD⟩ := EdwardsCoreProofs.rust_edwards_double_onCurve r valid
    have e : toModelPoint D = Edwards.double R := eqD.trans (congrArg Edwards.double model)
    refine ⟨hp, r, valid, D, ed, ?_⟩
    exact (congrArg (Decaf.DecafEq (toModelPoint P)) e).mpr eq
  · rintro ⟨hp, R, hr, D, e, eq⟩
    obtain ⟨D', e', _, model⟩ := EdwardsCoreProofs.rust_edwards_double_onCurve R hr
    have same := Result.ok_injective (e'.symm.trans e)
    subst D'
    exact ⟨hp, toModelPoint R, hr.2, (congrArg (Decaf.DecafEq (toModelPoint P)) model).mp eq⟩


theorem field_sqrt_arithmetic (u v : field.FieldElement)
    (hu : FieldProofs.ValidRust u) (hv : FieldProofs.ValidRust v) :
    ∃ flag r, field.FieldElement.sqrt_ratio_m1 u v = ok (flag, r) ∧ FieldProofs.ValidRust r ∧
      (flag = 0#u8 ∨ flag = 1#u8) ∧ FieldProofs.toNatRust r % p % 2 = 0 ∧
      (flag = 1#u8 ↔ FieldProofs.toNatRust v % p ≠ 0 ∧
        ∃ x : Nat, FieldProofs.toNatRust v * x ^ 2 % p = FieldProofs.toNatRust u % p) ∧
      (flag = 1#u8 → FieldProofs.toNatRust v * FieldProofs.toNatRust r ^ 2 % p = FieldProofs.toNatRust u % p) ∧
      (flag = 0#u8 → FieldProofs.toNatRust v % p ≠ 0 →
        (FieldProofs.toNatRust v * FieldProofs.toNatRust r ^ 2 + FieldProofs.toNatRust u) % p = 0) ∧
      (FieldProofs.toNatRust v % p = 0 → flag = 0#u8 ∧ FieldProofs.toNatRust r % p = 0) := by
  obtain ⟨flag, r, run, hr, result, bit⟩ := FieldCompleteProofs.rust_sqrt_ratio_m1_spec u v hu hv
  let x := FieldProofs.toField u
  let y := FieldProofs.toField v
  have vr : y = 0 ↔ FieldProofs.toNatRust v % p = 0 :=
    residue_zero (FieldProofs.toNatRust v)
  have flagTrue : (flag == 1#u8) = true ↔ flag = 1#u8 := beq_iff_eq
  have relation (k : Nat) : y * residue k ^ 2 = x ↔
      FieldProofs.toNatRust v * k ^ 2 % p = FieldProofs.toNatRust u % p := by
    change residue (FieldProofs.toNatRust v) * residue k ^ 2 = residue (FieldProofs.toNatRust u) ↔ _
    rw [← res_pow, ← res_mul, residue_eq]
  let spec (pair : Bool × PrimeP.F) :=
    (pair.1 = true ↔ y ≠ 0 ∧ ∃ t : PrimeP.F, y * t ^ 2 = x) ∧
    (pair.1 = true → y * pair.2 ^ 2 = x) ∧
    (pair.1 = false → y ≠ 0 → y * pair.2 ^ 2 = -x) ∧
    PrimeP.isNeg pair.2 = false ∧
    (x = 0 → y ≠ 0 → pair.1 = true ∧ pair.2 = 0) ∧
    (y = 0 → pair.1 = false ∧ pair.2 = 0)
  have model : spec (PrimeP.sqrt_ratio_m1 x y) := by
    have law := PrimeP.sqrt_ratio_m1_spec x y
    cases h : PrimeP.sqrt_ratio_m1 x y with
    | mk c z => rw [h] at law; exact law
  have rust : spec (flag == 1#u8, FieldProofs.toField r) := (congrArg spec result).mpr model
  obtain ⟨square, root, nonsquare, parity, _, denominator⟩ := rust
  have evenField := (PrimeP.isNeg_false (x := FieldProofs.toField r)).mp parity
  have even : FieldProofs.toNatRust r % p % 2 = 0 := by
    simpa only [FieldProofs.toField_val] using evenField
  refine ⟨flag, r, run, hr, bit, even, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨nonzero, t, qt⟩ := square.mp (flagTrue.mpr h)
      refine ⟨mt vr.mpr nonzero, t.val, (relation t.val).mp ?_⟩
      have e : residue t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
      rwa [e]
    · rintro ⟨nonzero, k, eq⟩
      exact flagTrue.mp (square.mpr ⟨mt vr.mp nonzero, residue k, (relation k).mpr eq⟩)
  · intro h
    exact (relation (FieldProofs.toNatRust r)).mp (root (flagTrue.mpr h))
  · intro h nz
    have no : (flag == 1#u8) = false := by rw [h]; rfl
    have q := nonsquare no (mt vr.mp nz)
    let value := FieldProofs.toNatRust v * FieldProofs.toNatRust r ^ 2
    have eq : residue value = -residue (FieldProofs.toNatRust u) := by
      dsimp only [value]
      rw [res_mul, res_pow]
      exact q
    exact (residue_neg (r := value) (a := FieldProofs.toNatRust u)).mp eq
  · intro zero
    obtain ⟨bad, q⟩ := denominator (vr.mpr zero)
    refine ⟨?_, (residue_zero (FieldProofs.toNatRust r)).mp q⟩
    rcases bit with h | h
    · exact h
    · exact False.elim (Bool.noConfusion ((congrArg (fun b => b == 1#u8) h).symm.trans bad))

theorem scalar_wide_sum (a : Array U64 14#usize) :
    ScalarProofs.wideToNatRust a = ∑ i ∈ Finset.range 14, a[i]!.val * 2 ^ (64 * i) := by
  change ScalarProofs.decode (ScalarProofs.digit a) 14 = _
  simpa only [ScalarProofs.digit, Array.getElem!_Nat_eq] using
    ScalarProofs.decode_eq_sum (ScalarProofs.digit a) 14



private theorem zeroize_bytes {size : Usize} (bytes : Array U8 size) :
    _root_.Array.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket solidus416.U8.Insts.ZeroizeDefaultIsZeroes) bytes =
        ok (Array.repeat size 0#u8) := by
  have visit {len : Nat} (xs : Aeneas.Data.ListN.ListN U8 len) :
      ∃ ys, zeroize.Zeroize.arrayElements
        (zeroize.Zeroize.Blanket solidus416.U8.Insts.ZeroizeDefaultIsZeroes) xs = ok ys ∧
        ys.toList = List.replicate len 0#u8 := by
    induction xs with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons x xs ih =>
      obtain ⟨ys, e, h⟩ := ih
      refine ⟨.cons 0#u8 ys, ?_, ?_⟩
      · simp only [zeroize.Zeroize.arrayElements, zeroize.Zeroize.Blanket.zeroize, e, bind_ok]
        rfl
      · simp only [Aeneas.Data.ListN.ListN.toList, h, List.replicate_succ]
  obtain ⟨ys, e, vals⟩ := visit bytes.list
  have eq : (⟨ys⟩ : Array U8 size) = Array.repeat size 0#u8 := by
    apply Aeneas.Std.Array.ext
    rw [Array.repeat_val]
    exact vals
  simp only [_root_.Array.Insts.ZeroizeZeroize.zeroize, e, bind_ok, eq]

theorem signing_key_drop (key : sig.SigningKey) :
    sig.SigningKey.Insts.CoreOpsDropDrop.drop key =
      ok {key with scalar := Array.repeat 7#usize 0#u64, «prefix» := Array.repeat 52#usize 0#u8} := by
  simp only [sig.SigningKey.Insts.CoreOpsDropDrop.drop,
    zeroize.__internal.AssertZeroize.Blanket.zeroize_or_on_drop]
  change Std.bind (scalar.Scalar.Insts.ZeroizeZeroize.zeroize key.scalar) (fun s =>
    Std.bind (_root_.Array.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket solidus416.U8.Insts.ZeroizeDefaultIsZeroes) key.prefix) _) = _
  obtain ⟨s, e, _, value⟩ := ScalarCompleteProofs.rust_scalar_zeroize_spec key.scalar
  obtain ⟨z, ez, _, lz⟩ := ScalarCompleteProofs.rust_scalar_zero_spec
  have ezero : scalar.Scalar.ZERO = ok (Array.repeat 7#usize 0#u64) := by
    rw [scalar.Scalar.ZERO.eq_def]
    rfl
  have sEq := ScalarCompleteProofs.scalar_value_injective (value.trans lz.symm)
  have eq := ok_injective (ez.symm.trans ezero)
  rw [e, bind_ok, zeroize_bytes, bind_ok, sEq, eq]

theorem signature_identity_key_rejected (I : solidus.SolidusPoint) (bytes : SigProofs.Bytes52)
    (identity : solidus.SolidusPoint.IDENTITY = ok I) (encoding : solidus.SolidusPoint.compress I = ok bytes) :
    sig.VerifyingKey.from_bytes bytes = ok (.Err .InvalidPublicKey) := by
  obtain ⟨J, ej, hJ, eqJ⟩ := SigProofs.quotient_identity
  have same := ok_injective (ej.symm.trans identity)
  subst J
  rcases SigProofs.verifying_key_from_bytes_spec bytes with result | result
  · obtain ⟨key, _, wire, hP, nonzero, enc⟩ := result
    rw [wire] at enc
    exact (nonzero ((SigProofs.equal_compression key.point I hP hJ (enc.trans encoding.symm)).trans eqJ)).elim
  · exact result.1



attribute [local irreducible] sig.VerifyingKey.verify_with_context sig.half_agg_entry_terms
  sig.half_agg_weight sig.signature_response SigProofs.hashScalar SigProofs.window

theorem verified_entry_terms (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (hA : ValidSolidusRust key.point)
    (verified : key.verify_with_context msg ctx signature = ok (.Ok ())) :
    ∃ R s c, ∃ hR : ValidSolidusRust R,
      SigProofs.CheckTerms key msg ctx signature R s c ∧
      SigProofs.scalarVal s • SigProofs.generator =
        SolidusProofs.quotientPoint R hR + SigProofs.scalarVal c • SolidusProofs.quotientPoint key.point hA := by
  have spec := SigProofs.verify_with_context_spec key msg ctx signature hA
  by_cases long : 255 < ctx.val.length
  · rw [ite_eq_left long, verified] at spec
    cases Result.ok_injective spec
  rw [ite_eq_right long] at spec
  by_cases bad : SigProofs.InvalidEncoding signature
  · rw [ite_eq_left bad, verified] at spec
    cases Result.ok_injective spec
  rw [ite_eq_right bad] at spec
  obtain ⟨R, s, c, hR, terms, run⟩ := spec
  refine ⟨R, s, c, hR, terms, ?_⟩
  by_contra failed
  rw [verified, ite_eq_right failed] at run
  cases Result.ok_injective run

theorem verified_weighted_entry (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (hA : ValidSolidusRust key.point)
    (verified : key.verify_with_context msg ctx signature = ok (.Ok ()))
    (z : scalar.Scalar) (hz : ScalarProofs.ValidRust z) :
    ∃ R s zc, ∃ hR : ValidSolidusRust R,
      sig.signature_response signature = ok (.Ok s) ∧
      sig.half_agg_entry_terms key ctx msg (SigProofs.window signature 0 52#usize) z = ok (.Ok (R, zc)) ∧
      (SigProofs.scalarVal z * SigProofs.scalarVal s) • SigProofs.generator =
        SigProofs.scalarVal z • SolidusProofs.quotientPoint R hR +
          SigProofs.scalarVal zc • SolidusProofs.quotientPoint key.point hA := by
  let rb := SigProofs.window signature 0 52#usize
  let sb := SigProofs.window signature 52 52#usize
  obtain ⟨P, s, c, hP, terms, equation⟩ := verified_entry_terms key msg ctx signature hA verified
  obtain ⟨len, ⟨_, encP⟩, hs, sv, _, cv⟩ := terms
  have encP' : solidus.SolidusPoint.compress P = ok rb := encP
  have canonical := Option.isSome_iff_ne_none.mp (SigProofs.compressed_is_canonical P hP rb encP')
  have entry := SigProofs.half_agg_entry_terms_spec key ctx msg rb z hz
  rw [ite_eq_right (Nat.not_lt.mpr len), ite_eq_right canonical] at entry
  obtain ⟨R, zc, er, ⟨hR, encR⟩, _, zcv⟩ := entry
  have v : SigProofs.scalarVal s = ScalarCompleteProofs.bytesToNat sb := sv
  have bound : ScalarCompleteProofs.bytesToNat sb < n :=
    (congrArg (fun i : Nat => i < n) v).mp hs
  obtain ⟨s', es', _, v'⟩ := (SigProofs.decode_response_spec sb).2 bound
  have same : s' = s := ScalarCompleteProofs.scalar_value_injective (v'.trans v.symm)
  have response := (SigProofs.signature_response_spec signature).trans es'
  rw [same] at response
  have qr := SigProofs.equal_compression P R hP hR (encP'.trans encR.symm)
  let A := SolidusProofs.quotientPoint key.point hA
  have challenge : SigProofs.scalarVal c = SigProofs.signatureChallenge rb key msg ctx := cv
  have weighted : SigProofs.scalarVal zc • A = (SigProofs.scalarVal z * SigProofs.scalarVal c) • A := by
    rw [zcv, ← challenge, SigProofs.nsmul_mod (SigProofs.decaf_period A)]
  refine ⟨R, s, zc, hR, response, er, ?_⟩
  change _ = _ + SigProofs.scalarVal zc • A
  rw [weighted, Nat.mul_comm (SigProofs.scalarVal z) (SigProofs.scalarVal s), mul_nsmul, equation, qr, smul_add,
    Nat.mul_comm (SigProofs.scalarVal z) (SigProofs.scalarVal c), mul_nsmul]

theorem verified_half_aggregation {count : Nat} (digest : Array U8 64#usize)
    (keys : Fin count → sig.VerifyingKey) (messages contexts : Fin count → Slice U8)
    (signatures : Fin count → sig.Signature) (indices : Fin count → Usize)
    (hKeys : ∀ i, ValidSolidusRust (keys i).point)
    (verified : ∀ i, (keys i).verify_with_context (messages i) (contexts i) (signatures i) = ok (.Ok ())) :
    ∃ (R : Fin count → solidus.SolidusPoint) (s z zc : Fin count → scalar.Scalar),
      ∃ hR : ∀ i, ValidSolidusRust (R i),
        (∀ i, sig.half_agg_weight digest (indices i) = ok (z i) ∧
          sig.signature_response (signatures i) = ok (.Ok (s i)) ∧
          sig.half_agg_entry_terms (keys i) (contexts i) (messages i)
            (SigProofs.window (signatures i) 0 52#usize) (z i) = ok (.Ok (R i, zc i))) ∧
        ((∑ i, SigProofs.scalarVal (z i) * SigProofs.scalarVal (s i)) % n) • SigProofs.generator =
          (∑ i, SigProofs.scalarVal (z i) • SolidusProofs.quotientPoint (R i) (hR i)) +
          (∑ i, SigProofs.scalarVal (zc i) • SolidusProofs.quotientPoint (keys i).point (hKeys i)) := by
  classical
  have weights (i : Fin count) := SigProofs.half_agg_weight_spec digest (indices i)
  choose z ez hz _ using weights
  have term (i : Fin count) := verified_weighted_entry (keys i) (messages i) (contexts i)
    (signatures i) (hKeys i) (verified i) (z i) (hz i)
  choose R s zc hR es er eq using term
  refine ⟨R, s, z, zc, hR, fun i => ⟨ez i, es i, er i⟩, ?_⟩
  rw [SigProofs.nsmul_mod SigProofs.generator_period, ← Finset.sum_nsmul_assoc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => eq i)

end Solidus416Core.ContractBridge
