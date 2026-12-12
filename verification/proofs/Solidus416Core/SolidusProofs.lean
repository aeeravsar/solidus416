import Solidus416Core.MathlibBridge
import Solidus416Core.EdwardsMSMProofs
import Solidus416Core.Shake256Proofs
import Solidus416Math.Decaf

/-! Refinement of the extracted Solidus416 operations against the RFC 9496 model. -/

open Aeneas Aeneas.Std Result ControlFlow Lean.Grind
open Solidus416Math (p n)
open solidus416 solidus416.field

namespace Solidus416Core.SolidusProofs

open Solidus416Math
open Edwards (OnCurve ProjEq scalarAction scalarAction_onCurve)
open Decaf (DecafEq IsEven even_congr even_identity even_double even_add even_neg even_scalarAction)
open PrimeP (F d residue sqrtRatioM1 sqrt_ratio_m1 isNeg leBytes toLEBytes toLEBytes_leBytes)
open FieldProofs FieldCompleteProofs EdwardsCoreProofs EdwardsBaseProofs EdwardsMSMProofs
local notation "Point" => solidus.SolidusPoint
local notation "Wire" => solidus.CompressedSolidus

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000

/-- A Rust representative of the even Edwards subgroup modulo its two-torsion. -/
def ValidSolidusRust (P : solidus.SolidusPoint) : Prop :=
  OnCurveRust P ∧ Solidus416Math.Decaf.IsEven (toModelPoint P)

private theorem decaf_of_proj {P Q : Edwards.Coords} (hp : OnCurve P)
    (hq : OnCurve Q) (h : ProjEq P Q) : DecafEq P Q :=
  (Decaf.decafEq_iff_torsion hp hq).mpr (Or.inl h)

theorem rust_solidus_identity_spec :
    ∃ I, solidus.SolidusPoint.IDENTITY = ok I ∧ ValidSolidusRust I ∧
      toModelPoint I = Edwards.identity := by
  obtain ⟨I, ei, hi, li⟩ := rust_edwards_identity_spec
  refine ⟨I, by simp only [solidus.SolidusPoint.IDENTITY.eq_def, ei, bind_ok], ⟨hi, ?_⟩, li⟩
  rw [li]
  exact even_identity

theorem rust_solidus_add_spec (P Q : Point) (hp : ValidSolidusRust P) (hq : ValidSolidusRust Q) :
    ∃ R, solidus.SolidusPoint.add P Q = ok R ∧ ValidSolidusRust R ∧
      ProjEq (toModelPoint R) (Edwards.add (toModelPoint P) (toModelPoint Q)) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_add_onCurve P Q hp.1 hq.1
  have hc := Edwards.add_complete hp.1.2 hq.1.2
  exact ⟨R, by simp only [solidus.SolidusPoint.add, e, bind_ok],
    ⟨hr, (even_congr hr.2 hc (decaf_of_proj hr.2 hc lr)).mpr (even_add hp.1.2 hq.1.2 hp.2 hq.2)⟩, lr⟩

theorem rust_solidus_sub_spec (P Q : Point) (hp : ValidSolidusRust P) (hq : ValidSolidusRust Q) :
    ∃ R, solidus.SolidusPoint.sub P Q = ok R ∧ ValidSolidusRust R ∧
      ProjEq (toModelPoint R) (Edwards.add (toModelPoint P) (Edwards.neg (toModelPoint Q))) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_sub_onCurve P Q hp.1 hq.1
  have hn := Edwards.neg_onCurve hq.1.2
  have hc := Edwards.add_complete hp.1.2 hn
  exact ⟨R, by simp only [solidus.SolidusPoint.sub, e, bind_ok],
    ⟨hr, (even_congr hr.2 hc (decaf_of_proj hr.2 hc lr)).mpr
      (even_add hp.1.2 hn hp.2 (even_neg hq.2))⟩, lr⟩

theorem rust_solidus_double_spec (P : Point) (hp : ValidSolidusRust P) :
    ∃ R, solidus.SolidusPoint.double P = ok R ∧ ValidSolidusRust R ∧
      toModelPoint R = Edwards.double (toModelPoint P) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_double_onCurve P hp.1
  refine ⟨R, by simp only [solidus.SolidusPoint.double, e, bind_ok], ⟨hr, ?_⟩, lr⟩
  rw [lr]
  exact even_double hp.1.2

theorem rust_solidus_neg_spec (P : Point) (hp : ValidSolidusRust P) :
    ∃ R, solidus.SolidusPoint.neg P = ok R ∧ ValidSolidusRust R ∧
      toModelPoint R = Edwards.neg (toModelPoint P) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_neg_onCurve P hp.1
  exact ⟨R, by simp only [solidus.SolidusPoint.neg, e, bind_ok],
    ⟨hr, by rw [lr]; exact even_neg hp.2⟩, lr⟩

theorem rust_solidus_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hp : ValidSolidusRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, solidus.SolidusPoint.mul_scalar P s = ok R ∧ ValidSolidusRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_mul_scalar_spec P s hp.1 hs
  have hc := scalarAction_onCurve (ScalarProofs.toNatRust s) hp.1.2
  exact ⟨R, by simp only [solidus.SolidusPoint.mul_scalar, e, bind_ok],
    ⟨hr, (even_congr hr.2 hc (decaf_of_proj hr.2 hc lr)).mpr (even_scalarAction _ hp.1.2 hp.2)⟩, lr⟩

theorem rust_solidus_mul_base_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) :
    ∃ R, solidus.SolidusPoint.mul_base s = ok R ∧ ValidSolidusRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) Decaf.generator) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_mul_base_spec s hs
  have hc := scalarAction_onCurve (ScalarProofs.toNatRust s) Decaf.generator_onCurve
  exact ⟨R, by simp only [solidus.SolidusPoint.mul_base, e, bind_ok],
    ⟨hr, (even_congr hr.2 hc (decaf_of_proj hr.2 hc lr)).mpr
      (even_scalarAction _ Decaf.generator_onCurve Decaf.even_generator)⟩, lr⟩

theorem rust_solidus_vartime_double_scalar_mul_basepoint_spec
    (a : scalar.Scalar) (P : Point) (b : scalar.Scalar) (hp : ValidSolidusRust P)
    (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, solidus.SolidusPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧
      ValidSolidusRust R ∧ ProjEq (toModelPoint R)
        (Edwards.add (scalarAction (ScalarProofs.toNatRust a) (toModelPoint P))
          (scalarAction (ScalarProofs.toNatRust b) Decaf.generator)) := by
  obtain ⟨R, e, hR, lR⟩ := rust_edwards_vartime_double_scalar_mul_basepoint_spec a P b hp.1 ha hb
  have hA := scalarAction_onCurve (ScalarProofs.toNatRust a) hp.1.2
  have hB := scalarAction_onCurve (ScalarProofs.toNatRust b) Decaf.generator_onCurve
  have hEven := even_add hA hB (even_scalarAction _ hp.1.2 hp.2)
    (even_scalarAction _ Decaf.generator_onCurve Decaf.even_generator)
  exact ⟨R, by simp only [solidus.SolidusPoint.vartime_double_scalar_mul_basepoint, e, bind_ok],
    ⟨hR, (even_congr hR.2 (Edwards.add_complete hA hB)
      (decaf_of_proj hR.2 (Edwards.add_complete hA hB) lR)).mpr hEven⟩, lR⟩

private instance decafEqDecidable (P Q : Edwards.Coords) : Decidable (DecafEq P Q) := by
  unfold DecafEq
  infer_instance

theorem rust_solidus_ct_eq_spec (P Q : Point) (hp : ValidSolidusRust P) (hq : ValidSolidusRust Q) :
    solidus.SolidusPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if DecafEq (toModelPoint P) (toModelPoint Q) then 1#u8 else 0#u8) := by
  obtain ⟨x, ex, hx, nx⟩ := rust_mul_spec P.x Q.y hp.1.1.1 hq.1.1.2.1
  obtain ⟨y, ey, hy, ny⟩ := rust_mul_spec P.y Q.x hp.1.1.2.1 hq.1.1.1
  simp only [solidus.SolidusPoint.Insts.SubtleConstantTimeEq.ct_eq, rust_mul_trait, ex, ey,
    bind_ok, rust_ct_eq_spec x y hx hy]
  rw [nx, ny]
  rfl

private theorem select_point (P Q : Point) (hp : EdwardsCoreProofs.ValidRust P) (hq : EdwardsCoreProofs.ValidRust Q)
    (c : Bool) :
    solidus.SolidusPoint.Insts.SubtleConditionallySelectable.conditional_select P Q (choiceByte c) =
      ok (if c then Q else P) := by
  cases c
  · obtain ⟨R, e, _, h, _⟩ := rust_edwards_conditional_select_spec P Q 0#u8 hp hq
    simp only [solidus.SolidusPoint.Insts.SubtleConditionallySelectable.conditional_select,
      choiceByte, Bool.false_eq_true, ite_false, e, bind_ok, h rfl]
  · obtain ⟨R, e, _, _, h⟩ := rust_edwards_conditional_select_spec P Q 1#u8 hp hq
    simp only [solidus.SolidusPoint.Insts.SubtleConditionallySelectable.conditional_select,
      choiceByte, ite_true, e, bind_ok, h rfl]

theorem rust_solidus_conditional_select_spec (P Q : Point) (choice : U8)
    (hp : ValidSolidusRust P) (hq : ValidSolidusRust Q) (hc : choice = 0#u8 ∨ choice = 1#u8) :
    solidus.SolidusPoint.Insts.SubtleConditionallySelectable.conditional_select P Q choice =
      ok (if choice = 1#u8 then Q else P) := by
  rcases hc with rfl | rfl
  · simpa only [choiceByte, Bool.false_eq_true, ite_false, show (0#u8 : U8) ≠ 1#u8 by decide]
      using select_point P Q hp.1.1 hq.1.1 false
  · simpa only [choiceByte, ite_true] using select_point P Q hp.1.1 hq.1.1 true

theorem rust_compressed_solidus_ct_eq_spec (a b : Wire) :
    solidus.CompressedSolidus.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simp only [solidus.CompressedSolidus.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok]
  exact array_ct_eq_spec _ byte_ct_eq a b

private theorem byte_select (a b : U8) (choice : Bool) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_select a b (choiceByte choice) =
      ok (if choice then b else a) := by
  cases choice
  · apply congrArg ok
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    change (a.bv ^^^ (0#8 &&& (a.bv ^^^ b.bv))) = a.bv
    rw [BitVec.zero_and, BitVec.xor_zero]
  · apply congrArg ok
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    change (a.bv ^^^ (BitVec.allOnes 8 &&& (a.bv ^^^ b.bv))) = b.bv
    rw [BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem next_wire_index (i : Usize) (h : i.val < 52) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  ⟨_, next_index i 1#usize (by change i.val + 1 ≤ 4294967295; omega), rfl⟩

private theorem select_compressed (a b : Wire) (c : Bool) :
    solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select a b (choiceByte c) =
      ok (if c then b else a) := by
  let target := if c then b else a
  let body (s : Wire × Wire × Wire × Usize) :=
    solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select_loop.body
      (choiceByte c) s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (a, b, out, i))
    (fun k => target[k]!)
    (fun out i hi => by
      obtain ⟨j, ej, hj⟩ := next_wire_index i (by change i.val < 52 at hi; omega)
      have eb := byte_select a[i.val]! b[i.val]! c
      have et : (if c then b[i.val]! else a[i.val]!) = target[i.val]! := by
        cases c <;> rfl
      exact ⟨j, hj, by
        simp only [body,
          solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
          show i < 52#usize from hi, ite_true, index_ok a i hi, index_ok b i hi,
          eb, et, bind_ok, update_ok out i _ hi, ej]⟩)
    (fun out i hi => by
      simp only [body,
        solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        show ¬ i < 52#usize from Nat.not_lt.mpr hi, ite_false])
    (Array.repeat 52#usize 0#u8) 0#usize (by decide) (by simp)
  have eq : r = target := array_ext_of_reads hr
  simp only [solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select,
    solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select_loop]
  change Std.bind (loop body (a, b, Array.repeat 52#usize 0#u8, 0#usize)) _ = _
  rw [er, bind_ok, eq]

theorem rust_compressed_solidus_conditional_select_spec (a b : Wire) (choice : U8)
    (hc : choice = 0#u8 ∨ choice = 1#u8) :
    solidus.CompressedSolidus.Insts.SubtleConditionallySelectable.conditional_select a b choice =
      ok (if choice = 1#u8 then b else a) := by
  rcases hc with rfl | rfl
  · simpa only [choiceByte, Bool.false_eq_true, ite_false, show (0#u8 : U8) ≠ 1#u8 by decide]
      using select_compressed a b false
  · simpa only [choiceByte, ite_true] using select_compressed a b true

private theorem bytes52_injective : Function.Injective toByteVector := by
  intro a b h
  apply array_ext_of_reads
  intro k hk
  change k < 52 at hk
  apply UScalar.eq_of_val_eq
  have eq := congrArg (fun v : Vector UInt8 52 => v[k]) h
  rw [vector_byte a k hk, vector_byte b k hk] at eq
  exact congrArg UInt8.toNat eq

private theorem one_minus_d : solidus.ONE_MINUS_D = ok 44876#u32 := by
  rw [solidus.ONE_MINUS_D.eq_def, solidus.MINUS_D.eq_def]
  exact add_ok _ _ (by decide)

private theorem one_minus_two_d : solidus.ONE_MINUS_TWO_D = ok 89751#u32 := by
  have mul : 2#u32 * 44875#u32 = ok 89750#u32 := mul_ok _ _ (by decide)
  rw [solidus.ONE_MINUS_TWO_D.eq_def, solidus.MINUS_D.eq_def, mul, bind_ok]
  exact add_ok _ _ (by decide)

private theorem four_minus_d : 4#u32 * solidus.MINUS_D = ok 179500#u32 := by
  rw [solidus.MINUS_D.eq_def]
  exact mul_ok _ _ (by decide)

private theorem sqrt_minus_d_field : toField solidus.SQRT_MINUS_D = PrimeP.sqrtMinusD := by
  rw [solidus.SQRT_MINUS_D.eq_def]
  rfl

private theorem invsqrt_minus_d_field : toField solidus.INVSQRT_MINUS_D = PrimeP.invSqrtMinusD := by
  rw [solidus.INVSQRT_MINUS_D.eq_def]
  rfl

private instance (x : FieldElement) : Decidable (FieldProofs.ValidRust x) :=
  decidable_of_iff (∀ i : Fin 8, x[i.val]!.val < B)
    ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩

private theorem sqrt_minus_d_valid : FieldProofs.ValidRust solidus.SQRT_MINUS_D := by
  rw [solidus.SQRT_MINUS_D.eq_def]
  decide

private theorem invsqrt_minus_d_valid : FieldProofs.ValidRust solidus.INVSQRT_MINUS_D := by
  rw [solidus.INVSQRT_MINUS_D.eq_def]
  decide

attribute [local irreducible] sqrtRatioM1

private theorem choiceByte_one (c : Bool) : choiceByte c = 1#u8 ↔ c = true := by
  cases c <;> decide

private theorem choiceByte_bit (c : Bool) : choiceByte c = 0#u8 ∨ choiceByte c = 1#u8 := by
  cases c <;> decide

private theorem choiceByte_beq (c : U8) (h : c = 0#u8 ∨ c = 1#u8) :
    choiceByte (c == 1#u8) = c := by
  rcases h with rfl | rfl <;> rfl

private theorem choiceByte_not (c : Bool) :
    1#u8 ^^^ (choiceByte c &&& 1#u8) = choiceByte (!c) := by
  cases c <;> rfl

private theorem choiceByte_and (a b : Bool) :
    choiceByte a &&& choiceByte b = choiceByte (a && b) := by
  cases a <;> cases b <;> rfl

private theorem select_field_bit (a b : FieldElement) (ha : FieldProofs.ValidRust a)
    (hb : FieldProofs.ValidRust b) (c : Bool) :
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b (choiceByte c) =
      ok (if c then b else a) := by
  obtain ⟨r, e, _, z, o⟩ := rust_conditional_select_spec a b (choiceByte c) ha hb
  cases c
  · simpa only [Bool.false_eq_true, ite_false, z rfl] using e
  · simpa only [ite_true, o rfl] using e

private theorem ratio_field (u v : FieldElement) (hu : FieldProofs.ValidRust u)
    (hv : FieldProofs.ValidRust v) :
    ∃ c r, FieldElement.sqrt_ratio_m1 u v = ok (c, r) ∧
      FieldProofs.ValidRust r ∧
      c = choiceByte (sqrt_ratio_m1 (toField u) (toField v)).1 ∧
      toField r = (sqrtRatioM1 (toField u) (toField v)).2 := by
  obtain ⟨c, r, er, hr, e, bits⟩ := rust_sqrt_ratio_m1_spec u v hu hv
  have hc : c = choiceByte (sqrt_ratio_m1 (toField u) (toField v)).1 :=
    (choiceByte_beq c bits).symm.trans (congrArg choiceByte (congrArg Prod.fst e))
  refine ⟨c, r, er, hr, hc, (congrArg Prod.snd e).trans ?_⟩
  by_cases zero : toField v = 0
  · rw [zero, PrimeP.sqrt_ratio_m1_zero_denominator, PrimeP.ratio_zero_v]
  · rw [PrimeP.sqrt_ratio_m1_ne_zero _ zero]

private theorem ratio_field_nonzero (u v : FieldElement) (hu : FieldProofs.ValidRust u)
    (hv : FieldProofs.ValidRust v) (hn : toField u ≠ 0) :
    ∃ r, FieldElement.sqrt_ratio_m1 u v =
      ok (choiceByte (sqrtRatioM1 (toField u) (toField v)).1, r) ∧
      FieldProofs.ValidRust r ∧ toField r = (sqrtRatioM1 (toField u) (toField v)).2 := by
  obtain ⟨c, r, er, hr, hc, lr⟩ := ratio_field u v hu hv
  have flag : (sqrt_ratio_m1 (toField u) (toField v)).1 =
      (sqrtRatioM1 (toField u) (toField v)).1 := by
    by_cases zero : toField v = 0
    · rw [zero, PrimeP.sqrt_ratio_m1_zero_denominator, PrimeP.ratio_zero_v]
      exact (beq_eq_false_iff_ne.mpr (Ne.symm hn)).symm
    · rw [PrimeP.sqrt_ratio_m1_ne_zero _ zero]
  exact ⟨r, by rw [← flag, ← hc]; exact er, hr, lr⟩

private theorem compress_matches (P : Point) (hp : OnCurveRust P) :
    ∃ bs, solidus.SolidusPoint.compress P = ok bs ∧
      toByteVector bs = Decaf.compress (toModelPoint P) := by
  obtain ⟨x, y, z, t, ee, hx, _, hz, ht, model, h⟩ := rust_edwards_to_extended_onCurve P hp
  obtain ⟨a, ea, ha, la⟩ := rust_add_spec x t hx ht
  obtain ⟨b, eb, hb, lb⟩ := rust_sub_spec x t hx ht
  obtain ⟨u, eu, hu, lu⟩ := rust_mul_spec a b ha hb
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨xx, exx, hxx, lxx⟩ := rust_square_spec x hx
  obtain ⟨v, ev, hv, lv⟩ := rust_mul_spec u xx hu hxx
  obtain ⟨den, ed, hd, ld⟩ := rust_mul_small_spec v hv 44876#u32
  obtain ⟨_, r, er, hr, _, lr⟩ := ratio_field o den ho hd
  obtain ⟨ru, eru, hru, lru⟩ := rust_mul_spec r u hr hu
  obtain ⟨rk, erk, hrk, lrk⟩ := rust_mul_spec ru solidus.SQRT_MINUS_D hru sqrt_minus_d_valid
  obtain ⟨a', ea', ha', la'⟩ := rust_ct_abs_spec rk hrk
  obtain ⟨b', eb', hb', lb'⟩ := rust_mul_spec solidus.INVSQRT_MINUS_D a' invsqrt_minus_d_valid ha'
  obtain ⟨c', ec', hc', lc'⟩ := rust_mul_spec b' z hb' hz
  obtain ⟨w, ew, hw, lw⟩ := rust_sub_spec c' t hc' ht
  obtain ⟨rx, erx, hrx, lrx⟩ := rust_mul_spec r x hr hx
  obtain ⟨rxw, erxw, hrxw, lrxw⟩ := rust_mul_spec rx w hrx hw
  obtain ⟨s', es', hs', ls'⟩ := rust_mul_small_spec rxw hrxw 44876#u32
  obtain ⟨s, es, hs, ls⟩ := rust_ct_abs_spec s' hs'
  obtain ⟨bs, ebs, lbs⟩ := rust_to_bytes_spec s hs
  refine ⟨bs, ?_, ?_⟩
  · simp only [solidus.SolidusPoint.compress, ee, rust_mul_trait,
      rust_add_trait, rust_sub_trait,
      eo, one_minus_d, bind_ok]
    change Std.bind (FieldElement.add x t) _ = _
    simp only [ea, eb, eu, exx, ev, ed, er, bind_ok]
    change Std.bind (FieldElement.mul r u) _ = _
    simp only [eru, erk, ea', eb', ec', ew, erx, erxw, es', es, ebs, bind_ok]
  · have bytes : toByteVector bs = toLEBytes 52 (toField s).val := by
      rw [← lbs, ← leBytes_toByteVector, toLEBytes_leBytes]
    have coords : (⟨toField x, toField y, toField z, toField t⟩ : Edwards.ExtendedCoords).toCoords =
        toModelPoint P := congrArg Edwards.ExtendedCoords.toCoords model
    rw [bytes, ← coords, ← Decaf.compressExtended_eq h]
    change _ = Decaf.compressExtended ⟨toField x, toField y, toField z, toField t⟩
    unfold Decaf.compressExtended
    simp only [ls, ls', lrxw, lrx, lw, lc', lb', la', lrk, lru, lr, ld, lv, lu, la, lb,
      lxx, lo, sqrt_minus_d_field, invsqrt_minus_d_field,
      show residue (44876#u32).val = (44876 : F) from rfl]
    rfl

theorem rust_solidus_compress_spec (P : Point) (hp : ValidSolidusRust P) :
    ∃ bs, solidus.SolidusPoint.compress P = ok bs ∧ toByteVector bs = Decaf.compress (toModelPoint P) ∧
      ∀ Q : Point, ValidSolidusRust Q → DecafEq (toModelPoint P) (toModelPoint Q) →
        solidus.SolidusPoint.compress P = solidus.SolidusPoint.compress Q := by
  obtain ⟨bs, e, l⟩ := compress_matches P hp.1
  refine ⟨bs, e, l, ?_⟩
  intro Q hq he
  obtain ⟨out, eo, lo⟩ := compress_matches Q hq.1
  rw [e, eo, bytes52_injective (l.trans ((Decaf.compress_invariant hp.1.2 hq.1.2 he).trans lo.symm))]

private theorem negative_flag (s : FieldElement) (hs : FieldProofs.ValidRust s) :
    FieldElement.is_negative s = ok (choiceByte (isNeg (toField s))) := by
  simpa only [isNeg, choiceByte, beq_iff_eq] using rust_is_negative_spec s hs

private theorem decompress_matches (bs : Wire) :
    ∃ out flag, solidus.CompressedSolidus.decompress bs = ok ⟨out, flag⟩ ∧
      (flag = 0#u8 ∨ flag = 1#u8) ∧
      (if flag = 1#u8 then some (toModelPoint out) else none) = Decaf.decompress (toByteVector bs) ∧
      (EdwardsCoreProofs.ValidRust out ∧ toField out.x * toField out.y = toField out.z * toField out.t) ∧
      (flag = 0#u8 → solidus.SolidusPoint.IDENTITY = ok out ∧ ValidSolidusRust out) := by
  obtain ⟨raw, eraw, hcanon, hraw, hvraw, hbit, _⟩ := rust_from_bytes_canonical_spec bs
  let canon := decide (FieldProofs.bytesToNat bs < p)
  have flagEq : raw.flag = choiceByte canon := by
    by_cases h : bytesToNat bs < p
    · simpa only [canon, decide_eq_true h, choiceByte, ite_true] using hcanon.mpr h
    · rcases hbit with hz | ho
      · simpa only [canon, decide_eq_false h, choiceByte, Bool.false_eq_true, ite_false] using hz
      · exact (h (hcanon.mp ho)).elim
  let s := if canon then raw.value else FieldElement.ZERO
  have hs : FieldProofs.ValidRust s := by
    cases h : canon <;> simp only [s, h, Bool.false_eq_true, ite_false, ite_true]
    · exact rust_zero_valid
    · exact hvraw
  obtain ⟨ss, ess, hss, lss⟩ := rust_square_spec s hs
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨u, eu, hu, lu⟩ := rust_add_spec o ss ho hss
  obtain ⟨uu, euu, huu, luu⟩ := rust_square_spec u hu
  obtain ⟨ds, eds, hds, lds⟩ := rust_mul_small_spec ss hss 179500#u32
  obtain ⟨v, ev, hv, lv⟩ := rust_add_spec uu ds huu hds
  obtain ⟨den, eden, hden, lden⟩ := rust_mul_spec v uu hv huu
  obtain ⟨r, er, hr, lr⟩ := ratio_field_nonzero o den ho hden (by rw [lo]; decide)
  obtain ⟨a, ea, ha, la⟩ := rust_double_spec s hs
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec a r ha hr
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_spec b u hb hu
  obtain ⟨d, ed, hd, ld⟩ := rust_mul_spec c solidus.SQRT_MINUS_D hc sqrt_minus_d_valid
  obtain ⟨w, ew, hw, lw⟩ := rust_ct_abs_spec d hd
  obtain ⟨wr, ewr, hwr, lwr⟩ := rust_mul_spec w r hw hr
  obtain ⟨wrv, ewrv, hwrv, lwrv⟩ := rust_mul_spec wr v hwr hv
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec wrv solidus.INVSQRT_MINUS_D hwrv invsqrt_minus_d_valid
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec o ss ho hss
  obtain ⟨fr, efr, hfr, lfr⟩ := rust_mul_spec f r hf hr
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec fr u hfr hu
  obtain ⟨t, et, ht, lt⟩ := rust_mul_spec x y hx hy
  let P : Point := ⟨x, y, o, t⟩
  have hP := (rust_edwards_from_extended_spec x y o t).2.2 hx hy ho ht
  let square := (sqrtRatioM1 (toField o) (toField den)).1
  let accept := canon && !isNeg (toField s) && square
  obtain ⟨I, ei, hi, _⟩ := rust_solidus_identity_spec
  let out := if accept then P else I
  let opt : subtle.CtOption Point := ⟨out, choiceByte accept⟩
  have call : solidus.CompressedSolidus.decompress bs = ok opt := by
    have unwrap : subtle.CtOption.unwrap_or FieldElement.Insts.SubtleConditionallySelectable
          raw FieldElement.ZERO = ok s := by
      simpa only [subtle.CtOption.unwrap_or, flagEq, s] using
        select_field_bit FieldElement.ZERO raw.value rust_zero_valid hvraw canon
    have select := select_point I P hi.1.1 hP accept
    rw [solidus.CompressedSolidus.decompress, eraw, bind_ok, subtle.CtOption.is_some, bind_ok,
      unwrap, bind_ok]
    simp only [flagEq]
    simp only [ess, eo, rust_add_trait, eu, euu, four_minus_d, eds, ev, rust_mul_trait, eden, er, bind_ok]
    change Std.bind (FieldElement.double s) _ = _
    simp only [ea, eb, ec, ed, ew, ewr, ewrv, ex, rust_sub_trait, ef, efr, ey, et,
      (rust_edwards_from_extended_spec x y o t).1, negative_flag s hs,
      subtle.Choice.Insts.CoreOpsBitNotChoice.not, subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand,
      choiceByte_not, choiceByte_and, ei, bind_ok]
    change Std.bind
      (solidus.SolidusPoint.Insts.SubtleConditionallySelectable.conditional_select I P (choiceByte accept)) _ = _
    rw [select, bind_ok]
    rfl
  have pointEq : (if choiceByte accept = 1#u8 then some (toModelPoint out) else none) =
      Decaf.decompress (toByteVector bs) := by
    let n := FieldProofs.bytesToNat bs
    let sF := residue n
    let uF := 1 + sF^2
    let vF := uF^2 + 179500*sF^2
    let rootF := sqrtRatioM1 1 (vF*uF^2)
    let P₀ := Edwards.affine
      (PrimeP.abs (2*sF*rootF.2*uF*PrimeP.sqrtMinusD)*rootF.2*vF*PrimeP.invSqrtMinusD)
      ((1-sF^2)*rootF.2*uF)
    have decode : Decaf.decompress (toByteVector bs) =
        (if n < p ∧ isNeg sF = false ∧ rootF.1 = true then some P₀ else none) := by
      simp only [Decaf.decompress, leBytes_toByteVector]
      rfl
    rw [decode]
    by_cases h : n < p
    · have hc : canon = true := decide_eq_true h
      have ls : toField s = sF := by
        simp only [s, hc, ite_true, sF, n, toField, (hraw h).2]
      have hu' : toField u = uF := by rw [lu, lo, lss, ls]
      have hv' : toField v = vF := by
        rw [lv, luu, lds, lss, ls, hu',
          show residue (179500#u32).val = (179500 : F) from rfl,
          Lean.Grind.CommSemiring.mul_comm (sF^2)]
      have hroot : sqrtRatioM1 (toField o) (toField den) = rootF := by
        rw [lo, lden, hv', luu, hu']
      have hmul : toField a = 2*sF := by
        rw [la, ls]
        clear * - sF
        grobner
      have hroot' : sqrtRatioM1 1 (toField den) = rootF := by simpa only [lo] using hroot
      have point : toModelPoint P = P₀ := by
        simp only [P, P₀, toModelPoint, Edwards.affine, lx, lwrv, lwr, lw, ld, lc, lb, ly, lfr, lf, lr,
          lss, lo, ls, hroot', hu', hv', hmul, sqrt_minus_d_field, invsqrt_minus_d_field]
      have flag : accept = true ↔ n < p ∧ isNeg sF = false ∧ rootF.1 = true := by
        simp only [accept, hc, Bool.true_and, h, true_and, ls, square, hroot, Bool.and_eq_true, Bool.not_eq_true']
      simp only [choiceByte_one]
      split
      · rename_i accepted
        rw [ite_eq_left (flag.mp accepted), show out = P from ite_eq_left accepted, point]
      · rename_i rejected
        rw [ite_eq_right (fun e => rejected (flag.mpr e))]
    · have hc : canon = false := decide_eq_false h
      simp only [choiceByte_one, accept, hc, Bool.false_and, Bool.false_eq_true, ite_false, h, false_and]
  have valid : EdwardsCoreProofs.ValidRust out ∧
      toField out.x * toField out.y = toField out.z * toField out.t := by
    by_cases h : accept = true
    · rw [show out = P from ite_eq_left h]
      exact ⟨hP, by simp only [P, lt, lo, one_mul]⟩
    · rw [show out = I from ite_eq_right h]
      exact ⟨hi.1.1, hi.1.3⟩
  have rejected : choiceByte accept = 0#u8 →
      solidus.SolidusPoint.IDENTITY = ok out ∧ ValidSolidusRust out := by
    intro h
    have hn : accept ≠ true := fun he => (by decide : (0#u8 : U8) ≠ 1#u8) (h.symm.trans ((choiceByte_one accept).mpr he))
    rw [show out = I from ite_eq_right hn]
    exact ⟨ei, hi⟩
  exact ⟨out, choiceByte accept, call, choiceByte_bit accept, pointEq, valid, rejected⟩

/-- Every wire string produces a checked result. Accepted strings re-encode to the
same bytes, and rejected strings carry the Rust identity. -/
theorem rust_solidus_decompress_spec (bs : Array U8 52#usize) :
    ∃ opt, solidus.CompressedSolidus.decompress bs = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
        Decaf.decompress (toByteVector bs) ∧
      (opt.flag = 1#u8 ↔ (Decaf.decompress (toByteVector bs)).isSome = true) ∧
      (opt.flag = 1#u8 → FieldCompleteProofs.bytesToNat bs < p ∧ FieldCompleteProofs.bytesToNat bs % 2 = 0 ∧
        ValidSolidusRust opt.value ∧ solidus.SolidusPoint.compress opt.value = ok bs) ∧
      (opt.flag = 0#u8 → solidus.SolidusPoint.IDENTITY = ok opt.value ∧ ValidSolidusRust opt.value) := by
  obtain ⟨P, flag, e, bit, model, hv, rejected⟩ := decompress_matches bs
  refine ⟨⟨P, flag⟩, e, bit, model, ?_, ?_, rejected⟩
  · rw [← model]
    by_cases h : flag = 1#u8 <;> simp [h]
  · intro h
    change flag = 1#u8 at h
    have accepted : Decaf.decompress (toByteVector bs) = some (toModelPoint P) := by
      simpa only [h, ite_true] using model.symm
    have can : FieldProofs.bytesToNat bs < p ∧ isNeg (residue (FieldProofs.bytesToNat bs)) = false := by
      simp only [Decaf.decompress] at accepted
      split at accepted
      · rename_i good
        rw [leBytes_toByteVector] at good
        exact ⟨good.1, good.2.1⟩
      · contradiction
    have sign := PrimeP.isNeg_false.mp can.2
    change (FieldProofs.bytesToNat bs % p) % 2 = 0 at sign
    rw [Nat.mod_eq_of_lt can.1] at sign
    have valid : ValidSolidusRust P :=
      ⟨⟨hv.1, Decaf.decompress_onCurve accepted, hv.2⟩, Decaf.decompress_isEven accepted⟩
    obtain ⟨out, eout, lout, _⟩ := rust_solidus_compress_spec P valid
    have eq : out = bs := bytes52_injective (lout.trans (Decaf.compress_decompress accepted))
    exact ⟨can.1, sign, valid, eq ▸ eout⟩

theorem rust_solidus_compress_decompress_roundtrip (P : Point) (hp : ValidSolidusRust P) :
    ∃ bs opt, solidus.SolidusPoint.compress P = ok bs ∧ solidus.CompressedSolidus.decompress bs = ok opt ∧
      opt.flag = 1#u8 ∧ DecafEq (toModelPoint opt.value) (toModelPoint P) := by
  obtain ⟨bs, eb, lb, _⟩ := rust_solidus_compress_spec P hp
  obtain ⟨Q, hq, eq⟩ := Decaf.decompress_compress hp.1.2 hp.2
  have decodes : Decaf.decompress (toByteVector bs) = some Q := (congrArg Decaf.decompress lb).trans hq
  obtain ⟨opt, e, _, l, flag, _⟩ := rust_solidus_decompress_spec bs
  have hflag : opt.flag = 1#u8 := flag.mpr (by rw [decodes]; rfl)
  have hmodel : toModelPoint opt.value = Q := by
    simpa only [hflag, ite_true, decodes, Option.some.injEq] using l
  refine ⟨bs, opt, eb, e, hflag, ?_⟩
  rw [hmodel]
  exact eq

private theorem from_u64_map_constant :
    ∃ r, FieldElement.from_u64 (core.convert.num.FromU64U32.from 89751#u32) = ok r ∧
      FieldProofs.ValidRust r ∧ toField r = (89751 : F) := by
  obtain ⟨r, er, hr, nr⟩ := rust_from_u64_spec 89751#u64
  exact ⟨r, er, hr, by rw [toField, nr]; rfl⟩

private theorem toField_ite (a b : FieldElement) (c : Bool) :
    toField (if c then a else b) = if c then toField a else toField b := by
  cases c <;> rfl

theorem rust_solidus_map_spec (bs : Array U8 52#usize) :
    ∃ P, solidus.SolidusPoint.map bs = ok P ∧ ValidSolidusRust P ∧
      toModelPoint P = Decaf.map (residue (leBytes (toByteVector bs))) := by
  obtain ⟨t, et, ht, lt⟩ := rust_from_bytes_mod_p_spec bs
  obtain ⟨tt, ett, htt, ltt⟩ := rust_square_spec t ht
  obtain ⟨r, er, hr, lr⟩ := rust_neg_spec tt htt
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨rp, erp, hrp, lrp⟩ := rust_add_spec r o hr ho
  obtain ⟨rm, erm, hrm, lrm⟩ := rust_sub_spec r o hr ho
  obtain ⟨d, ed, hd, ld⟩ := rust_mul_small_spec rm hrm solidus.MINUS_D
  obtain ⟨u, eu, hu, lu⟩ := rust_neg_spec d hd
  obtain ⟨up, eup, hup, lup⟩ := rust_add_spec u o hu ho
  obtain ⟨um, eum, hum, lum⟩ := rust_sub_spec u r hu hr
  obtain ⟨v, ev, hv, lv⟩ := rust_mul_spec up um hup hum
  obtain ⟨k, ek, hk, lk⟩ := from_u64_map_constant
  obtain ⟨den, eden, hden, lden⟩ := rust_mul_spec rp v hrp hv
  obtain ⟨root, eroot, hroot, lroot⟩ := ratio_field_nonzero k den hk hden (by rw [lk]; decide)
  obtain ⟨tr, etr, htr, ltr⟩ := rust_mul_spec t root ht hroot
  obtain ⟨m, em, hm, _, lm⟩ := rust_minus_one_spec
  let square := (sqrtRatioM1 (toField k) (toField den)).1
  let v' := if square then root else tr
  let sign := if square then o else m
  have ev' : FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      tr root (choiceByte square) = ok v' := select_field_bit tr root htr hroot square
  have esign : FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      m o (choiceByte square) = ok sign := select_field_bit m o hm ho square
  have hv' : FieldProofs.ValidRust v' := by cases h : square <;> simp [v', h, htr, hroot]
  have hsign : FieldProofs.ValidRust sign := by cases h : square <;> simp [sign, h, hm, ho]
  obtain ⟨s, es, hs, ls⟩ := rust_mul_spec v' rp hv' hrp
  obtain ⟨ss, ess, hss, lss⟩ := rust_square_spec s hs
  obtain ⟨a, ea, ha, la⟩ := rust_ct_abs_spec s hs
  obtain ⟨w0, ew0, hw0, lw0⟩ := rust_double_spec a ha
  obtain ⟨w1, ew1, hw1, lw1⟩ := rust_add_spec ss o hss ho
  obtain ⟨w2, ew2, hw2, lw2⟩ := rust_sub_spec ss o hss ho
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec v' s hv' hs
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_spec b rm hb hrm
  obtain ⟨f, ef, hf, lf⟩ := rust_mul_small_spec c hc 89751#u32
  obtain ⟨w3, ew3, hw3, lw3⟩ := rust_add_spec f sign hf hsign
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec w0 w3 hw0 hw3
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec w2 w1 hw2 hw1
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec w1 w3 hw1 hw3
  obtain ⟨w, ew, hw, lw⟩ := rust_mul_spec w0 w2 hw0 hw2
  let P : Point := ⟨x, y, z, w⟩
  have model : toModelPoint P = Decaf.map (residue (leBytes (toByteVector bs))) := by
    have lt' : toField t = residue (leBytes (toByteVector bs)) := by
      rw [toField, lt, leBytes_toByteVector]
    unfold Decaf.map
    let rF := -(toField t)^2
    have rv : toField r = rF := by rw [lr, ltt]
    have rpF : toField rp = rF + 1 := by rw [lrp, rv, lo]
    have rmF : toField rm = rF - 1 := by rw [lrm, rv, lo]
    have uv : toField u = PrimeP.d*(rF-1) := by
      have small : residue solidus.MINUS_D.val = (44875 : F) := by rw [solidus.MINUS_D.eq_def]; rfl
      rw [lu, ld, rmF, small]
      unfold PrimeP.d
      clear * - rF
      grobner
    have denF : toField den = (rF+1)*((PrimeP.d*(rF-1)+1)*(PrimeP.d*(rF-1)-rF)) := by
      rw [lden, rpF, lv, lup, lum, uv, lo, rv]
    rw [← lt']
    have doubled : toField w0 = 2 * toField a := by
      rw [lw0]
      clear * - a
      grobner
    simp only [P, toModelPoint, lx, ly, lz, doubled, lw1, lw2, lw3, lf, lc, lb, la, lss, ls,
      v', sign, toField_ite, square, ltr, lroot, lk, denF, rpF, rmF, lo, lm,
      show residue (89751#u32).val = (89751 : F) from rfl]
    rfl
  have valid := (rust_edwards_from_extended_spec x y z w).2.2 hx hy hz hw
  have consistent : toField P.x * toField P.y = toField P.z * toField P.t := by
    simp only [P, lx, ly, lz, lw]
    clear * - w0 w1 w2 w3
    grobner
  refine ⟨P, ?_, ⟨⟨valid, ?_, consistent⟩, ?_⟩, model⟩
  · simp only [solidus.SolidusPoint.map, et,
      bind_ok, rust_mul_trait, rust_add_trait, rust_sub_trait, rust_neg_trait, ett, er, eo,
      erp, erm, ed, eu, eup, eum, ev, eden, one_minus_two_d, lift, ek, eroot, em, P]
    change Std.bind (FieldElement.mul t root) _ = _
    simp only [square] at ev' esign
    simp only [etr, ev', esign, es, ess, ea, ew0, ew1, ew2, eb, ec, ef, ew3, ex, ey, ez, ew,
      (rust_edwards_from_extended_spec x y z w).1, bind_ok]
  · rw [model]
    exact Decaf.map_onCurve _
  · rw [model]
    exact Decaf.map_isEven _

private theorem uniform_split_loop (bs : Array U8 104#usize) (first second : Wire)
    (i : Usize) (hi : i.val ≤ 52)
    (h₁ : ∀ k < i.val, first[k]! = bs[k]!)
    (h₂ : ∀ k < i.val, second[k]! = bs[52 + k]!) :
    ∃ a b, solidus.SolidusPoint.from_uniform_bytes_loop bs first second i =
      ok (a, b) ∧
      (∀ k < 52, a[k]! = bs[k]!) ∧ (∀ k < 52, b[k]! = bs[52 + k]!) := by
  by_cases h : i.val < 52
  · obtain ⟨j, ej, hj⟩ := next_wire_index i (by omega)
    let offset := Usize.ofNat (52 + i.val)
      (Nat.le_trans (by omega : 52 + i.val ≤ 104) (by decide))
    have eoffset : 52#usize + i = ok offset := next_index _ _ _
    have hfirst : ∀ k < j.val, (first.set i bs[i.val]!)[k]! = bs[k]! := by
      intro k hk
      by_cases eq : i.val = k
      · rw [read_set _ _ _ _ eq (by change k < 52; omega), eq]
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
        exact h₁ k (by omega)
    have hsecond : ∀ k < j.val, (second.set i bs[52 + i.val]!)[k]! = bs[52 + k]! := by
      intro k hk
      by_cases eq : i.val = k
      · rw [read_set _ _ _ _ eq (by change k < 52; omega), eq]
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
        exact h₂ k (by omega)
    obtain ⟨a, b, e, ha, hb⟩ := uniform_split_loop bs (first.set i bs[i.val]!)
      (second.set i bs[52 + i.val]!) j (by omega) hfirst hsecond
    refine ⟨a, b, ?_, ha, hb⟩
    unfold solidus.SolidusPoint.from_uniform_bytes_loop at e ⊢
    apply loop_next (y := (first.set i bs[i.val]!, second.set i bs[52 + i.val]!, j)) _ e
    have hv : offset.val = 52 + i.val := rfl
    simp only [solidus.SolidusPoint.from_uniform_bytes_loop.body, show i < 52#usize from h, ite_true,
      index_ok bs i (by change i.val < 104; omega), bind_ok,
      eoffset, index_ok bs offset (by change offset.val < 104; omega), hv, ej]
    change Std.bind (Array.update first i bs[i.val]!) _ = _
    rw [update_ok first i _ h, bind_ok]
    change Std.bind (Array.update second i bs[52+i.val]!) _ = _
    rw [update_ok second i _ h, bind_ok]
  · exact ⟨first, second, by
      unfold solidus.SolidusPoint.from_uniform_bytes_loop
      apply loop_last
      simp only [solidus.SolidusPoint.from_uniform_bytes_loop.body, show ¬ i < 52#usize from h, ite_false],
      fun k hk => h₁ k (by omega), fun k hk => h₂ k (by omega)⟩
termination_by 52 - i.val
decreasing_by rw [hj]; omega

theorem rust_solidus_from_uniform_bytes_spec (bs : Array U8 104#usize) :
    ∃ P, solidus.SolidusPoint.from_uniform_bytes bs = ok P ∧ ValidSolidusRust P ∧
      ProjEq (toModelPoint P) (Decaf.fromUniformBytes (Vector.ofFn fun i => ⟨bs[i.val]!.bv⟩)) := by
  obtain ⟨a, b, e, ha, hb⟩ := uniform_split_loop bs
    (Array.repeat 52#usize 0#u8) (Array.repeat 52#usize 0#u8) 0#usize (by decide)
    (by simp) (by simp)
  obtain ⟨A, eA, hA, lA⟩ := rust_solidus_map_spec a
  obtain ⟨B, eB, hB, lB⟩ := rust_solidus_map_spec b
  obtain ⟨P, eP, hP, lP⟩ := rust_solidus_add_spec A B hA hB
  have output : solidus.SolidusPoint.from_uniform_bytes bs = ok P := by
    simp only [solidus.SolidusPoint.from_uniform_bytes, e, bind_ok]
    change Std.bind (solidus.SolidusPoint.map a) _ = _
    simp only [eA, eB, eP, bind_ok]
  refine ⟨P, output, hP, ?_⟩
  have la : toByteVector a = (Vector.ofFn fun i : Fin 52 => ⟨bs[i.val]!.bv⟩) := by
    apply Vector.ext
    intro i hi
    rw [vector_byte _ _ hi, Vector.getElem_ofFn, ha i hi]
  have lb : toByteVector b = (Vector.ofFn fun i : Fin 52 => ⟨bs[52+i.val]!.bv⟩) := by
    apply Vector.ext
    intro i hi
    rw [vector_byte _ _ hi, Vector.getElem_ofFn, hb i hi]
  rw [lA, lB, la, lb] at lP
  simpa only [Decaf.fromUniformBytes, Vector.getElem_ofFn] using lP

theorem rust_solidus_to_montgomery_spec (P : Point) (hp : ValidSolidusRust P) :
    ∃ bs, solidus.SolidusPoint.to_montgomery P = ok bs ∧
      toByteVector bs = toLEBytes 52 (Decaf.to_montgomery (toModelPoint P)).val ∧
      ∀ Q : Point, ValidSolidusRust Q → DecafEq (toModelPoint P) (toModelPoint Q) →
        Decaf.to_montgomery (toModelPoint P) = Decaf.to_montgomery (toModelPoint Q) := by
  obtain ⟨r, er, hr, lr, _, _⟩ := rust_invert_spec P.x hp.1.1.1
  obtain ⟨m, em, hm, lm⟩ := rust_mul_spec P.y r hp.1.1.2.1 hr
  obtain ⟨u, eu, hu, lu⟩ := rust_square_spec m hm
  obtain ⟨bs, ebs, lbs⟩ := rust_to_bytes_math_spec u hu
  refine ⟨bs, ?_, ?_, fun Q hQ eq => Decaf.to_montgomery_invariant hp.1.2 hQ.1.2 eq⟩
  · simp only [solidus.SolidusPoint.to_montgomery, er, rust_mul_trait, em, eu, ebs, bind_ok]
  · rw [lbs, lu, lm, lr]
    rfl

private theorem decaf_period_implies_edwards_double_period (m : Nat)
    (h : DecafEq (scalarAction m Decaf.generator) Edwards.identity) :
    ProjEq (scalarAction (2*m) Decaf.generator) Edwards.identity := by
  have hp := scalarAction_onCurve m Decaf.generator_onCurve
  have hi := Edwards.identity_onCurve
  have twice : ProjEq (scalarAction (2*m) Decaf.generator)
      (Edwards.double (scalarAction m Decaf.generator)) := by
    exact Edwards.projEq_trans (scalarAction_onCurve 2 hp)
      (Edwards.scalarAction_mul 2 m Decaf.generator_onCurve)
      ((pointClass_eq (hp := scalarAction_onCurve 2 hp) (hq := Edwards.double_complete hp)).mp
        (by rw [pointClass_scalarAction 2 hp, pointClass_double hp]))
  refine Edwards.projEq_trans (Edwards.double_complete hp) twice ?_
  rcases (Decaf.decafEq_iff_torsion hp hi).mp h with eq | eq
  · exact Edwards.projEq_trans (Edwards.double_complete hi)
      (Edwards.double_projEq_compat hp hi eq) (by decide)
  · have hT := Edwards.add_complete hi Decaf.orderTwo_onCurve
    exact Edwards.projEq_trans (Edwards.double_complete hT)
      (Edwards.double_projEq_compat hp hT eq) (by decide)

private theorem generator_quotient_order :
    DecafEq (scalarAction n Decaf.generator) Edwards.identity ∧
      ∀ m, 0 < m → m < n → ¬ DecafEq (scalarAction m Decaf.generator) Edwards.identity := by
  refine ⟨decaf_of_proj (scalarAction_onCurve n Decaf.generator_onCurve)
    Edwards.identity_onCurve generator_prime_order.1, ?_⟩
  intro m hm hmn hmQ
  have h := decaf_period_implies_edwards_double_period m hmQ
  have reduced := Edwards.projEq_trans
    (scalarAction_onCurve (2*m) Decaf.generator_onCurve) (Edwards.basepoint_reduce (2*m)) h
  have residueZero : (2*m) % n = 0 := by
    by_contra nz
    exact generator_prime_order.2 _ (Nat.pos_of_ne_zero nz) (Nat.mod_lt _ (by decide)) reduced
  have oddOrder : n % 2 = 1 := by decide
  have division := Nat.mod_add_div (2*m) n
  rw [residueZero, Nat.zero_add] at division
  have quotient : (2*m) / n < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < n)).2 (by omega)
  have qCases : (2*m) / n = 0 ∨ (2*m) / n = 1 :=
    (Nat.eq_zero_or_pos _).imp_right fun positive =>
      Nat.le_antisymm (Nat.lt_succ_iff.mp quotient) positive
  rcases qCases with q | q
  · rw [q, Nat.mul_zero] at division
    omega
  · rw [q, Nat.mul_one] at division
    omega

/-- The generator has order n in the Decaf quotient and encodes Montgomery u = 2. -/
theorem rust_solidus_generator_spec :
    ∃ G bs, solidus.SolidusPoint.GENERATOR = ok G ∧ ValidSolidusRust G ∧
      toModelPoint G = Decaf.generator ∧
      (∃ R, OnCurve R ∧ ProjEq (toModelPoint G) (Edwards.double R)) ∧
      DecafEq (scalarAction n (toModelPoint G)) Edwards.identity ∧
      (∀ m, 0 < m → m < n → ¬ DecafEq (scalarAction m (toModelPoint G)) Edwards.identity) ∧
      solidus.SolidusPoint.to_montgomery G = ok bs ∧ toByteVector bs = toLEBytes 52 2 ∧
      ∀ Q : Point, ValidSolidusRust Q → DecafEq (toModelPoint G) (toModelPoint Q) →
        Decaf.to_montgomery (toModelPoint Q) = 2 := by
  obtain ⟨G,eG,hG,lG⟩ := rust_edwards_basepoint_spec
  have model : toModelPoint G = Decaf.generator := lG
  have valid : ValidSolidusRust G := ⟨hG, model ▸ Decaf.even_generator⟩
  obtain ⟨bs,eB,lB,compat⟩ := rust_solidus_to_montgomery_spec G valid
  have period := generator_quotient_order
  refine ⟨G,bs, by simp only [solidus.SolidusPoint.GENERATOR.eq_def, eG, bind_ok],
    valid, model, (Decaf.isEven_iff_projective_double hG.2).mp valid.2, ?_, ?_, eB, ?_, ?_⟩
  · rw [model]
    exact period.1
  · rw [model]
    exact period.2
  · rw [lB, model, Decaf.generator_to_montgomery]
    rfl
  · intro Q hQ eq
    rw [← compat Q hQ eq, model, Decaf.generator_to_montgomery]

/-- The abstract quotient class of a valid Rust representative. -/
def quotientPoint (P : Point) (h : ValidSolidusRust P) : Decaf.Point :=
  Quotient.mk Decaf.evenSetoid ⟨toModelPoint P, h.1.2, h.2⟩

theorem quotientPoint_eq {P Q : Point} (hP : ValidSolidusRust P) (hQ : ValidSolidusRust Q) :
    quotientPoint P hP = quotientPoint Q hQ ↔ DecafEq (toModelPoint P) (toModelPoint Q) :=
  ⟨@Quotient.exact _ Decaf.evenSetoid ⟨toModelPoint P, hP.1.2, hP.2⟩ ⟨toModelPoint Q, hQ.1.2, hQ.2⟩,
    @Quotient.sound _ Decaf.evenSetoid ⟨toModelPoint P, hP.1.2, hP.2⟩ ⟨toModelPoint Q, hQ.1.2, hQ.2⟩⟩

/-- The acceptance flag checks the original wire integer, its sign and the square test. -/
theorem rust_solidus_decompress_flag_spec (bs : Wire) :
    ∃ opt, solidus.CompressedSolidus.decompress bs = ok opt ∧
      (let value := bytesToNat bs
       let s := residue value
       let u := 1+s^2
       let v := u^2+179500*s^2
       opt.flag = 1#u8 ↔ value < p ∧ isNeg s = false ∧ (sqrtRatioM1 1 (v*u^2)).1 = true) := by
  obtain ⟨opt,e,_,_,flag,_⟩ := rust_solidus_decompress_spec bs
  refine ⟨opt,e,?_⟩
  dsimp only
  rw [flag]
  unfold Decaf.decompress
  rw [leBytes_toByteVector]
  dsimp only
  split
  · rename_i accepted
    exact ⟨fun _ => accepted, fun _ => rfl⟩
  · rename_i rejected
    exact ⟨fun impossible => Bool.noConfusion impossible, fun h => (rejected h).elim⟩

theorem rust_solidus_quotient_roundtrip (P : Point) (hp : ValidSolidusRust P) :
    ∃ bs opt, solidus.SolidusPoint.compress P = ok bs ∧
      solidus.CompressedSolidus.decompress bs = ok opt ∧ opt.flag = 1#u8 ∧
      ∃ h : ValidSolidusRust opt.value, quotientPoint opt.value h = quotientPoint P hp := by
  obtain ⟨bs,opt,eb,eo,flag,eq⟩ := rust_solidus_compress_decompress_roundtrip P hp
  obtain ⟨out,eout,_,_,_,accepted,_⟩ := rust_solidus_decompress_spec bs
  have same : out = opt := Result.ok_injective (eout.symm.trans eo)
  subst out
  obtain ⟨_,_,h,_⟩ := accepted flag
  exact ⟨bs,opt,eb,eo,flag,h,(quotientPoint_eq h hp).mpr eq⟩

theorem rust_solidus_hash_to_group_spec (msg dst : Slice U8) :
    ∃ P bs, solidus.SolidusPoint.hash_to_group msg dst = ok P ∧ ValidSolidusRust P ∧
      Solidus416Math.Shake256.expandMessageXof (msg.val.map Shake256Proofs.toByte)
        (dst.val.map Shake256Proofs.toByte) 104 = some bs.toList ∧
      ProjEq (toModelPoint P) (Decaf.fromUniformBytes bs) := by
  obtain ⟨bytes, eb, lb⟩ := Shake256Proofs.expand_message_xof_spec msg dst
    (Array.repeat 104#usize 0#u8) (by decide)
  obtain ⟨P, eP, hP, lP⟩ := rust_solidus_from_uniform_bytes_spec bytes
  let bs : Vector UInt8 104 := Vector.ofFn fun i => ⟨bytes[i.val]!.bv⟩
  refine ⟨P, bs, ?_, hP, ?_, lP⟩
  · simp only [solidus.SolidusPoint.hash_to_group, eb, eP, bind_ok]
  · have bytesEq : bytes.val.map Shake256Proofs.toByte = bs.toList := by
      apply List.ext_get
      · simp [bs, bytes.property]
      · intro i h₁ h₂
        simp only [List.get_eq_getElem, List.getElem_map, bs, Vector.getElem_toList,
          Vector.getElem_ofFn, Shake256Proofs.toByte]
        rw [Array.getElem!_Nat_eq, getElem!_pos _ _ (by simpa using h₁)]
    exact lb.trans (congrArg some bytesEq)

private theorem multiScalarPrefix_even (scalars : Slice scalar.Scalar)
    (points : Slice Point) (n : Nat) (hc : ∀ i < n, ValidSolidusRust points.val[i]!) :
    IsEven (multiScalarPrefix scalars (fun i => points.val[i]!) n) := by
  induction n with
  | zero => exact even_identity
  | succ n ih =>
    have tail := hc n (Nat.lt_succ_self _)
    have pref (i : Nat) (hi : i < n) := hc i (Nat.lt_succ_of_lt hi)
    exact even_add (multiScalarPrefix_onCurve scalars _ n (fun i hi => (pref i hi).1))
      (scalarAction_onCurve _ tail.1.2) (ih pref) (even_scalarAction _ tail.1.2 tail.2)

theorem rust_solidus_vartime_multiscalar_mul_spec (scalars : Slice scalar.Scalar) (points : Slice Point)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (hp : ∀ i < points.val.length, ValidSolidusRust points.val[i]!) :
    (solidus.SolidusPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, solidus.SolidusPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        ValidSolidusRust R ∧ ProjEq (toModelPoint R) (multiScalarSum scalars points)) := by
  have spec := rust_vartime_multiscalar_mul_spec
    solidus.SolidusPoint.Insts.Solidus416EdwardsEdwardsRepresentative scalars points
    (fun i => points.val[i]!) hs (fun i hi => by
      change ok points.val[i] = ok points.val[i]!
      rw [getElem!_pos points.val i hi])
    (fun i hi => (hp i hi).1)
  by_cases same : scalars.val.length = points.val.length
  · obtain ⟨R,eR,hR,lR⟩ := spec.2 same
    have result : solidus.SolidusPoint.vartime_multiscalar_mul scalars points = ok (some R) := by
      simp only [solidus.SolidusPoint.vartime_multiscalar_mul, eR, bind_ok]
    have hinputs : ∀ i < scalars.val.length, ValidSolidusRust points.val[i]! :=
      fun i hi => hp i (same ▸ hi)
    have mCurve := multiScalarPrefix_onCurve scalars (fun i => points.val[i]!) _ (fun i hi => (hinputs i hi).1)
    have even := multiScalarPrefix_even scalars points scalars.val.length hinputs
    refine ⟨?_, fun _ => ⟨R,result,⟨hR,?_⟩,lR⟩⟩
    · rw [result]
      simp [same]
    · exact (even_congr hR.2 mCurve (decaf_of_proj hR.2 mCurve lR)).mpr even
  · have result : solidus.SolidusPoint.vartime_multiscalar_mul scalars points = ok none := by
      simp only [solidus.SolidusPoint.vartime_multiscalar_mul, spec.1.mpr same, bind_ok]
    exact ⟨⟨fun _ => same, fun _ => result⟩, fun h => (same h).elim⟩

end Solidus416Core.SolidusProofs
