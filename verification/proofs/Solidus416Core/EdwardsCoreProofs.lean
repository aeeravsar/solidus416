import Solidus416Core.FieldCompleteProofs
import Solidus416Core.ScalarCompleteProofs
import Solidus416Math.Edwards
import Solidus416Math.Montgomery
import Solidus416Math.PrimeN

/-! Refinement of the projective Edwards arithmetic extracted from `edwards.rs`. -/

open Aeneas Aeneas.Std Result ControlFlow
open solidus416 solidus416.field
open scoped BigOperators
open Solidus416Math (p)
open Solidus416Math.PrimeP (F d residue)
open Solidus416Math.Edwards (OnCurve ProjEq scalarAction)

namespace Solidus416Core.EdwardsCoreProofs

open FieldProofs FieldCompleteProofs
local notation "Point" => edwards.EdwardsPoint

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option maxHeartbeats 400000

local instance (x : FieldElement) : Decidable (ValidRust x) :=
  decidable_of_iff (∀ i : Fin 8, x[i.val]!.val < B)
    ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩

abbrev ValidRust (P : Point) : Prop :=
  FieldProofs.ValidRust P.x ∧ FieldProofs.ValidRust P.y ∧
    FieldProofs.ValidRust P.z ∧ FieldProofs.ValidRust P.t

def toModelPoint (P : Point) : Solidus416Math.Edwards.Coords :=
  ⟨toField P.x, toField P.y, toField P.z⟩

def toExtendedModel (P : Point) : Solidus416Math.Edwards.ExtendedCoords :=
  ⟨toField P.x, toField P.y, toField P.z, toField P.t⟩

structure OnCurveRust (P : Point) : Prop where
  valid : ValidRust P
  curve : OnCurve (toModelPoint P)
  consistent : toField P.x * toField P.y = toField P.z * toField P.t

theorem onCurveRust_iff (P : Point) :
    OnCurveRust P ↔ ValidRust P ∧ Solidus416Math.Edwards.ExtendedOnCurve (toExtendedModel P) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem rust_edwards_from_extended_spec (x y z t : FieldElement) :
    edwards.EdwardsPoint.from_extended x y z t = ok (⟨x, y, z, t⟩ : Point) ∧
      toModelPoint ⟨x, y, z, t⟩ = ⟨toField x, toField y, toField z⟩ ∧
      (FieldProofs.ValidRust x → FieldProofs.ValidRust y → FieldProofs.ValidRust z →
        FieldProofs.ValidRust t → ValidRust ⟨x, y, z, t⟩) :=
  ⟨rfl, rfl, fun hx hy hz ht => ⟨hx, hy, hz, ht⟩⟩

theorem rust_edwards_to_extended_spec (P : Point) :
    edwards.EdwardsPoint.to_extended P = ok (P.x, P.y, P.z, P.t) := rfl

theorem rust_edwards_identity_spec :
    ∃ R, edwards.EdwardsPoint.IDENTITY = ok R ∧ OnCurveRust R ∧ toModelPoint R = Solidus416Math.Edwards.identity := by
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  let R : Point := ⟨FieldElement.ZERO, o, o, FieldElement.ZERO⟩
  have h : toModelPoint R = Solidus416Math.Edwards.identity := by
    simp only [R, toModelPoint, rust_zero_field, lo, Solidus416Math.Edwards.identity]
  refine ⟨R, by simp only [edwards.EdwardsPoint.IDENTITY, eo, bind_ok, R],
    ⟨⟨rust_zero_valid, ho, ho, rust_zero_valid⟩,
      h ▸ Solidus416Math.Edwards.identity_onCurve, ?_⟩, h⟩
  simp only [R, rust_zero_field, lo]
  decide

theorem rust_edwards_basepoint_spec :
    ∃ R, edwards.EdwardsPoint.GENERATOR = ok R ∧ OnCurveRust R ∧ toModelPoint R = Solidus416Math.Edwards.basepoint := by
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  have call := edwards.EdwardsPoint.GENERATOR.eq_def
  rw [eo, bind_ok] at call
  refine ⟨_, call, ?_, ?_⟩
  · refine ⟨⟨by dsimp only; decide, by dsimp only; decide, ho, by dsimp only; decide⟩, ?_, ?_⟩
    · rw [show toModelPoint _ = Solidus416Math.Edwards.basepoint by
        simp only [toModelPoint, lo, Solidus416Math.Edwards.basepoint, Solidus416Math.Edwards.Coords.mk.injEq]
        decide]
      exact Solidus416Math.Edwards.basepoint_onCurve
    · dsimp only
      rw [lo]
      decide +kernel
  · simp only [toModelPoint, lo, Solidus416Math.Edwards.basepoint, Solidus416Math.Edwards.Coords.mk.injEq]
    decide

open Solidus416Math.Edwards

/-- Extended addition with the stored product coordinates. -/
def extendedSum (P Q : ExtendedCoords) : ExtendedCoords :=
  let a := P.x * Q.x
  let b := P.y * Q.y
  let c := (44875 : F) * (P.t * Q.t)
  let z := P.z * Q.z
  let e := (P.x + P.y) * (Q.x + Q.y) - a - b
  let f := z - c
  let g := z + c
  let h := b - a
  ⟨e*g, f*h, f*g, e*h⟩

theorem extendedSum_complete {P Q : ExtendedCoords}
    (hp : ExtendedOnCurve P) (hq : ExtendedOnCurve Q) :
    ExtendedOnCurve (extendedSum P Q) ∧
      ProjEq (extendedSum P Q).toCoords (add P.toCoords Q.toCoords) := by
  let s := P.z * Q.z
  have nz : s ≠ 0 := Solidus416Math.PrimeP.mul_ne hp.1.1 hq.1.1
  have scaleEq : scale (s^2) (extendedSum P Q).toCoords = add P.toCoords Q.toCoords := by
    have hxy : s * (P.t * Q.t) = P.x * P.y * Q.x * Q.y := by
      have h₁ := hp.2
      have h₂ := hq.2
      dsimp [s]
      clear * - h₁ h₂
      grobner
    simp only [extendedSum, add, scale, ExtendedCoords.toCoords, Coords.mk.injEq]
    change (_ = _) ∧ (_ = _) ∧ (_ = _)
    unfold s at hxy
    clear * - hxy
    exact ⟨by grobner, by grobner, by grobner⟩
  have hc : OnCurve (scale (s^2) (extendedSum P Q).toCoords) :=
    scaleEq ▸ add_complete hp.1 hq.1
  have hi := Solidus416Math.PrimeP.inv_mul (Solidus416Math.PrimeP.mul_ne nz nz)
  have hs : s^2 * Solidus416Math.PrimeP.inv (s^2) = 1 := by
    simpa only [pow_two, Solidus416Math.PrimeP.inv] using hi
  have hz : (extendedSum P Q).z ≠ 0 := by
    intro e
    apply hc.1
    change s^2 * (extendedSum P Q).z = 0
    rw [e]
    grobner
  have cv := scale_curve hc.2 (Solidus416Math.PrimeP.inv (s^2))
  have unscale : scale (Solidus416Math.PrimeP.inv (s^2))
      (scale (s^2) (extendedSum P Q).toCoords) = (extendedSum P Q).toCoords := by
    let C := (extendedSum P Q).toCoords
    have cancel (a : F) : Solidus416Math.PrimeP.inv (s^2) * (s^2 * a) = a := by
      rw [← mul_assoc, mul_comm (Solidus416Math.PrimeP.inv (s^2)), hs, one_mul]
    change scale (Solidus416Math.PrimeP.inv (s^2)) (scale (s^2) C) = C
    cases C
    unfold scale
    rw [cancel, cancel, cancel]
  rw [unscale] at cv
  refine ⟨⟨⟨hz, cv⟩, ?_⟩, ?_⟩
  · simp only [extendedSum]
    grobner
  · rw [← scaleEq]
    simp only [ProjEq, scale]
    exact ⟨by grobner, by grobner⟩

abbrev Projective := edwards.ProjectivePoint

def project (P : Point) : Projective := ⟨P.x, P.y, P.z⟩

abbrev ValidProjective (P : Projective) : Prop :=
  FieldProofs.ValidRust P.x ∧ FieldProofs.ValidRust P.y ∧ FieldProofs.ValidRust P.z

def projectiveModel (P : Projective) : Coords := ⟨toField P.x, toField P.y, toField P.z⟩

abbrev OnCurveProjective (P : Projective) : Prop := ValidProjective P ∧ OnCurve (projectiveModel P)

theorem project_onCurve (P : Point) (h : OnCurveRust P) : OnCurveProjective (project P) :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.2⟩

@[simp] theorem rust_edwards_projective (P : Point) :
    edwards.EdwardsPoint.projective P = ok (project P) := rfl

theorem rust_edwards_add_outputs (P Q : Point) (hp : ValidRust P) (hq : ValidRust Q) :
    ∃ R, edwards.EdwardsPoint.add P Q = ok R ∧
      edwards.EdwardsPoint.add_to_projective P Q = ok (project R) ∧
      ValidRust R ∧ toExtendedModel R = extendedSum (toExtendedModel P) (toExtendedModel Q) := by
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec P.x Q.x hp.1 hq.1
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec P.y Q.y hp.2.1 hq.2.1
  obtain ⟨tt, ett, htt, ltt⟩ := rust_mul_spec P.t Q.t hp.2.2.2 hq.2.2.2
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_small_spec tt htt 44875#u32
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec P.z Q.z hp.2.2.1 hq.2.2.1
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec P.x P.y hp.1 hp.2.1
  obtain ⟨u, eu, hu, lu⟩ := rust_add_spec Q.x Q.y hq.1 hq.2.1
  obtain ⟨su, esu, hsu, lsu⟩ := rust_mul_spec s u hs hu
  obtain ⟨v, ev, hv, lv⟩ := rust_sub_spec su a hsu ha
  obtain ⟨e, ee, he, le⟩ := rust_sub_spec v b hv hb
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec z c hz hc
  obtain ⟨g, eg, hg, lg⟩ := rust_add_spec z c hz hc
  obtain ⟨h, eh, hh, lh⟩ := rust_sub_spec b a hb ha
  obtain ⟨X, eX, hX, lX⟩ := rust_mul_spec e g he hg
  obtain ⟨Y, eY, hY, lY⟩ := rust_mul_spec f h hf hh
  obtain ⟨Z, eZ, hZ, lZ⟩ := rust_mul_spec f g hf hg
  obtain ⟨T, eT, hT, lT⟩ := rust_mul_spec e h he hh
  refine ⟨⟨X,Y,Z,T⟩, ?_, ?_, ⟨hX,hY,hZ,hT⟩, ?_⟩
  · simp +zetaHave only [edwards.EdwardsPoint.add, edwards.EdwardsPoint.add_factors, rust_mul_trait,
      rust_add_trait, rust_sub_trait, ea, eb, ett, ec, ez, es, eu, esu, ev, ee, ef, eg, eh,
      bind_ok]
    change (do let x ← e.mul g; let y ← f.mul h; let z ← f.mul g; let t ← e.mul h; ok (⟨x,y,z,t⟩ : Point)) = _
    simp only [eX, eY, eZ, eT, bind_tc_ok]
  · simp +zetaHave only [edwards.EdwardsPoint.add_to_projective, edwards.EdwardsPoint.add_factors,
      rust_mul_trait, rust_add_trait, rust_sub_trait, ea, eb, ett, ec, ez, es, eu, esu, ev,
      ee, ef, eg, eh, bind_ok, project]
    change (do let x ← e.mul g; let y ← f.mul h; let z ← f.mul g; ok (⟨x,y,z⟩ : Projective)) = _
    simp only [eX, eY, eZ, bind_tc_ok]
  · simp only [toExtendedModel, extendedSum, lX, lY, lZ, lT, le, lf, lg, lh, lv, lsu,
      la, lb, ltt, lc, lz, ls, lu, show residue (44875#u32).val = (44875 : F) from rfl]
    rw [mul_comm (toField P.t * toField Q.t) (44875 : F)]

theorem rust_edwards_add_onCurve (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.add P Q = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (add (toModelPoint P) (toModelPoint Q)) := by
  obtain ⟨R, er, _, hv, eq⟩ := rust_edwards_add_outputs P Q hp.1 hq.1
  have h := extendedSum_complete ((onCurveRust_iff P).mp hp).2 ((onCurveRust_iff Q).mp hq).2
  rw [← eq] at h
  exact ⟨R, er, (onCurveRust_iff R).mpr ⟨hv, h.1⟩, h.2⟩

theorem rust_edwards_add_to_projective (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.add_to_projective P Q = ok R ∧ OnCurveProjective R ∧
      ProjEq (projectiveModel R) (add (toModelPoint P) (toModelPoint Q)) := by
  obtain ⟨R, er, ep, _, _⟩ := rust_edwards_add_outputs P Q hp.1 hq.1
  obtain ⟨S, es, hs, hm⟩ := rust_edwards_add_onCurve P Q hp hq
  have eq := Result.ok_injective (es.symm.trans er)
  subst S
  exact ⟨_, ep, project_onCurve R hs, hm⟩

theorem rust_projective_double_outputs (P : Projective) (hp : ValidProjective P) :
    ∃ R, edwards.ProjectivePoint.double_to_extended P = ok R ∧
      edwards.ProjectivePoint.double P = ok (project R) ∧ ValidRust R ∧
      toModelPoint R = double (projectiveModel P) ∧
      toField R.x * toField R.y = toField R.z * toField R.t := by
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec P.x P.y hp.1 hp.2.1
  obtain ⟨b, eb, hb, lb⟩ := rust_square_spec s hs
  obtain ⟨c, ec, hc, lc⟩ := rust_square_spec P.x hp.1
  obtain ⟨d, ed, hd, ld⟩ := rust_square_spec P.y hp.2.1
  obtain ⟨g, eg, hg, lg⟩ := rust_add_spec c d hc hd
  obtain ⟨zz, ezz, hzz, lzz⟩ := rust_square_spec P.z hp.2.2
  obtain ⟨z2, ez2, hz2, lz2⟩ := rust_double_spec zz hzz
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec g z2 hg hz2
  obtain ⟨e, ee, he, le⟩ := rust_sub_spec b g hb hg
  obtain ⟨h, eh, hh, lh⟩ := rust_sub_spec c d hc hd
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec e f he hf
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec g h hg hh
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec f g hf hg
  obtain ⟨t, et, ht, lt⟩ := rust_mul_spec e h he hh
  have doubled : toField z2 = toField zz * 2 := by
    rw [lz2]
    clear * - zz
    grobner
  refine ⟨⟨x,y,z,t⟩, ?_, ?_, ⟨hx,hy,hz,ht⟩, ?_, ?_⟩
  · simp +zetaHave only [edwards.ProjectivePoint.double_to_extended, edwards.ProjectivePoint.double_factors,
      rust_add_trait, rust_sub_trait, rust_mul_trait, es, eb, ec, ed, eg, ezz, ez2, ef, ee, eh,
      bind_ok]
    change (do let x ← e.mul f; let y ← g.mul h; let z ← f.mul g; let t ← e.mul h; ok (⟨x,y,z,t⟩ : Point)) = _
    simp only [ex, ey, ez, et, bind_tc_ok]
  · simp +zetaHave only [edwards.ProjectivePoint.double, edwards.ProjectivePoint.double_factors,
      rust_add_trait, rust_sub_trait, rust_mul_trait, es, eb, ec, ed, eg, ezz, ez2, ef, ee, eh,
      bind_ok, project]
    change (do let x ← e.mul f; let y ← g.mul h; let z ← f.mul g; ok (⟨x,y,z⟩ : Projective)) = _
    simp only [ex, ey, ez, bind_tc_ok]
  · simp only [toModelPoint, projectiveModel, double, lx, ly, lz, le, lf, lg, lh, lb, ls, lc,
      ld, doubled, lzz, Coords.mk.injEq]
    exact ⟨True.intro, True.intro, mul_comm _ _⟩
  · simp only [lx, ly, lz, lt]
    clear * - x y z t e f g h
    grobner

theorem rust_projective_double_to_extended (P : Projective) (hp : OnCurveProjective P) :
    ∃ R, edwards.ProjectivePoint.double_to_extended P = ok R ∧ OnCurveRust R ∧
      toModelPoint R = double (projectiveModel P) := by
  obtain ⟨R, er, _, hv, em, ht⟩ := rust_projective_double_outputs P hp.1
  exact ⟨R, er, ⟨hv, em ▸ double_complete hp.2, ht⟩, em⟩

theorem rust_projective_double (P : Projective) (hp : OnCurveProjective P) :
    ∃ R, edwards.ProjectivePoint.double P = ok R ∧ OnCurveProjective R ∧
      projectiveModel R = double (projectiveModel P) := by
  obtain ⟨R, _, er, hv, em, ht⟩ := rust_projective_double_outputs P hp.1
  exact ⟨_, er, project_onCurve R ⟨hv, em ▸ double_complete hp.2, ht⟩, em⟩

theorem rust_edwards_double_onCurve (P : Point) (hp : OnCurveRust P) :
    ∃ R, edwards.EdwardsPoint.double P = ok R ∧ OnCurveRust R ∧
      toModelPoint R = double (toModelPoint P) := by
  simpa only [edwards.EdwardsPoint.double, rust_edwards_projective, bind_ok, project, projectiveModel, toModelPoint] using
    rust_projective_double_to_extended (project P) (project_onCurve P hp)

theorem rust_edwards_neg_ref_spec (P : Point) (hp : ValidRust P) :
    ∃ R, Shared0EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧
      ValidRust R ∧ toModelPoint R = neg (toModelPoint P) ∧ toField R.t = -toField P.t := by
  obtain ⟨x, ex, hx, lx⟩ := rust_neg_spec P.x hp.1
  obtain ⟨t, et, ht, lt⟩ := rust_neg_spec P.t hp.2.2.2
  exact ⟨⟨x, P.y, P.z, t⟩, by
    simp only [Shared0EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg, rust_neg_trait, ex, et, bind_ok],
    ⟨hx, hp.2.1, hp.2.2.1, ht⟩, by simp only [toModelPoint, neg, lx], lt⟩

theorem rust_edwards_neg_spec (P : Point) (hp : ValidRust P) :
    ∃ R, edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧
      ValidRust R ∧ toModelPoint R = neg (toModelPoint P) ∧ toField R.t = -toField P.t :=
  rust_edwards_neg_ref_spec P hp

theorem rust_edwards_neg_ref_onCurve (P : Point) (hp : OnCurveRust P) :
    ∃ R, Shared0EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧
      OnCurveRust R ∧ toModelPoint R = neg (toModelPoint P) := by
  obtain ⟨R, er, hv, em, et⟩ := rust_edwards_neg_ref_spec P hp.1
  refine ⟨R, er, ⟨hv, em ▸ neg_onCurve hp.2, ?_⟩, em⟩
  have h := hp.3
  change (toModelPoint R).x * (toModelPoint R).y = (toModelPoint R).z * toField R.t
  rw [em, et]
  dsimp only [neg, toModelPoint]
  clear * - h
  grobner

theorem rust_edwards_sub_onCurve (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.sub P Q = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (add (toModelPoint P) (neg (toModelPoint Q))) := by
  obtain ⟨N, en, hn, ln⟩ := rust_edwards_neg_ref_onCurve Q hq
  obtain ⟨R, er, hr, lr⟩ := rust_edwards_add_onCurve P N hp hn
  exact ⟨R, by simp only [edwards.EdwardsPoint.sub, en, bind_ok, er], hr, ln ▸ lr⟩

theorem rust_edwards_conditional_select_spec (P Q : Point) (choice : U8)
    (hp : ValidRust P) (hq : ValidRust Q) :
    ∃ R, edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select P Q choice = ok R ∧
      ValidRust R ∧ (choice = 0#u8 → R = P) ∧ (choice = 1#u8 → R = Q) := by
  obtain ⟨x, ex, hx, x0, x1⟩ := rust_conditional_select_spec P.x Q.x choice hp.1 hq.1
  obtain ⟨y, ey, hy, y0, y1⟩ := rust_conditional_select_spec P.y Q.y choice hp.2.1 hq.2.1
  obtain ⟨z, ez, hz, z0, z1⟩ := rust_conditional_select_spec P.z Q.z choice hp.2.2.1 hq.2.2.1
  obtain ⟨t, et, ht, t0, t1⟩ := rust_conditional_select_spec P.t Q.t choice hp.2.2.2 hq.2.2.2
  exact ⟨⟨x, y, z, t⟩, by
    simp only [edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select,
      ex, ey, ez, et, bind_ok],
    ⟨hx, hy, hz, ht⟩, fun h => by rw [x0 h, y0 h, z0 h, t0 h],
    fun h => by rw [x1 h, y1 h, z1 h, t1 h]⟩

theorem rust_edwards_conditional_assign_spec (P Q : Point) (choice : U8)
    (hp : ValidRust P) (hq : ValidRust Q) :
    ∃ R, subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable P Q choice = ok R ∧
      ValidRust R ∧ (choice = 0#u8 → R = P) ∧ (choice = 1#u8 → R = Q) :=
  rust_edwards_conditional_select_spec P Q choice hp hq

@[simp] theorem rust_edwards_sub_ref_trait (P Q : Point) :
    Shared1EdwardsPoint.Insts.CoreOpsArithSubShared0EdwardsPointEdwardsPoint.sub P Q =
      edwards.EdwardsPoint.sub P Q := rfl

@[simp] theorem rust_edwards_sub_trait (P Q : Point) :
    edwards.EdwardsPoint.Insts.CoreOpsArithSubEdwardsPointEdwardsPoint.sub P Q = edwards.EdwardsPoint.sub P Q := rfl

@[simp] theorem rust_edwards_clone_spec (P : Point) :
    edwards.EdwardsPoint.Insts.CoreCloneClone.clone P = ok P := rfl

def choiceByte (b : Bool) : U8 := if b then 1#u8 else 0#u8

private theorem choice_and_prop (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then 1#u8 else 0#u8) &&& (if b then 1#u8 else 0#u8)) =
      (if a ∧ b then 1#u8 else 0#u8) := by
  by_cases ha : a <;> by_cases hb : b
  · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩]
    rfl
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

theorem byte_ct_eq (a b : U8) :
    _root_.U8.Insts.SubtleConstantTimeEq.ct_eq a b = ok (if a = b then 1#u8 else 0#u8) := by
  simp only [_root_.U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]

instance projEqDecidable (P Q : Solidus416Math.Edwards.Coords) :
    Decidable (ProjEq P Q) := by unfold ProjEq; infer_instance

theorem rust_edwards_ct_eq_spec (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    edwards.EdwardsPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if ProjEq (toModelPoint P) (toModelPoint Q) then 1#u8 else 0#u8) := by
  obtain ⟨x, ex, hx, nx⟩ := rust_mul_spec P.x Q.z hp.1.1 hq.1.2.2.1
  obtain ⟨x', ex', hx', nx'⟩ := rust_mul_spec Q.x P.z hq.1.1 hp.1.2.2.1
  obtain ⟨y, ey, hy, ny⟩ := rust_mul_spec P.y Q.z hp.1.2.1 hq.1.2.2.1
  obtain ⟨y', ey', hy', ny'⟩ := rust_mul_spec Q.y P.z hq.1.2.1 hp.1.2.2.1
  simp only [edwards.EdwardsPoint.Insts.SubtleConstantTimeEq.ct_eq, rust_mul_trait, ex, ex', ey, ey',
    bind_ok, rust_ct_eq_spec x x' hx hx', rust_ct_eq_spec y y' hy hy', nx, nx', ny, ny',
    subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand]
  exact congrArg ok (choice_and_prop _ _)

theorem rust_edwards_zeroize_spec (P : Point) :
    edwards.EdwardsPoint.Insts.ZeroizeZeroize.zeroize P = edwards.EdwardsPoint.IDENTITY := by
  simp only [edwards.EdwardsPoint.Insts.ZeroizeZeroize.zeroize, rust_zeroize_spec, bind_ok]


open Solidus416Math.Edwards

attribute [local irreducible] FieldProofs.toField

/-! ### Coordinate conversions -/

theorem rust_edwards_from_extended_onCurve (x y z t : FieldElement)
    (hx : FieldProofs.ValidRust x) (hy : FieldProofs.ValidRust y) (hz : FieldProofs.ValidRust z)
    (ht : FieldProofs.ValidRust t)
    (h : ExtendedOnCurve ⟨toField x, toField y, toField z, toField t⟩) :
    edwards.EdwardsPoint.from_extended x y z t = ok ⟨x, y, z, t⟩ ∧
      OnCurveRust ⟨x, y, z, t⟩ :=
  ⟨rfl, ⟨⟨hx, hy, hz, ht⟩, h.1, h.2⟩⟩

theorem rust_edwards_to_extended_onCurve (P : Point) (hP : OnCurveRust P) :
    ∃ x y z t, edwards.EdwardsPoint.to_extended P = ok (x, y, z, t) ∧
      FieldProofs.ValidRust x ∧ FieldProofs.ValidRust y ∧
      FieldProofs.ValidRust z ∧ FieldProofs.ValidRust t ∧
      (⟨toField x, toField y, toField z, toField t⟩ : ExtendedCoords) = toExtendedModel P ∧
      ExtendedOnCurve ⟨toField x, toField y, toField z, toField t⟩ :=
  ⟨P.x, P.y, P.z, P.t, rust_edwards_to_extended_spec P, hP.1.1, hP.1.2.1, hP.1.2.2.1,
    hP.1.2.2.2, rfl, hP.2, hP.3⟩

theorem rust_edwards_from_affine_spec (x y : FieldElement)
    (hx : FieldProofs.ValidRust x) (hy : FieldProofs.ValidRust y) :
    ∃ opt I, edwards.EdwardsPoint.from_affine x y = ok opt ∧
      edwards.EdwardsPoint.IDENTITY = ok I ∧ OnCurveRust opt.value ∧
      (opt.flag = 1#u8 ↔ AffineCurve (toField x) (toField y)) ∧
      (opt.flag = 1#u8 → toModelPoint opt.value = affine (toField x) (toField y)) ∧
      (¬ AffineCurve (toField x) (toField y) → opt.value = I) ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) := by
  obtain ⟨xx, exx, hxx, lxx⟩ := rust_square_spec x hx
  obtain ⟨yy, eyy, hyy, lyy⟩ := rust_square_spec y hy
  obtain ⟨lhs, el, hl, ll⟩ := rust_add_spec xx yy hxx hyy
  obtain ⟨prod, ep, hp, lp⟩ := rust_mul_spec xx yy hxx hyy
  obtain ⟨scaled, es, hs, ls⟩ := rust_mul_small_spec prod hp 44875#u32
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨rhs, er, hr, lr⟩ := rust_sub_spec o scaled ho hs
  obtain ⟨I, eI, hI, _⟩ := rust_edwards_identity_spec
  obtain ⟨t, et, ht, lt⟩ := rust_mul_spec x y hx hy
  let P : Point := ⟨x, y, o, t⟩
  let c := if toField lhs = toField rhs then 1#u8 else 0#u8
  obtain ⟨R, eR, hR, zR, oR⟩ := rust_edwards_conditional_select_spec I P c hI.1 ⟨hx, hy, ho, ht⟩
  have test : toField lhs = toField rhs ↔ AffineCurve (toField x) (toField y) := by
    simp only [ll, lr, lo, ls, lp, lxx, lyy, AffineCurve,
      show residue (44875#u32).val = (44875 : F) from rfl,
      show d = -(44875 : F) from rfl]
    constructor <;> intro h <;> (clear * - h; grobner)
  have flag : c = 1#u8 ↔ AffineCurve (toField x) (toField y) := by
    by_cases same : toField lhs = toField rhs
    · change (if toField lhs = toField rhs then 1#u8 else 0#u8) = 1#u8 ↔ _
      rw [ite_eq_left same]
      exact ⟨fun _ => test.mp same, fun _ => rfl⟩
    · change (if toField lhs = toField rhs then 1#u8 else 0#u8) = 1#u8 ↔ _
      rw [ite_eq_right same]
      exact ⟨fun h => ((by decide : (0#u8) ≠ 1#u8) h).elim,
        fun h => (same (test.mpr h)).elim⟩
  have model : toModelPoint P = affine (toField x) (toField y) := by
    simp only [P, toModelPoint, affine, lo]
  have bit : c = 0#u8 ∨ c = 1#u8 := by unfold c; split <;> simp
  have eEq : FieldElement.Insts.SubtleConstantTimeEq.ct_eq lhs rhs = ok c := rust_ct_eq_spec lhs rhs hl hr
  refine ⟨⟨R, c⟩, I, ?_, eI, ?_, flag, ?_, ?_, bit⟩
  · simp only [edwards.EdwardsPoint.from_affine, rust_add_trait, rust_mul_trait, rust_sub_trait,
      exx, eyy, el, ep, es, eo, er, eEq, et, eI, bind_ok]
    change (do let point ← edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select I P c
               subtle.CtOption.new point c) = _
    simp only [eR, bind_tc_ok, subtle.CtOption.new]
  · rcases bit with z | o
    · exact zR z ▸ hI
    · rw [oR o]
      refine ⟨⟨hx, hy, ho, ht⟩, model ▸ affine_onCurve (flag.mp o), ?_⟩
      simp only [P, lt, lo, one_mul]
  · intro h
    rw [oR h, model]
  · intro h
    rcases bit with z | o
    · exact zR z
    · exact (h (flag.mp o)).elim

/-- The affine chart given by inversion of the projective denominator. -/
def affineChart (P : Coords) : F × F :=
  (P.x * P.z ^ (p - 2), P.y * P.z ^ (p - 2))

private theorem affineChart_of_inverse (P : Coords) (h : Curve P) (i : F)
    (inv : P.z * i = 1) :
    AffineCurve (P.x*i) (P.y*i) ∧ ProjEq (affine (P.x*i) (P.y*i)) P := by
  have scaled := scale_curve h i
  have hz : (scale i P).z = 1 := by
    change i * P.z = 1
    rw [Lean.Grind.CommSemiring.mul_comm, inv]
  refine ⟨?_, ?_⟩
  · unfold Curve at scaled
    rw [hz] at scaled
    simp only [scale] at scaled
    unfold AffineCurve
    clear h
    grobner
  · simp only [affine, ProjEq]
    constructor <;> grobner

theorem affineChart_spec (P : Coords) (h : OnCurve P) :
    AffineCurve (affineChart P).1 (affineChart P).2 ∧
      ProjEq (affine (affineChart P).1 (affineChart P).2) P :=
  affineChart_of_inverse P h.2 _ (Solidus416Math.PrimeP.inv_mul h.1)

theorem rust_edwards_to_affine_spec (P : Point) (hP : OnCurveRust P) :
    ∃ x y, edwards.EdwardsPoint.to_affine P = ok (x, y) ∧
      FieldProofs.ValidRust x ∧ FieldProofs.ValidRust y ∧
      (toField x, toField y) = affineChart (toModelPoint P) ∧
      AffineCurve (toField x) (toField y) ∧
      ProjEq (affine (toField x) (toField y)) (toModelPoint P) := by
  obtain ⟨z, ez, hz, lz, _, _⟩ := rust_invert_spec P.z hP.1.2.2.1
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec P.x z hP.1.1 hz
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec P.y z hP.1.2.1 hz
  refine ⟨x, y, ?_, hx, hy, ?_, ?_⟩
  · simp only [edwards.EdwardsPoint.to_affine, ez, ex, ey, rust_mul_trait, bind_ok]
  · simp only [affineChart, toModelPoint, lx, ly, lz]
  · simpa only [affineChart, toModelPoint, lx, ly, lz] using affineChart_spec _ hP.2

/-- The affine Edwards-to-Montgomery isogeny, with inversion extended by zero. -/
def montgomeryIsogeny (x y : F) : F × F :=
  (y ^ 2 * (x ^ (p - 2)) ^ 2, y * (2 - x ^ 2 - y ^ 2) * (x ^ (p - 2)) ^ 3)

theorem montgomeryIsogeny_zero (y : F) : montgomeryIsogeny 0 y = (0, 0) := by
  simp only [montgomeryIsogeny, Solidus416Math.PrimeP.inv_zero, Prod.mk.injEq]
  constructor <;> grobner

private theorem montgomery_polynomial (x y inv : F) (hi : x * inv = 1)
    (h : x^2 + y^2 = 1 + (-(44875 : F))*x^2*y^2) :
    (y * (2 - x^2 - y^2) * inv^3)^2 =
      (y^2*inv^2)^3 + (179502 : F)*(y^2*inv^2)^2 + y^2*inv^2 := by
  grobner

theorem montgomeryIsogeny_onCurve {x y : F} (h : AffineCurve x y) :
    Solidus416Math.Montgomery.OnMontgomery (montgomeryIsogeny x y).1
      (montgomeryIsogeny x y).2 := by
  by_cases hx : x = 0
  · rw [hx, montgomeryIsogeny_zero]
    unfold Solidus416Math.Montgomery.OnMontgomery
    decide
  exact montgomery_polynomial x y _ (Solidus416Math.PrimeP.inv_mul hx) h

private theorem montgomery_ratios (x y b : F) (h : x*b = 1) :
    ((y*b)^2, (y*b)*(b^2+b^2-1-(y*b)^2)) =
      (y^2*b^2, y*(2-x^2-y^2)*b^3) := by
  simp only [Prod.mk.injEq]
  constructor <;> grobner

theorem montgomery_projective (P : Coords) (hP : OnCurve P) :
    let a := P.y * P.x ^ (p - 2)
    let b := P.z * P.x ^ (p - 2)
    (a ^ 2, a * (b ^ 2 + b ^ 2 - 1 - a ^ 2)) =
      montgomeryIsogeny (affineChart P).1 (affineChart P).2 := by
  let x := (affineChart P).1
  let y := (affineChart P).2
  let a := P.y * P.x ^ (p - 2)
  let b := P.z * P.x ^ (p - 2)
  change (a^2, a*(b^2+b^2-1-a^2)) = montgomeryIsogeny x y
  by_cases hx : P.x = 0
  · have x0 : x = 0 := by simp only [x, affineChart, hx, Lean.Grind.Semiring.zero_mul]
    have a0 : a = 0 := by
      simp only [a, hx, Solidus416Math.PrimeP.inv_zero, Lean.Grind.Semiring.mul_zero]
    rw [x0, a0, montgomeryIsogeny_zero]
    simp only [Prod.mk.injEq]
    exact ⟨rfl, Lean.Grind.Semiring.zero_mul _⟩
  · have iz := Solidus416Math.PrimeP.inv_mul hP.1
    have ix := Solidus416Math.PrimeP.inv_mul hx
    have ratios (iz ix : F) (hz : P.z*iz = 1) (hx : P.x*ix = 1) :
        (P.x*iz)*(P.z*ix) = 1 ∧ P.y*ix = (P.y*iz)*(P.z*ix) := by
      clear * - hz hx
      constructor <;> grobner
    obtain ⟨xb, aa⟩ : x*b = 1 ∧ a = y*b := ratios _ _ iz ix
    have hx' : x ≠ 0 := by
      intro hz
      rw [hz, Lean.Grind.Semiring.zero_mul] at xb
      exact (by decide : (0 : F) ≠ 1) xb
    have unique (u v w : F) (h : u*v = 1) (h' : u*w = 1) : v = w := by
      clear * - h h'
      grobner
    have bb : b = x^(p-2) := unique _ _ _ xb (Solidus416Math.PrimeP.inv_mul hx')
    rw [aa]
    simpa only [montgomeryIsogeny, ← bb] using montgomery_ratios x y b xb

theorem rust_edwards_to_montgomery_affine_spec (P : Point) (hP : OnCurveRust P) :
    ∃ u v, edwards.EdwardsPoint.to_montgomery_affine P = ok (u, v) ∧
      FieldProofs.ValidRust u ∧ FieldProofs.ValidRust v ∧
      (toField u, toField v) =
        montgomeryIsogeny (affineChart (toModelPoint P)).1 (affineChart (toModelPoint P)).2 ∧
      Solidus416Math.Montgomery.OnMontgomery (toField u) (toField v) := by
  obtain ⟨ix, ei, hi, li, _, _⟩ := rust_invert_spec P.x hP.1.1
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec P.y ix hP.1.2.1 hi
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec P.z ix hP.1.2.2.1 hi
  obtain ⟨u, eu, hu, lu⟩ := rust_square_spec a ha
  obtain ⟨b2, eb2, hb2, lb2⟩ := rust_square_spec b hb
  obtain ⟨db, ed, hd, ld⟩ := rust_double_spec b2 hb2
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨s, es, hs, ls⟩ := rust_sub_spec db o hd ho
  obtain ⟨t, et, ht, lt⟩ := rust_sub_spec s u hs hu
  obtain ⟨v, ev, hv, lv⟩ := rust_mul_spec a t ha ht
  have model : (toField u, toField v) =
      montgomeryIsogeny (affineChart (toModelPoint P)).1 (affineChart (toModelPoint P)).2 := by
    rw [lu, lv, lt, ls, ld, lb2, lo, lu, la, lb, li]
    exact montgomery_projective (toModelPoint P) hP.2
  refine ⟨u, v, ?_, hu, hv, model, ?_⟩
  · simp only [edwards.EdwardsPoint.to_montgomery_affine, rust_mul_trait, rust_sub_trait,
      ei, ea, eb, eu, eb2, ed, eo, es, et, ev, bind_ok]
  · change Solidus416Math.Montgomery.OnMontgomery (toField u, toField v).1 (toField u, toField v).2
    rw [model]
    exact montgomeryIsogeny_onCurve (affineChart_spec _ hP.2).1

/-! ### On-curve points modulo projective equality -/

private abbrev CurvePoint := { P : Coords // OnCurve P }

private def pointSetoid : Setoid CurvePoint where
  r P Q := ProjEq P.val Q.val
  iseqv := ⟨fun _ => projEq_refl _, fun h => projEq_symm h,
    fun {_ Q _} h₁ h₂ => projEq_trans Q.property h₁ h₂⟩

/-- The Solidus416 Edwards group before restricting to the prime-order subgroup. -/
def EdwardsGroup := Quotient pointSetoid

def pointClass (P : Coords) (hp : OnCurve P) : EdwardsGroup :=
  Quotient.mk pointSetoid ⟨P, hp⟩

theorem pointClass_eq {P Q : Coords} {hp : OnCurve P} {hq : OnCurve Q} :
    pointClass P hp = pointClass Q hq ↔ ProjEq P Q :=
  ⟨fun e => @Quotient.exact _ pointSetoid ⟨P, hp⟩ ⟨Q, hq⟩ e,
    fun h => @Quotient.sound _ pointSetoid ⟨P, hp⟩ ⟨Q, hq⟩ h⟩

theorem pointClass_eq_of_eq {P Q : Coords} (e : P = Q) (hp : OnCurve P) (hq : OnCurve Q) :
    pointClass P hp = pointClass Q hq := by
  subst Q
  rfl

instance : Add EdwardsGroup where
  add := Quotient.lift₂
    (fun P Q => pointClass (add P.val Q.val) (add_complete P.property Q.property))
    (fun P Q P' Q' hp hq => pointClass_eq.mpr
      (add_projEq_compat P.property P'.property Q.property Q'.property hp hq))

instance : Zero EdwardsGroup where
  zero := pointClass identity identity_onCurve

instance : Neg EdwardsGroup where
  neg := Quotient.lift
    (fun P => pointClass (neg P.val) (neg_onCurve P.property))
    (fun _ _ hp => pointClass_eq.mpr (neg_projEq_compat hp))

instance : AddCommGroup EdwardsGroup where
  add_assoc A B C := by
    induction A using Quotient.inductionOn with
    | h P =>
      induction B using Quotient.inductionOn with
      | h Q =>
        induction C using Quotient.inductionOn with
        | h R => exact pointClass_eq.mpr (Solidus416Math.Edwards.add_assoc P.property Q.property R.property)
  zero_add A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (add_identity_left P.property)
  add_zero A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (add_identity_right P.property)
  neg_add_cancel A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (projEq_trans (add_complete P.property (neg_onCurve P.property))
        (Solidus416Math.Edwards.add_comm) (add_neg_right P.property))
  add_comm A B := by
    induction A using Quotient.inductionOn with
    | h P =>
      induction B using Quotient.inductionOn with
      | h Q => exact pointClass_eq.mpr (Solidus416Math.Edwards.add_comm)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  sub_eq_add_neg := by intros; rfl

theorem pointClass_identity : pointClass identity identity_onCurve = 0 := rfl

theorem pointClass_add {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    pointClass (add P Q) (add_complete hp hq) = pointClass P hp + pointClass Q hq := rfl

theorem pointClass_neg {P : Coords} (hp : OnCurve P) :
    pointClass (neg P) (neg_onCurve hp) = - pointClass P hp := rfl

theorem pointClass_double {P : Coords} (hp : OnCurve P) :
    pointClass (double P) (double_complete hp) = (2 : Nat) • pointClass P hp := by
  rw [two_nsmul, ← pointClass_add]
  exact pointClass_eq.mpr (double_eq_add_self hp)

theorem pointClass_scalarAction (n : Nat) {P : Coords} (hp : OnCurve P) :
    pointClass (scalarAction n P) (scalarAction_onCurve n hp) = n • pointClass P hp := by
  induction n with
  | zero => simp only [scalarAction, pointClass_identity, zero_nsmul]
  | succ n ih =>
    exact (pointClass_add (scalarAction_onCurve n hp) hp).trans (by rw [ih, succ_nsmul])

abbrev rustClass (P : Point) (hp : OnCurveRust P) : EdwardsGroup :=
  pointClass (toModelPoint P) hp.2

instance : Inhabited Point := ⟨⟨FieldElement.ZERO, FieldElement.ZERO, FieldElement.ZERO, FieldElement.ZERO⟩⟩

theorem rust_edwards_neg_onCurve (P : Point) (hP : OnCurveRust P) :
    ∃ R, edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧
      OnCurveRust R ∧ toModelPoint R = neg (toModelPoint P) :=
  rust_edwards_neg_ref_onCurve P hP

@[simp] theorem rust_edwards_sub_rhs_ref_trait (P Q : Point) :
    edwards.EdwardsPoint.Insts.CoreOpsArithSubShared0EdwardsPointEdwardsPoint.sub P Q =
      edwards.EdwardsPoint.sub P Q := rfl

theorem rust_edwards_add_assign_spec (P Q : Point) (hP : OnCurveRust P) (hQ : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.Insts.CoreOpsArithAddAssignEdwardsPoint.add_assign P Q = ok R ∧
      OnCurveRust R ∧ ProjEq (toModelPoint R) (add (toModelPoint P) (toModelPoint Q)) :=
  rust_edwards_add_onCurve P Q hP hQ

theorem rust_edwards_conditional_select_onCurve (P Q : Point) (c : U8)
    (hP : OnCurveRust P) (hQ : OnCurveRust Q) (hc : c = 0#u8 ∨ c = 1#u8) :
    ∃ R, edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select P Q c = ok R ∧
      OnCurveRust R ∧ (c = 0#u8 → R = P) ∧ (c = 1#u8 → R = Q) := by
  obtain ⟨R, e, _, z, o⟩ := rust_edwards_conditional_select_spec P Q c hP.1 hQ.1
  exact ⟨R, e, hc.elim (fun h => z h ▸ hP) (fun h => o h ▸ hQ), z, o⟩

theorem rust_edwards_zeroize_onCurve (P : Point) :
    ∃ R, edwards.EdwardsPoint.Insts.ZeroizeZeroize.zeroize P = ok R ∧
      OnCurveRust R ∧ toModelPoint R = identity := by
  obtain ⟨R, e, h, model⟩ := rust_edwards_identity_spec
  exact ⟨R, (rust_edwards_zeroize_spec P).trans e, h, model⟩

theorem rust_edwards_mul_by_cofactor_onCurve (P : Point) (hP : OnCurveRust P) :
    ∃ R, edwards.EdwardsPoint.mul_by_cofactor P = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction 4 (toModelPoint P)) := by
  obtain ⟨D, ed, hd, ld⟩ := rust_projective_double (project P) (project_onCurve P hP)
  obtain ⟨R, er, hr, lr⟩ := rust_projective_double_to_extended D hd
  refine ⟨R, by simp only [edwards.EdwardsPoint.mul_by_cofactor,
    rust_edwards_projective, ed, er, bind_ok], hr, ?_⟩
  have hD := double_complete hP.2
  have hR := double_complete hD
  rw [lr, ld, show projectiveModel (project P) = toModelPoint P from rfl, ← pointClass_eq (hp := hR) (hq := scalarAction_onCurve 4 hP.2),
    pointClass_double hD, pointClass_double hP.2, pointClass_scalarAction, smul_smul]
  rfl

/-- The least positive period divides every period by Euclidean reduction. -/
theorem generator_prime_order :
    ProjEq (scalarAction Solidus416Math.n basepoint) identity ∧
      ∀ m, 0 < m → m < Solidus416Math.n → ¬ ProjEq (scalarAction m basepoint) identity := by
  refine ⟨basepoint_period, ?_⟩
  have existsPeriod : ∃ k : Nat, 0 < k ∧ ProjEq (scalarAction k basepoint) identity :=
    ⟨Solidus416Math.n, by decide, basepoint_period⟩
  let k := Nat.find existsPeriod
  have hk : 0 < k ∧ ProjEq (scalarAction k basepoint) identity := Nat.find_spec existsPeriod
  have dvd (t : Nat) (h : ProjEq (scalarAction t basepoint) identity) : k ∣ t := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hmod
    have per := projEq_trans (scalarAction_onCurve t basepoint_onCurve)
      (scalarAction_reduce basepoint_onCurve hk.2 t) h
    have le := Nat.find_min' existsPeriod ⟨Nat.pos_of_ne_zero hmod, per⟩
    exact (Nat.not_le_of_gt (Nat.mod_lt t hk.1)) le
  have hk1 : 1 < k := by
    by_contra hb
    have one : k = 1 := by omega
    have period := hk.2
    rw [one, scalarAction] at period
    exact basepoint_ne_identity
      (projEq_trans (add_complete identity_onCurve basepoint_onCurve)
        (projEq_symm (add_identity_left basepoint_onCurve)) period)
  intro m hm hn per
  have km := Nat.le_of_dvd hm (dvd m per)
  exact Solidus416Math.n_prime k hk1 (km.trans_lt hn) (dvd _ basepoint_period)

theorem rust_edwards_generator_spec :
    ∃ G, edwards.EdwardsPoint.GENERATOR = ok G ∧ OnCurveRust G ∧
      toModelPoint G = basepoint ∧
      ProjEq (scalarAction Solidus416Math.n (toModelPoint G)) identity ∧
      ∀ m, 0 < m → m < Solidus416Math.n → ¬ ProjEq (scalarAction m (toModelPoint G)) identity := by
  obtain ⟨G, e, h, model⟩ := rust_edwards_basepoint_spec
  refine ⟨G, e, h, model, ?_⟩
  rw [model]
  exact generator_prime_order

attribute [local irreducible] scalarAction

/-- The unsigned integer in a radix-`base` window. -/
def unsignedDigit (n base w : Nat) : Nat := n / base ^ w % base

theorem unsignedDigit_sum (n base W : Nat) (_hb : 0 < base) :
    ∑ w ∈ Finset.range W, (unsignedDigit n base w : Int) * (base : Int) ^ w =
      (n % base ^ W : Nat) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.mod_add_div (n % base ^ (W+1)) (base ^ W)
    rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
    exact_mod_cast (show n % base ^ W + unsignedDigit n base W * base ^ W =
        n % base ^ (W+1) from by
      rw [Nat.mul_comm (unsignedDigit n base W), unsignedDigit]
      simpa only [pow_succ] using h)

def byteBit (bytes : Array U8 52#usize) (i : Nat) : Bool :=
  bytes.val[i / 8]!.val.testBit (i % 8)

def readDigits (base : Nat) (digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => readDigits base digit n + base^n * digit n

private theorem readDigits_bound (base : Nat) (digit : Nat → Nat) (h : ∀ i, digit i < base)
    (n : Nat) : readDigits base digit n < base^n := by
  induction n with
  | zero => simp [readDigits]
  | succ n ih =>
    rw [readDigits, pow_succ]
    have hh := Nat.mul_le_mul_left (base^n) (Nat.succ_le_of_lt (h n))
    rw [Nat.mul_succ] at hh
    omega

private theorem readDigits_bit (width : Nat) (_hw : 0 < width) (digit : Nat → Nat)
    (h : ∀ i, digit i < 2^width) (n i : Nat) (hi : i < width * n) :
    (readDigits (2^width) digit n).testBit i = (digit (i/width)).testBit (i%width) := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    rw [readDigits, Nat.add_comm, ← pow_mul, Nat.testBit_two_pow_mul_add
      _ (by simpa only [← pow_mul] using readDigits_bound _ digit h n)]
    by_cases hs : i < width*n
    · rw [ite_eq_left hs, ih hs]
    · rw [ite_eq_right hs]
      have lo : n * width ≤ i := by rwa [Nat.mul_comm, ← Nat.not_lt]
      have top : i < (n+1)*width := by rwa [Nat.mul_comm]
      have ed : i / width = n := Nat.div_eq_of_lt_le lo top
      have em := Nat.mod_add_div i width
      rw [ed] at em
      rw [ed]
      rw [Nat.mul_comm width n] at em ⊢
      congr 1
      omega

private theorem read_bit_value (n i : Nat) :
    (n.testBit i).toNat = unsignedDigit n 2 i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold unsignedDigit
  have h : n / 2^i % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases e : n / 2^i % 2 = 1
  · simp [e]
  · have e0 : n / 2^i % 2 = 0 := by omega
    simp [e0]

theorem byte_bits_value (bytes : Array U8 52#usize) :
    (∑ i ∈ Finset.range 416, (byteBit bytes i).toNat * 2^i) =
      readDigits 256 (fun i => bytes.val[i]!.val) 52 := by
  let n := readDigits 256 (fun i => bytes.val[i]!.val) 52
  have h (i : Nat) : bytes.val[i]!.val < 256 := bytes.val[i]!.bv.isLt
  have total : n < 2^416 := by
    change n < 256^52
    exact readDigits_bound _ _ h 52
  have eq : (∑ i ∈ Finset.range 416, (byteBit bytes i).toNat * 2^i) =
      ∑ i ∈ Finset.range 416, unsignedDigit n 2 i * 2^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← read_bit_value]
    have e := readDigits_bit 8 (by decide) (fun i => bytes.val[i]!.val) h 52 i hi
    change n.testBit i = byteBit bytes i at e
    rw [e]
  rw [eq]
  have e := unsignedDigit_sum n 2 416 (by decide)
  rw [Nat.mod_eq_of_lt total] at e
  exact_mod_cast e

theorem block_sum {α : Type*} [AddCommMonoid α] (f : Nat → α) (width count : Nat) :
    (∑ i ∈ Finset.range (width*count), f i) =
      ∑ j ∈ Finset.range count, ∑ r ∈ Finset.range width, f (width*j+r) := by
  have split (start len : Nat) :
      (∑ i ∈ Finset.range (start+len), f i) =
        (∑ i ∈ Finset.range start, f i) +
          ∑ r ∈ Finset.range len, f (start+r) := by
    induction len with
    | zero => simp
    | succ n ih =>
      simp only [Nat.add_succ, Finset.sum_range_succ, ih, _root_.add_assoc]
  induction count with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, split, ih, Finset.sum_range_succ]


/-! ### Checked extraction of a scalar window across word boundaries -/

open FieldProofs (index_ok next_index sub_ok)
open Aeneas.Std.Result

private theorem scalar_digits (s : scalar.Scalar) :
    ScalarProofs.toNatRust s = readDigits (2^64) (ScalarProofs.digit s) 7 := rfl

private theorem bit_of_scalar (s : scalar.Scalar) (i : Nat) (h : i < 448) :
    (ScalarProofs.toNatRust s).testBit i =
      (ScalarProofs.digit s (i/64)).testBit (i%64) := by
  rw [scalar_digits]
  exact readDigits_bit 64 (by decide) _ (fun j => s.val[j]!.bv.isLt) 7 i h

private theorem low_mask (x m : U64) (width : Nat) (hm : m.val = 2^width-1) :
    (x &&& m).val = x.val % 2^width := by
  change x.val &&& m.val = _
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem window_value (s : scalar.Scalar) (bit width word shift : Nat)
    (wordEq : word = bit/64) (shiftEq : shift = bit%64)
    (bitBound : bit < 448) (widthBound : width ≤ 8)
    (v : Nat)
    (hv : v = (ScalarProofs.digit s word >>> shift) |||
      (if 64 < shift+width ∧ word+1 < 7 then
        (ScalarProofs.digit s (word+1) <<< (64-shift)) % 2^64 else 0)) :
    v % 2^width = ScalarProofs.toNatRust s / 2^bit % 2^width := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < width
  · simp only [h, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    rw [hv, Nat.testBit_or, Nat.testBit_shiftRight]
    by_cases ilow : shift+i < 64
    · have eqbit : (i+bit)/64 = word := by omega
      have eqshift : (i+bit)%64 = shift+i := by omega
      have bit_lt : i+bit < 448 := by omega
      rw [bit_of_scalar s _ bit_lt, eqbit, eqshift]
      have zero : (if 64 < shift+width ∧ word+1 < 7 then
          (ScalarProofs.digit s (word+1) <<< (64-shift)) % 2^64 else 0).testBit i = false := by
        by_cases hw : 64 < shift+width ∧ word+1 < 7
        · have hi : ¬ 64-shift ≤ i := by omega
          rw [ite_eq_left hw, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
          simp only [hi, decide_false, Bool.false_and, Bool.and_false]
        · simp [hw]
      rw [zero, Bool.or_false]
    · have zero : (ScalarProofs.digit s word).testBit (shift+i) = false :=
        Nat.testBit_lt_two_pow
          ((s.val[word]!.bv.isLt : ScalarProofs.digit s word < 2^64).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [zero, Bool.false_or]
      by_cases hasNext : word+1 < 7
      · have cross : 64 < shift+width := by omega
        have bit_lt : i+bit < 448 := by omega
        have i_lt : i < 64 := by omega
        have ish : 64-shift ≤ i := by omega
        have eqbit : (i+bit)/64 = word+1 := by omega
        have eqshift : (i+bit)%64 = i-(64-shift) := by omega
        rw [bit_of_scalar s _ bit_lt, eqbit, eqshift, ite_eq_left ⟨cross,hasNext⟩]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        simp only [i_lt, ish, decide_true, Bool.true_and]
      · rw [ite_eq_right (fun h => hasNext h.2)]
        have sn := readDigits_bound (2^64) (ScalarProofs.digit s)
          (fun j => s.val[j]!.bv.isLt) 7
        have bt : 448 ≤ i+bit := by omega
        have small : ScalarProofs.toNatRust s < 2^(i+bit) := by
          rw [scalar_digits]
          exact sn.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) bt)
        rw [Nat.testBit_lt_two_pow small, Nat.zero_testBit]
  · simp [h]

theorem unsigned_window_spec (s : scalar.Scalar) (bit width : Usize)
    (hb : bit.val < 448) (hw : 0 < width.val) (hcap : width.val ≤ 8) :
    ∃ out, edwards.unsigned_window s bit width = Result.ok out ∧
      out.val = ScalarProofs.toNatRust s / 2^bit.val % 2^width.val := by
  obtain ⟨word, ew, nw, _⟩ := ScalarProofs.spec_exists
    (Usize.ShiftRight_IScalar_spec bit 6#i32 (by decide) (by
      have h := System.Platform.le_numBits
      change 6 < (System.Platform.numBits : Int)
      omega))
  rw [Nat.shiftRight_eq_div_pow] at nw
  change word.val = bit.val / 64 at nw
  let shift := bit &&& 63#usize
  have ns : shift.val = bit.val % 64 := by
    change bit.val &&& 63 = _
    exact Nat.and_two_pow_sub_one_eq_mod bit.val 6
  have rwBound : word.val < (7#usize).val := by change word.val < 7; omega
  have rsBound : shift.val < 64 := by omega
  obtain ⟨lo, elo, nlo, _⟩ :=
    ScalarProofs.spec_exists (U64.ShiftRight_spec s[word.val]! shift rsBound)
  let sum := Usize.ofNat (shift.val+width.val) (by change _ ≤ 4294967295; omega)
  have nsum : sum.val = shift.val+width.val := rfl
  have esum : shift + width = Result.ok sum := next_index _ _ _
  let next := Usize.ofNat (word.val+1) (by change _ ≤ 4294967295; omega)
  have nnext : next.val = word.val+1 := rfl
  have enext : word + 1#usize = Result.ok next := next_index _ _ _
  let ex := (if sum > 64#usize then
    (do
      let j ← word + 1#usize
      if j < Slice.len s.to_slice then
        let x ← Array.index_usize s j
        let k ← 64#usize - shift
        let y ← x <<< k
        Result.ok (lo ||| y)
      else Result.ok lo)
    else Result.ok lo)
  obtain ⟨v, ev, nv⟩ : ∃ v, ex = Result.ok v ∧
      v.val = (ScalarProofs.digit s word.val >>> shift.val) |||
        (if 64 < shift.val+width.val ∧ word.val+1 < 7 then
          (ScalarProofs.digit s (word.val+1) <<< (64-shift.val)) % 2^64 else 0) := by
    by_cases cross : sum > 64#usize
    · by_cases has : next < Slice.len s.to_slice
      · have nh : next.val < (7#usize).val := by
          change next.val < (Slice.len s.to_slice).val at has
          simpa using has
        let k := Usize.ofNatCore (64-shift.val)
          (Nat.lt_of_le_of_lt (Nat.sub_le ..) (64#usize).bv.isLt)
        have ek : 64#usize - shift = Result.ok k := sub_ok _ _ (by change shift.val ≤ 64; omega)
        have nk : k.val = 64-shift.val := rfl
        have kBound : k.val < 64 := by change 64 < sum.val at cross; omega
        obtain ⟨v, ev, nv, _⟩ := ScalarProofs.spec_exists
          (U64.ShiftLeft_spec s[next.val]! k kBound)
        refine ⟨lo ||| v, ?_, ?_⟩
        · simp only [ex, cross, ite_true, enext, bind_ok, has, index_ok s next nh, ek, ev]
        · change lo.val ||| v.val = _
          rw [nlo, nv, nk]
          have hcross : 64 < shift.val+width.val := cross
          have hnext : word.val+1 < 7 := nh
          simp only [ite_eq_left (show 64 < shift.val+width.val ∧ word.val+1 < 7
            from ⟨hcross,hnext⟩), nnext, ScalarProofs.digit, Array.getElem!_Nat_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
      · have nh : ¬ word.val+1 < 7 := by
          intro hh
          apply has
          change next.val < (Slice.len s.to_slice).val
          simp [nnext, hh]
        refine ⟨lo, by simp only [ex, cross, ite_true, enext, bind_ok, has, ite_false], ?_⟩
        simp only [ite_eq_right (not_and_of_not_right _ nh), Nat.or_zero, nlo,
          ScalarProofs.digit, Array.getElem!_Nat_eq]
    · have nh : ¬ 64 < shift.val+width.val := cross
      refine ⟨lo, by simp only [ex, cross, ite_false], ?_⟩
      simp only [ite_eq_right (not_and_of_not_left _ nh), Nat.or_zero, nlo,
        ScalarProofs.digit, Array.getElem!_Nat_eq]
  obtain ⟨power, ePower, nPower, _⟩ := ScalarProofs.spec_exists
    (U64.ShiftLeft_spec 1#u64 width (by omega))
  have nPower' : power.val = 2^width.val := by
    have small : 2^width.val < U64.size := by
      exact (Nat.pow_le_pow_right (by decide) hcap).trans_lt (by simp [U64.size, U64.numBits, UScalarTy.U64_numBits_eq])
    simpa only [show (1#u64).val = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt small] using nPower
  have check : 1 ≤ power.val := by rw [nPower']; exact Nat.two_pow_pos _
  let mask := UScalar.ofNatCore (ty := .U64) (power.val-1)
    (Nat.lt_of_le_of_lt (Nat.sub_le ..) power.bv.isLt)
  have emask : power - 1#u64 = Result.ok mask := sub_ok _ _ check
  let selected := v &&& mask
  have ns' : selected.val = ScalarProofs.toNatRust s / 2^bit.val % 2^width.val :=
    (low_mask v mask width.val (by change power.val-1 = _; rw [nPower'])).trans
      (window_value s bit.val width.val word.val shift.val nw ns hb hcap v.val nv)
  have safe : selected.val ≤ UScalar.max .U8 := by
    rw [ns']
    have : 2^width.val ≤ 2^8 := Nat.pow_le_pow_right (by decide) hcap
    have := Nat.mod_lt (ScalarProofs.toNatRust s / 2^bit.val) (Nat.two_pow_pos width.val)
    rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
    omega
  refine ⟨UScalar.cast .U8 selected, ?_, ?_⟩
  · simp only [edwards.unsigned_window, ew, lift, bind_ok, index_ok s word rwBound]
    change (do
      let lo' ← s[word.val]! >>> shift
      let sum' ← shift + width
      let v ← (if sum' > 64#usize then
        (do let j ← word + 1#usize
            if j < Slice.len s.to_slice then
              let x ← Array.index_usize s j
              let k ← 64#usize - shift
              let y ← x <<< k
              ok (lo' ||| y)
            else ok lo')
        else ok lo')
      let power ← 1#u64 <<< width
      let mask ← power - 1#u64
      ok (UScalar.cast .U8 (v &&& mask))) = _
    rw [elo, bind_tc_ok, esum, bind_tc_ok]
    change (do
      let v ← ex
      let power ← 1#u64 <<< width
      let mask ← power - 1#u64
      Result.ok (UScalar.cast .U8 (v &&& mask))) = _
    simp only [ev, ePower, emask, bind_tc_ok, selected]
  · have castEq := UScalar.cast_inBounds_spec .U8 selected safe
    have castEq' : (UScalar.cast .U8 selected).val = selected.val := by
      simpa only [lift, WP.spec_ok] using castEq
    exact castEq'.trans ns'


/-! ### Signed binary recoding -/

def digitValue (digits : Array I8 415#usize) : Int :=
  ∑ i ∈ Finset.range 415, digits[i]!.val * (2 : Int)^i

def digitBound (width : Nat) (d : I8) : Prop :=
  d.val = 0 ∨ (d.val.natAbs % 2 = 1 ∧ d.val.natAbs < 2^(width-1))

private def pending (n bit carry : Nat) : Int :=
  ((n / 2^bit : Nat) + carry : Nat)

private theorem pending_step_even (n bit width carry : Nat)
    (hw : 1 ≤ width) (hc : carry ≤ 1)
    (he : (n/2^bit % 2^width + carry) % 2 = 0) :
    pending n bit carry = 2 * pending n (bit+1) carry := by
  have eq : 2^width = 2 * 2^(width-1) := by
    conv_lhs => rw [show width = (width-1)+1 by omega, pow_succ, mul_comm]
  rw [Nat.add_mod, eq, Nat.mod_mul_right_mod, Nat.mod_eq_of_lt (by omega : carry < 2)] at he
  have h := Nat.mod_add_div (n/2^bit) 2
  have hnext : n / 2^(bit+1) = n/2^bit/2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  unfold pending
  rw [hnext]
  omega

private theorem pending_step_odd (n bit width carry : Nat) (digit : Int) (next : Nat)
    (hd : digit = (n/2^bit % 2^width + carry : Nat) - (2^width : Nat) * (next : Int)) :
    pending n bit carry = digit + 2^width * pending n (bit+width) next := by
  unfold pending
  rw [hd, pow_add, ← Nat.div_div_eq_div_mul]
  have h := Nat.mod_add_div (n/2^bit) (2^width)
  have hc : ((n/2^bit % 2^width : Nat) : Int) + (2^width : Int) * (n/2^bit/2^width : Nat) =
      (n/2^bit : Nat) := by exact_mod_cast h
  push_cast
  linarith

private theorem window_parity (w : U16) : (w &&& 1#u16).val = w.val % 2 := by
  change w.val &&& 1 = _
  exact Nat.and_one_is_mod _

private theorem wnaf_odd_step (window : U16) (width : Usize)
    (hw : 4 ≤ width.val) (hcap : width.val ≤ 8)
    (bound : window.val ≤ 2^width.val) (odd : window.val % 2 = 1) :
    ∃ half : Usize, ∃ carry : U16, ∃ shifted raw : I16, ∃ digit : I8,
      width - 1#usize = Result.ok half ∧ window >>> half = Result.ok carry ∧
      (UScalar.hcast .I16 carry) <<< width = Result.ok shifted ∧
      (UScalar.hcast .I16 window) - shifted = Result.ok raw ∧
      IScalar.cast .I8 raw = digit ∧
      carry.val = window.val / 2^(width.val-1) ∧ carry.val ≤ 1 ∧
      digit.val = (window.val : Int) - ((2^width.val : Nat) : Int) * (carry.val : Int) ∧
      digit.val.natAbs % 2 = 1 ∧ digit.val.natAbs < 2^(width.val-1) := by
  let half := Usize.ofNatCore (width.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) width.bv.isLt)
  have nh : half.val = width.val-1 := rfl
  have eh : width - 1#usize = Result.ok half := sub_ok _ _ (by change 1 ≤ width.val; omega)
  obtain ⟨carry, ec, nc, _⟩ := ScalarProofs.spec_exists
    (U16.ShiftRight_spec window half (by omega))
  rw [Nat.shiftRight_eq_div_pow, nh] at nc
  have wc : width.val = 4 ∨ width.val = 5 ∨ width.val = 6 ∨ width.val = 7 ∨ width.val = 8 := by omega
  have strict : window.val < 2^width.val := by
    rcases wc with e | e | e | e | e <;> simp only [e, Nat.reducePow] at bound ⊢ <;> omega
  have hc : carry.val ≤ 1 := by
    rcases wc with e | e | e | e | e <;> simp only [e, Nat.reduceSub, Nat.reducePow] at strict nc <;> omega
  have castW : (UScalar.hcast .I16 window).val = (window.val : Int) := by
    have h : window.val ≤ IScalar.max .I16 := by
      have : 2^width.val ≤ 256 := Nat.pow_le_pow_right (by decide) hcap
      rw [IScalar.max_IScalarTy_I16_eq, I16.max_eq]
      omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I16 window h
  have castC : (UScalar.hcast .I16 carry).val = (carry.val : Int) := by
    have h : carry.val ≤ IScalar.max .I16 := by rw [IScalar.max_IScalarTy_I16_eq, I16.max_eq]; omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I16 carry h
  obtain ⟨shifted, es, ns, _⟩ := ScalarProofs.spec_exists
    (I16.ShiftLeft_spec (UScalar.hcast .I16 carry) width (by omega))
  have ns' : shifted.val = ((2^width.val : Nat) : Int) * (carry.val : Int) := by
    rw [ns, castC, Int.shiftLeft_eq]
    have small : carry.val = 0 ∨ carry.val = 1 := by omega
    rcases small with cv|cv <;> rcases wc with e|e|e|e|e <;>
      simp only [cv, e, show I16.size = 65536 by simp [I16.size, I16.numBits]] <;> decide
  have lo : IScalar.min .I16 ≤ (UScalar.hcast .I16 window).val - shifted.val := by
    rw [castW, ns']
    rw [IScalar.min_IScalarTy_I16_eq, I16.min_eq]
    rcases wc with e | e | e | e | e <;> simp only [e, Nat.reducePow, Nat.cast_ofNat] <;> omega
  have hi : (UScalar.hcast .I16 window).val - shifted.val ≤ IScalar.max .I16 := by
    rw [castW, ns']
    rw [IScalar.max_IScalarTy_I16_eq, I16.max_eq]
    rcases wc with e | e | e | e | e <;> simp only [e, Nat.reducePow, Nat.cast_ofNat] at strict ⊢ <;> omega
  obtain ⟨d, ed, nd⟩ := ScalarProofs.spec_exists (IScalar.sub_spec lo hi)
  rw [castW, ns'] at nd
  have narrow : IScalar.min .I8 ≤ d.val ∧ d.val ≤ IScalar.max .I8 := by
    rw [IScalar.min_IScalarTy_I8_eq, I8.min_eq, IScalar.max_IScalarTy_I8_eq, I8.max_eq, nd]
    rcases wc with e | e | e | e | e <;>
      simp only [e, Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat] at strict nc ⊢ <;> omega
  have cast := IScalar.cast_inBounds_spec .I8 d narrow
  simp only [WP.spec_ok, lift] at cast
  refine ⟨half, carry, shifted, d, IScalar.cast .I8 d, eh, ec, es, ed, rfl, nc, hc,
    cast.trans nd, ?_, ?_⟩
  all_goals rw [cast]
  all_goals
    rcases wc with e | e | e | e | e <;>
      simp only [e, Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat] at strict nc nd ⊢ <;> omega

private theorem digits_write (digits : Array I8 415#usize) (bit : Usize) (d : I8)
    (hb : bit.val < 415) (hz : digits[bit.val]!.val = 0) :
    digitValue (digits.set bit d) = digitValue digits + d.val * (2 : Int)^bit.val := by
  unfold digitValue
  have member : bit.val ∈ Finset.range 415 := Finset.mem_range.mpr hb
  have weight :
      (∑ i ∈ Finset.range 415, if bit.val = i then d.val * (2 : Int)^i else 0) =
        d.val * (2 : Int)^bit.val := by simp only [Finset.sum_ite_eq, member, ite_true]
  rw [← weight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases eq : bit.val = i
  · subst i
    rw [FieldProofs.read_set _ _ _ _ rfl hb, hz, ite_eq_left rfl, zero_mul, zero_add]
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq, ite_eq_right eq, add_zero]

private theorem wnaf_loop_spec (s : scalar.Scalar) (hs : ScalarProofs.toNatRust s < 2^414)
    (width : Usize) (hw : 4 ≤ width.val) (hcap : width.val ≤ 8)
    (digits : Array I8 415#usize) (len : Usize) (carry : U16) (bit : Usize)
    (hbits : len.val ≤ bit.val ∧ len.val ≤ 415)
    (hc : carry.val ≤ 1) (hStop : 415 ≤ bit.val → carry.val = 0)
    (hzero : ∀ i, len.val ≤ i → i < 415 → digits[i]!.val = 0)
    (hvalid : ∀ i < 415, digitBound width.val digits[i]!)
    (leading : carry.val = 0 → 0 < len.val → 0 < digits[len.val-1]!.val)
    (value : digitValue digits + 2^bit.val * pending (ScalarProofs.toNatRust s) bit.val carry.val =
      ScalarProofs.toNatRust s) :
    ∃ out outLen, edwards.wnaf_loop s width digits len carry bit = Result.ok (out,outLen) ∧
      outLen.val ≤ 415 ∧ digitValue out = ScalarProofs.toNatRust s ∧
      (∀ i < 415, digitBound width.val out[i]!) ∧
      (∀ i, outLen.val ≤ i → i < 415 → out[i]!.val = 0) ∧
      (0 < outLen.val → 0 < out[outLen.val-1]!.val) := by
  have wnafSize : edwards.WNAF_BITS = Result.ok 415#usize := by
    rw [edwards.WNAF_BITS.eq_def, edwards.SCALAR_BITS.eq_def]
    exact next_index 414#usize 1#usize (by decide)
  let n := ScalarProofs.toNatRust s
  change digitValue digits + 2^bit.val * pending n bit.val carry.val = n at value
  by_cases h : bit.val < 415
  · obtain ⟨u, eu, nu⟩ := unsigned_window_spec s bit width (by omega) (by omega) hcap
    have uBound : u.val < 2^width.val := by rw [nu]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have modBound : 2^width.val ≤ 256 := Nat.pow_le_pow_right (by decide) hcap
    let window := UScalar.ofNatCore (ty := .U16) (u.val+carry.val) (by change _ < 65536; omega)
    have nwin : window.val = u.val+carry.val := rfl
    let widened := core.convert.num.FromU16U8.from u
    have nwiden : widened.val = u.val := core.convert.num.FromU16U8.from_val_eq _
    have ewin : widened + carry = Result.ok window :=
      FieldProofs.add_ok _ _ (by rw [nwiden]; exact window.bv.isLt)
    let b := Usize.ofNat (bit.val+1) (by change _ ≤ 4294967295; omega)
    have nb : b.val = bit.val+1 := rfl
    have eb : bit + 1#usize = Result.ok b := next_index _ _ _
    by_cases even : (window &&& 1#u16) = 0#u16
    · have even' : window.val % 2 = 0 := by rw [← window_parity, even]; rfl
      have next : pending n bit.val carry.val = 2 * pending n b.val carry.val := by
        rw [nb]
        apply pending_step_even _ _ width.val carry.val (by omega) hc
        rw [← nu, ← nwin, even']
      have stop : 415 ≤ b.val → carry.val = 0 := by
        intro hh
        have last : bit.val = 414 := by omega
        have top : u.val = 0 := by rw [nu, last, Nat.div_eq_of_lt hs, Nat.zero_mod]
        rw [nwin, top, Nat.zero_add, Nat.mod_eq_of_lt (by omega : carry.val < 2)] at even'
        exact even'
      have state : digitValue digits + 2^b.val * pending n b.val carry.val = n := by
        rw [nb, pow_succ]
        rw [next] at value
        simpa only [nb, mul_assoc] using value
      obtain ⟨o,l,e,hl,ev,hv,hz,hl'⟩ := wnaf_loop_spec s hs width hw hcap digits len carry b
        ⟨by omega, hbits.2⟩ hc stop hzero hvalid leading state
      refine ⟨o,l,?_,hl,ev,hv,hz,hl'⟩
      unfold edwards.wnaf_loop at e ⊢
      apply FieldProofs.loop_next (y := (digits,len,carry,b)) _ e
      simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show bit < 415#usize from h, ite_true,
        eu, ← show widened = core.convert.num.FromU16U8.from u from rfl, ewin, lift, even, eb]
    · have odd : window.val % 2 = 1 := by
        have hh : (window &&& 1#u16).val ≠ 0 := fun e => even (UScalar.eq_of_val_eq e)
        rw [window_parity] at hh
        omega
      obtain ⟨half, carry', shifted, raw, d, eh, ec, es, ed, cast, nc, cBound, nd, dOdd, dBound⟩ :=
        wnaf_odd_step window width hw hcap (by omega) odd
      let j := Usize.ofNat (bit.val+width.val) (by change _ ≤ 4294967295; omega)
      have nj : j.val = bit.val+width.val := rfl
      have ej : bit + width = Result.ok j := next_index _ _ _
      let out := digits.set bit d
      have hv : digitValue out = digitValue digits + d.val*2^bit.val :=
        digits_write digits bit d h (hzero _ hbits.1 h)
      have stop : 415 ≤ j.val → carry'.val = 0 := by
        intro hj
        have top : 414 ≤ bit.val+(width.val-1) := by omega
        have small : n < 2^(bit.val+(width.val-1)) :=
          hs.trans_le (Nat.pow_le_pow_right (by decide) top)
        rw [pow_add, Nat.mul_comm] at small
        have uSmall : u.val < 2^(width.val-1) := by
          rw [nu]
          exact (Nat.mod_le ..).trans_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr small)
        have eq : window.val < 2^(width.val-1) := by
          have wc : width.val = 4 ∨ width.val = 5 ∨ width.val = 6 ∨ width.val = 7 ∨ width.val = 8 := by omega
          rcases wc with e | e | e | e | e <;> simp only [e, Nat.reduceSub, Nat.reducePow] at uSmall ⊢ <;> omega
        exact nc.trans (Nat.div_eq_of_lt eq)
      have state : digitValue out + 2^j.val * pending n j.val carry'.val = n := by
        have step := pending_step_odd n bit.val width.val carry.val d.val carry'.val
          (by rw [nd, nwin, nu])
        rw [hv, nj, pow_add]
        rw [step] at value
        simpa only [mul_add, mul_assoc, _root_.add_assoc, mul_comm (2^bit.val : Int) d.val] using value
      have ze (i : Nat) (hi : b.val ≤ i) (hh : i < 415) : out[i]!.val = 0 := by
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        exact hzero i (by omega) hh
      have val' (i : Nat) (hi : i < 415) : digitBound width.val out[i]! := by
        by_cases same : bit.val = i
        · rw [FieldProofs.read_set digits bit d i same hi]
          exact Or.inr ⟨dOdd,dBound⟩
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
          exact hvalid i hi
      have lead' (zero : carry'.val = 0) (_ : 0 < b.val) : 0 < out[b.val-1]!.val := by
        have inRange : b.val-1 < (415#usize).val := by change b.val-1 < 415; omega
        rw [FieldProofs.read_set digits bit d (b.val-1) (by omega) inRange,
          nd, zero, Nat.cast_zero, mul_zero, sub_zero]
        omega
      obtain ⟨o,l,e,hl,ev,v,z,hl'⟩ := wnaf_loop_spec s hs width hw hcap out b carry' j
        ⟨by omega, by omega⟩ cBound stop ze val' lead' state
      refine ⟨o,l,?_,hl,ev,v,z,hl'⟩
      unfold edwards.wnaf_loop at e ⊢
      apply FieldProofs.loop_next (y := (out,b,carry',j)) _ e
      simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show bit < 415#usize from h, ite_true,
        eu, ← show widened = core.convert.num.FromU16U8.from u from rfl, ewin, lift, even, ite_false, eh, ec, es, ed, cast, FieldProofs.update_ok digits bit d h, eb, ej, out]
  · have stop := hStop (by omega)
    have zeroTail : n / 2^bit.val = 0 :=
      Nat.div_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have equal : digitValue digits = n := by simpa only [pending, stop, zeroTail, Nat.zero_add,
      Nat.cast_zero, mul_zero, add_zero] using value
    refine ⟨digits,len,?_,hbits.2,equal,hvalid,hzero,leading stop⟩
    unfold edwards.wnaf_loop
    apply FieldProofs.loop_last
    simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show ¬ bit < 415#usize from h, ite_false]
termination_by 415-bit.val
decreasing_by
  · change 415-(bit.val+1) < 415-bit.val
    omega
  · change 415-(bit.val+width.val) < 415-bit.val
    omega

theorem wnaf_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s)
    (width : Usize) (hw : 4 ≤ width.val) (hcap : width.val ≤ 8) :
    ∃ digits len, edwards.wnaf s width = Result.ok (digits,len) ∧
      len.val ≤ 415 ∧ digitValue digits = ScalarProofs.toNatRust s ∧
      (∀ i < 415, digitBound width.val digits[i]!) ∧
      (∀ i, len.val ≤ i → i < 415 → digits[i]!.val = 0) ∧
      (0 < len.val → 0 < digits[len.val-1]!.val) := by
  let digits := Array.repeat 415#usize 0#i8
  have hz (i : Nat) (hi : i < 415) : digits[i]!.val = 0 := by
    rw [FieldProofs.read_repeat _ _ hi]
    rfl
  have all_zero : digitValue digits = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hz i (Finset.mem_range.mp hi), zero_mul]
  have bound := Nat.lt_trans hs (by decide : Solidus416Math.n < 2^414)
  simpa only [edwards.wnaf, digits] using
    wnaf_loop_spec s bound width hw hcap digits 0#usize 0#u16 0#usize (by decide)
      (by decide) (fun _ => rfl) (fun i _ hi => hz i hi) (fun i hi => Or.inl (hz i hi))
      (fun _ h => (Nat.not_lt_zero _ h).elim)
      (by rw [all_zero]; simp [pending])


/-- The order-chain accumulator starts at one copy of the input point. -/
def evalOrderChain : Int :=
  edwards.ORDER_CHAIN.val.foldl
    (fun acc (doublings, digit) => acc * 2 ^ doublings.val + digit.val)
    1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem evalOrderChain_eq : evalOrderChain = (Solidus416Math.n : Int) := by
  unfold evalOrderChain
  rw [edwards.ORDER_CHAIN.eq_def]
  decide +kernel

def OddTable (P : Point) (hp : OnCurveRust P) {N : Usize} (odd : Array Point N)
    (count : Nat) : Prop :=
  ∀ i < count, ∃ h : OnCurveRust odd[i]!, rustClass odd[i]! h = (2*i+1) • rustClass P hp

theorem OddTable.projEq {P : Point} {hP : OnCurveRust P} {N : Usize}
    {table : Array Point N} {count : Nat} (h : OddTable P hP table count) {i : Nat}
    (hi : i < count) :
    OnCurveRust table[i]! ∧ ProjEq (toModelPoint table[i]!) (scalarAction (2*i+1) (toModelPoint P)) := by
  obtain ⟨hv, eq⟩ := h i hi
  exact ⟨hv, pointClass_eq.mp (eq.trans (pointClass_scalarAction (2*i+1) hP.2).symm)⟩

private theorem odd_multiples_loop_spec (P D : Point) (hp : OnCurveRust P) (hd : OnCurveRust D)
    (ed : rustClass D hd = (2 : Nat) • rustClass P hp)
    {N : Usize} (odd : Array Point N) (i : Usize) (hi : 1 ≤ i.val) (hin : i.val ≤ N.val)
    (hodd : OddTable P hp odd i.val) :
    ∃ out, edwards.EdwardsPoint.odd_multiples_loop D odd i = ok out ∧
      OddTable P hp out N.val := by
  by_cases h : i.val < N.val
  · let k := Usize.ofNatCore (i.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hk : k.val = i.val - 1 := rfl
    have ek : i - 1#usize = ok k := sub_ok _ _ hi
    obtain ⟨hK, lK⟩ := hodd k.val (by omega)
    obtain ⟨A, ea, ha, la⟩ := rust_edwards_add_onCurve odd[k.val]! D hK hd
    let j := Usize.ofNatCore (i.val + 1)
      (Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ N.val) N.bv.isLt)
    have hj : j.val = i.val + 1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    let odd' := odd.set i A
    have hodd' : OddTable P hp odd' j.val := by
      intro t ht
      by_cases eq : i.val = t
      · rw [read_set odd i A t eq (by omega)]
        refine ⟨ha, ?_⟩
        have classA : rustClass A ha = rustClass odd[k.val]! hK + rustClass D hd := by
          exact (pointClass_eq.mpr la).trans (pointClass_add hK.2 hd.2)
        rw [classA, lK, ed, ← add_nsmul]
        congr 1
        omega
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
        exact hodd t (by omega)
    obtain ⟨out, eout, hout⟩ := odd_multiples_loop_spec P D hp hd ed odd' j
      (by omega) (by omega) hodd'
    refine ⟨out, ?_, hout⟩
    unfold edwards.EdwardsPoint.odd_multiples_loop at eout ⊢
    apply loop_next (y := (odd', j)) _ eout
    simp only [edwards.EdwardsPoint.odd_multiples_loop.body, show i < N from h, ite_true,
      ek, bind_ok, index_ok odd k (by omega), ea, update_ok odd i A h, ej, odd']
  · have ei : i.val = N.val := by omega
    exact ⟨odd, by
      unfold edwards.EdwardsPoint.odd_multiples_loop
      apply loop_last
      simp only [edwards.EdwardsPoint.odd_multiples_loop.body, show ¬ i < N from h, ite_false],
      ei ▸ hodd⟩
termination_by N.val - i.val
decreasing_by change N.val-(i.val+1) < N.val-i.val; omega

theorem odd_multiples_spec (P : Point) (hp : OnCurveRust P)
    (N : Usize) (hn : 1 ≤ N.val) :
    ∃ odd, edwards.EdwardsPoint.odd_multiples N P = ok odd ∧ OddTable P hp odd N.val := by
  obtain ⟨D, eD, hD, lD⟩ := rust_edwards_double_onCurve P hp
  have ed : rustClass D hD = (2 : Nat) • rustClass P hp := by
    simpa only [rustClass, lD] using pointClass_double hp.2
  obtain ⟨odd, eo, ho⟩ := odd_multiples_loop_spec P D hp hD ed
    (Array.repeat N P) 1#usize (by decide) hn (by
      intro i hi
      have e : i = 0 := by change i < 1 at hi; omega
      subst i
      rw [read_repeat P 0 (by omega)]
      exact ⟨hp, (one_nsmul _).symm⟩)
  exact ⟨odd, by simp only [edwards.EdwardsPoint.odd_multiples, eD, bind_ok, eo], ho⟩

theorem odd_index_spec (digit : I8) (hd : digit.val.natAbs < 128) :
    ∃ idx, edwards.odd_index digit = ok idx ∧ idx.val = digit.val.natAbs / 2 := by
  have habs :
      ∃ x : I8, (if digit < 0#i8 then -. digit else ok digit) = ok x ∧
        x.val = (digit.val.natAbs : Int) := by
    by_cases h : digit < 0#i8
    · have hn : digit ≠ IScalar.min .I8 := by
        intro e
        rw [IScalar.min_IScalarTy_I8_eq, I8.min_eq] at e
        omega
      obtain ⟨x, ex, nx⟩ := ScalarProofs.spec_exists (IScalar.neg_step digit hn)
      exact ⟨x, by simpa only [h, ite_true, HNeg.hNeg] using ex, by
        change digit.val < 0 at h
        omega⟩
    · refine ⟨digit, by simp only [h, ite_false], ?_⟩
      change ¬ digit.val < 0 at h
      omega
  obtain ⟨x, ex, hx⟩ := habs
  let a := IScalar.hcast .U8 x
  have na : (a.val : Int) = x.val := by
    have bound : 0 ≤ x.val ∧ x.val ≤ UScalar.max .U8 := by
      rw [hx]
      rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
      omega
    simpa only [WP.spec_ok, lift, a] using IScalar.hcast_inBounds_spec .U8 x bound
  obtain ⟨b, eb, nb, _⟩ := ScalarProofs.spec_exists
    (U8.ShiftRight_IScalar_spec a 1#i32 (by decide) (by decide))
  refine ⟨core.convert.num.FromUsizeU8.from b, ?_, ?_⟩
  · simp only [edwards.odd_index, ex, bind_ok, lift, ← show a = IScalar.hcast .U8 x from rfl, eb]
  · rw [core.convert.num.FromUsizeU8.from_val_eq, nb, Nat.shiftRight_eq_div_pow]
    change a.val / 2 = digit.val.natAbs / 2
    congr 1
    omega

theorem add_signed_spec (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Point N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hd : digit.val.natAbs < 32) (hr : digit.val.natAbs / 2 < N.val)
    (parity : digit.val.natAbs % 2 = 1) :
    ∃ R, edwards.EdwardsPoint.add_signed A odd.to_slice digit = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha + digit.val • rustClass P hp := by
  obtain ⟨idx, ei, ni⟩ := odd_index_spec digit (by omega)
  have hi : idx.val < N.val := ni ▸ hr
  obtain ⟨hK, lK⟩ := ho idx.val hi
  have er : Slice.index_usize odd.to_slice idx = ok odd[idx.val]! := by
    have ib : idx.val < odd.to_slice.val.length := by simpa using hi
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem ib,
      Array.getElem!_Nat_eq, ← Array.val_to_slice, getElem!_pos odd.to_slice.val idx.val ib]
  have coeff : 2 * idx.val + 1 = digit.val.natAbs := by omega
  rw [coeff] at lK
  by_cases hn : digit < 0#i8
  · obtain ⟨R, eR, hR, lR⟩ := rust_edwards_sub_onCurve A odd[idx.val]! ha hK
    refine ⟨R, by simp only [edwards.EdwardsPoint.add_signed, ei, er, hn, ite_true, eR, bind_ok],
      hR, ?_⟩
    change digit.val < 0 at hn
    have sign : - (digit.val.natAbs : Int) = digit.val := by omega
    rw [show rustClass R hR = rustClass A ha + -rustClass odd[idx.val]! hK from
      ((pointClass_eq (hp := hR.2) (hq := add_complete ha.2 (neg_onCurve hK.2))).mpr lR).trans
        ((pointClass_add ha.2 (Solidus416Math.Edwards.neg_onCurve hK.2)).trans (by rw [pointClass_neg hK.2])),
      lK, ← natCast_zsmul, ← neg_zsmul, sign]
  · obtain ⟨R, eR, hR, lR⟩ := rust_edwards_add_onCurve A odd[idx.val]! ha hK
    refine ⟨R, by simp only [edwards.EdwardsPoint.add_signed, ei, er, hn, ite_false, eR, bind_ok],
      hR, ?_⟩
    change ¬ digit.val < 0 at hn
    have sign : (digit.val.natAbs : Int) = digit.val := by omega
    rw [show rustClass R hR = rustClass A ha + rustClass odd[idx.val]! hK from
      ((pointClass_eq (hp := hR.2) (hq := add_complete ha.2 hK.2)).mpr lR).trans (pointClass_add ha.2 hK.2),
      lK, ← natCast_zsmul, sign]

abbrev projectiveClass (P : Projective) (hP : OnCurveProjective P) : EdwardsGroup :=
  pointClass (projectiveModel P) hP.2

theorem projective_double_class (P : Projective) (hp : OnCurveProjective P) :
    ∃ R, edwards.ProjectivePoint.double P = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = (2 : Int) • projectiveClass P hp := by
  obtain ⟨R, eR, hR, lR⟩ := rust_projective_double P hp
  refine ⟨R, eR, hR, ?_⟩
  have eq := (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_double hp.2)
  change _ = ((2 : Nat) : Int) • _
  rw [natCast_zsmul]
  exact eq

theorem projective_double_to_extended_class (P : Projective) (hp : OnCurveProjective P) :
    ∃ R, edwards.ProjectivePoint.double_to_extended P = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (2 : Int) • projectiveClass P hp := by
  obtain ⟨R, eR, hR, lR⟩ := rust_projective_double_to_extended P hp
  refine ⟨R, eR, hR, ?_⟩
  have eq := (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_double hp.2)
  change _ = ((2 : Nat) : Int) • _
  rw [natCast_zsmul]
  exact eq

private theorem projective_doublings (A : Projective) (ha : OnCurveProjective A)
    (n i : Usize) (hi : i.val ≤ n.val) :
    ∃ R, edwards.ProjectivePoint.double_n_to_extended_loop n A i = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = (2^(n.val-i.val) : Int) • projectiveClass A ha := by
  by_cases h : i.val < n.val
  · obtain ⟨D, eD, hD, lD⟩ := projective_double_class A ha
    let j := Usize.ofNatCore (i.val+1)
      (Nat.lt_of_le_of_lt (by omega : i.val+1 ≤ n.val) n.bv.isLt)
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    have jv : j.val = i.val+1 := rfl
    obtain ⟨R, eR, hR, lR⟩ := projective_doublings D hD n j (by omega)
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.ProjectivePoint.double_n_to_extended_loop at eR ⊢
      apply loop_next (y := (D,j)) _ eR
      simp only [edwards.ProjectivePoint.double_n_to_extended_loop.body, show i < n from h,
        ite_true, eD, ej, bind_ok]
    · rw [lR, lD, smul_smul, ← pow_succ, show n.val-j.val+1 = n.val-i.val by omega]
  · refine ⟨A, ?_, ha, by rw [show n.val-i.val = 0 by omega, pow_zero, one_zsmul]⟩
    unfold edwards.ProjectivePoint.double_n_to_extended_loop
    apply loop_last
    simp only [edwards.ProjectivePoint.double_n_to_extended_loop.body, show ¬ i < n from h, ite_false]
termination_by n.val - i.val
decreasing_by change n.val - (i.val + 1) < n.val - i.val; omega

theorem rust_projective_double_n_to_extended (A : Projective) (ha : OnCurveProjective A)
    (n : Usize) (hn : 0 < n.val) :
    ∃ R, edwards.ProjectivePoint.double_n_to_extended A n = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (2^n.val : Int) • projectiveClass A ha := by
  obtain ⟨D, eD, hD, lD⟩ := projective_doublings A ha n 1#usize (by change 1 ≤ n.val; omega)
  obtain ⟨R, eR, hR, lR⟩ := projective_double_to_extended_class D hD
  refine ⟨R, by simp only [edwards.ProjectivePoint.double_n_to_extended, eD, eR, bind_ok], hR, ?_⟩
  rw [lR, lD, smul_smul, mul_comm, ← pow_succ, show n.val-(1#usize).val+1 = n.val by
    change n.val-1+1 = n.val
    omega]

theorem add_to_projective_class (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.add_to_projective P Q = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = rustClass P hp + rustClass Q hq := by
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_add_to_projective P Q hp hq
  exact ⟨R, eR, hR, (pointClass_eq.mpr lR).trans (pointClass_add hp.2 hq.2)⟩

theorem add_signed_to_projective_class (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Point N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hd : digit.val.natAbs < 128) (hr : digit.val.natAbs / 2 < N.val)
    (parity : digit.val.natAbs % 2 = 1) :
    ∃ R, edwards.EdwardsPoint.add_signed_to_projective A odd.to_slice digit = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = rustClass A ha + digit.val • rustClass P hp := by
  obtain ⟨idx, ei, ni⟩ := odd_index_spec digit hd
  have hi : idx.val < N.val := ni ▸ hr
  obtain ⟨hK, lK⟩ := ho idx.val hi
  have er : Slice.index_usize odd.to_slice idx = ok odd[idx.val]! := by
    have ib : idx.val < odd.to_slice.val.length := by simpa using hi
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem ib,
      Array.getElem!_Nat_eq, ← Array.val_to_slice, getElem!_pos odd.to_slice.val idx.val ib]
  rw [show 2 * idx.val + 1 = digit.val.natAbs by omega] at lK
  by_cases hn : digit < 0#i8
  · obtain ⟨T, eT, hT, lT⟩ := rust_edwards_neg_ref_onCurve odd[idx.val]! hK
    obtain ⟨R, eR, hR, lR⟩ := add_to_projective_class A T ha hT
    have hneg := (pointClass_eq_of_eq lT hT.2 _).trans (pointClass_neg hK.2)
    change rustClass T hT = -rustClass odd[idx.val]! hK at hneg
    refine ⟨R, by simp only [edwards.EdwardsPoint.add_signed_to_projective, ei, er, hn,
      ite_true, eT, eR, bind_ok], hR, ?_⟩
    change digit.val < 0 at hn
    rw [lR, hneg, lK, ← natCast_zsmul, ← neg_zsmul, show -(digit.val.natAbs : Int) = digit.val by omega]
  · obtain ⟨R, eR, hR, lR⟩ := add_to_projective_class A odd[idx.val]! ha hK
    refine ⟨R, by simp only [edwards.EdwardsPoint.add_signed_to_projective, ei, er, hn,
      ite_false, eR, bind_ok], hR, ?_⟩
    change ¬ digit.val < 0 at hn
    rw [lR, lK, ← natCast_zsmul, show (digit.val.natAbs : Int) = digit.val by omega]

private def orderPrefix (i : Nat) : Int :=
  (edwards.ORDER_CHAIN.val.take i).foldl
    (fun acc (doublings, digit) => acc * 2 ^ doublings.val + digit.val) 1

private theorem orderPrefix_succ (i : Nat) (hi : i < 36) :
    orderPrefix (i+1) = orderPrefix i * 2 ^ edwards.ORDER_CHAIN[i]!.1.val +
      edwards.ORDER_CHAIN[i]!.2.val := by
  unfold orderPrefix
  have h : i < edwards.ORDER_CHAIN.val.length := by simpa using hi
  rw [List.take_succ_eq_append_getElem h, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [Array.getElem!_Nat_eq, getElem!_pos edwards.ORDER_CHAIN.val i h]

private theorem order_digit_valid (i : Fin 36) :
    let d := edwards.ORDER_CHAIN[i.val]!.2.val.natAbs
    0 < edwards.ORDER_CHAIN[i.val]!.1.val ∧ d < 16 ∧ d % 2 = 1 := by
  revert i
  rw [edwards.ORDER_CHAIN.eq_def]
  decide +kernel

private theorem order_loop_spec (A : Projective) (P : Point) (ha : OnCurveProjective A) (hp : OnCurveRust P)
    (odd : Array Point 8#usize) (ho : OddTable P hp odd 8)
    (i : Usize) (hi : i.val ≤ 36) (hA : projectiveClass A ha = orderPrefix i.val • rustClass P hp) :
    ∃ R, edwards.EdwardsPoint.is_torsion_free_loop odd A i = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = evalOrderChain • rustClass P hp := by
  by_cases h : i.val < 36
  · let e := edwards.ORDER_CHAIN[i.val]!
    have checked := order_digit_valid ⟨i.val, h⟩
    change 0 < e.1.val ∧ e.2.val.natAbs < 16 ∧ e.2.val.natAbs % 2 = 1 at checked
    obtain ⟨positive, bound, oddDigit⟩ := checked
    obtain ⟨D, eD, hD, lD⟩ := rust_projective_double_n_to_extended A ha
      (core.convert.num.FromUsizeU8.from e.1) (by simpa only [core.convert.num.FromUsizeU8.from_val_eq])
    obtain ⟨S, eS, hS, lS⟩ := add_signed_to_projective_class D P hD hp odd ho e.2
      (by omega)
      (by change e.2.val.natAbs / 2 < 8; omega) oddDigit
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := next_index _ _ _
    have hs : projectiveClass S hS = orderPrefix j.val • rustClass P hp := by
      rw [lS, lD, core.convert.num.FromUsizeU8.from_val_eq, hA, nj, orderPrefix_succ _ h, smul_smul, ← add_zsmul]
      change (_ + e.2.val) • rustClass P hp = (orderPrefix i.val * 2^e.1.val + e.2.val) • rustClass P hp
      rw [mul_comm (2^e.1.val : Int)]
    obtain ⟨R, eR, hR, lR⟩ := order_loop_spec S P hS hp odd ho j (by omega) hs
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.EdwardsPoint.is_torsion_free_loop at eR ⊢
    apply loop_next (y := (S,j)) _ eR
    have inside : i < Slice.len edwards.ORDER_CHAIN.to_slice := by
      change i.val < (Slice.len edwards.ORDER_CHAIN.to_slice).val
      simpa using h
    simp +zetaHave only [edwards.EdwardsPoint.is_torsion_free_loop.body, lift, bind_ok, inside, ite_true,
      index_ok edwards.ORDER_CHAIN i h, ← show e = edwards.ORDER_CHAIN[i.val]! from rfl, ej]
    change (do
      let D ← edwards.ProjectivePoint.double_n_to_extended A (core.convert.num.FromUsizeU8.from e.1)
      let R ← D.add_signed_to_projective odd.to_slice e.2
      ok (cont (R,j))) = _
    simp only [eD, eS, bind_tc_ok]
  · have eq : i.val = 36 := by omega
    refine ⟨A, ?_, ha, ?_⟩
    · unfold edwards.EdwardsPoint.is_torsion_free_loop
      apply loop_last
      have outside : ¬ i < Slice.len edwards.ORDER_CHAIN.to_slice := by
        change ¬ i.val < (Slice.len edwards.ORDER_CHAIN.to_slice).val
        simpa using h
      simp only [edwards.EdwardsPoint.is_torsion_free_loop.body, lift, bind_ok, outside, ite_false]
    · rw [hA, eq, orderPrefix, evalOrderChain, List.take_of_length_le (by simp)]
termination_by 36 - i.val
decreasing_by change 36 - (i.val + 1) < 36 - i.val; omega

theorem rust_edwards_is_torsion_free_spec (P : Point) (hp : OnCurveRust P) :
    ∃ c, edwards.EdwardsPoint.is_torsion_free P = ok c ∧
      (c = 1#u8 ↔ ProjEq (scalarAction Solidus416Math.n (toModelPoint P)) identity) ∧
      (c = 0#u8 ∨ c = 1#u8) := by
  obtain ⟨odd, eo, ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
  obtain ⟨R, eR, hR, lR⟩ := order_loop_spec (project P) P (project_onCurve P hp) hp odd ho 0#usize
    (by decide) (by change rustClass P hp = (1 : Int) • rustClass P hp; rw [one_zsmul])
  have same : ProjEq (projectiveModel R) identity ↔
      toField R.x = 0 ∧ toField R.y = toField R.z := by
    simp only [ProjEq, projectiveModel, identity, mul_one, zero_mul, one_mul]
  have he := choice_and_prop (toField R.x = 0) (toField R.y = toField R.z)
  have relation : ProjEq (projectiveModel R) Solidus416Math.Edwards.identity ↔
      ProjEq (scalarAction Solidus416Math.n (toModelPoint P)) Solidus416Math.Edwards.identity := by
    rw [← pointClass_eq (hp := hR.2) (hq := Solidus416Math.Edwards.identity_onCurve),
      ← pointClass_eq (hp := Solidus416Math.Edwards.scalarAction_onCurve Solidus416Math.n hp.2)
        (hq := Solidus416Math.Edwards.identity_onCurve), pointClass_scalarAction Solidus416Math.n hp.2]
    change (projectiveClass R hR = _) ↔ _
    rw [lR, evalOrderChain_eq, natCast_zsmul]
  refine ⟨if ProjEq (projectiveModel R) Solidus416Math.Edwards.identity then 1#u8 else 0#u8,
    by
      simp only [edwards.EdwardsPoint.is_torsion_free, eo, rust_edwards_projective, eR, bind_ok,
        rust_ct_eq_spec R.x FieldElement.ZERO hR.1.1 rust_zero_valid, rust_zero_field,
        rust_ct_eq_spec R.y R.z hR.1.2.1 hR.1.2.2,
        subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand, he, same],
    ?_, ?_⟩
  · by_cases hp : ProjEq (projectiveModel R) Solidus416Math.Edwards.identity
    · simp [hp, relation.mp hp]
    · simp [hp, mt relation.mpr hp]
  · split <;> simp


/-! ### Signed additions and binary Horner evaluation -/

theorem pointClass_rust_double (P D : Point) (hp : OnCurveRust P) (hd : OnCurveRust D)
    (e : toModelPoint D = Solidus416Math.Edwards.double (toModelPoint P)) :
    rustClass D hd = (2 : Int) • rustClass P hp := by
  change rustClass D hd = ((2 : Nat) : Int) • rustClass P hp
  rw [natCast_zsmul]
  simpa only [rustClass, e] using pointClass_double hp.2

theorem signed_or_zero (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Point N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hbound : digit.val = 0 ∨ digit.val.natAbs % 2 = 1 ∧ digit.val.natAbs < 2*N.val)
    (hn : N.val ≤ 16) :
    ∃ R, (if digit != 0#i8 then edwards.EdwardsPoint.add_signed A odd.to_slice digit else ok A) = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha + digit.val • rustClass P hp := by
  rcases hbound with zero | ⟨oddDigit,bound⟩
  · have h : digit = 0#i8 := IScalar.eq_of_val_eq zero
    refine ⟨A, by simp [h], ha, ?_⟩
    rw [zero, zero_zsmul, add_zero]
  · obtain ⟨R, eR, hR, lR⟩ := add_signed_spec A P ha hp odd ho digit (by omega) (by omega) oddDigit
    have nz : digit ≠ 0#i8 := by
      intro e
      rw [e] at oddDigit
      exact (by decide : ¬ (0#i8).val.natAbs % 2 = 1) oddDigit
    exact ⟨R, by simpa only [ite_eq_left (bne_iff_ne.mpr nz)] using eR, hR, lR⟩

def suffixValue (digits : Array I8 415#usize) (bit : Nat) : Int :=
  ∑ i ∈ (Finset.range 415).filter (bit ≤ ·), digits[i]!.val * (2 : Int)^(i-bit)

theorem suffix_zero (digits : Array I8 415#usize) (bit len : Nat) (hb : len ≤ bit)
    (hz : ∀ i, len ≤ i → i < 415 → digits[i]!.val = 0) :
    suffixValue digits bit = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  rw [hz i (hb.trans hi.2) hi.1, zero_mul]

theorem suffix_step (digits : Array I8 415#usize) (bit : Nat) (hb : bit < 415) :
    suffixValue digits bit = 2*suffixValue digits (bit+1) + digits[bit]!.val := by
  have parts : (Finset.range 415).filter (bit ≤ ·) =
      insert bit ((Finset.range 415).filter (bit+1 ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : bit ∉ (Finset.range 415).filter (bit+1 ≤ ·) := by simp
  simp only [suffixValue, parts, Finset.sum_insert fresh, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  rw [_root_.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [show i-bit = i-(bit+1)+1 by omega, pow_succ]
  ac_rfl

theorem suffix_at_zero (digits : Array I8 415#usize) :
    suffixValue digits 0 = digitValue digits := by
  simp [suffixValue, digitValue]

private theorem single_scalar_loop (P : Point) (hp : OnCurveRust P) (digits : Array I8 415#usize)
    (valid : ∀ i < 415, digitBound 5 digits[i]!) (odd : Array Point 8#usize)
    (hOdd : OddTable P hp odd 8) (acc : Projective) (ha : OnCurveProjective acc)
    (bit : Usize) (hb : 1 ≤ bit.val ∧ bit.val < 415)
    (hAcc : projectiveClass acc ha = suffixValue digits bit.val • rustClass P hp) :
    ∃ R, edwards.EdwardsPoint.vartime_mul_scalar_loop digits bit odd acc = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = suffixValue digits 1 • rustClass P hp := by
  by_cases more : 1 < bit.val
  · let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 415 := by omega
    have jb₁ : j.val+1 = bit.val := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ hb.1
    let d := digits[j.val]!
    have next : ∃ S, (if d = 0#i8 then edwards.ProjectivePoint.double acc else do
        let D ← edwards.ProjectivePoint.double_to_extended acc
        edwards.EdwardsPoint.add_signed_to_projective D odd.to_slice d) = ok S ∧
        ∃ hS : OnCurveProjective S,
          projectiveClass S hS = (2 : Int) • projectiveClass acc ha + d.val • rustClass P hp := by
      by_cases zero : d = 0#i8
      · obtain ⟨S, eS, hS, lS⟩ := projective_double_class acc ha
        exact ⟨S, by rw [ite_eq_left zero]; exact eS, hS, by simp only [zero, show (0#i8).val = 0 from rfl,
          zero_zsmul, add_zero, lS]⟩
      · have nonzero : d.val ≠ 0 := fun h => zero (IScalar.eq_of_val_eq h)
        obtain ⟨parity, bound⟩ := (valid _ jb).resolve_left nonzero
        change d.val.natAbs < 16 at bound
        obtain ⟨D, eD, hD, lD⟩ := projective_double_to_extended_class acc ha
        obtain ⟨S, eS, hS, lS⟩ := add_signed_to_projective_class D P hD hp odd hOdd d
          (by omega) (by change d.val.natAbs / 2 < 8; omega) parity
        exact ⟨S, by simp only [zero, ite_false, eD, eS, bind_ok], hS, lS.trans (by rw [lD])⟩
    obtain ⟨S, eS, hS, lS⟩ := next
    have step : projectiveClass S hS = suffixValue digits j.val • rustClass P hp := by
      rw [lS, hAcc, suffix_step _ _ jb, jb₁, smul_smul, add_zsmul]
    obtain ⟨R, eR, hR, lR⟩ := single_scalar_loop P hp digits valid odd hOdd S hS j (by omega) step
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.EdwardsPoint.vartime_mul_scalar_loop at eR ⊢
    apply loop_next (y := (j,S)) _ eR
    simp only [edwards.EdwardsPoint.vartime_mul_scalar_loop.body, show 1#usize < bit from more,
      ite_true, ej, index_ok digits j jb, bind_ok]
    by_cases zero : d = 0#i8
    · simp only [zero, ite_true] at eS
      simp only [← show d = digits[j.val]! from rfl, zero, ite_true, eS, bind_ok]
    · simp only [zero, ite_false] at eS
      simp only [← show d = digits[j.val]! from rfl, zero, ite_false, lift, bind_ok]
      have e := congrArg (fun out => out >>= fun S' => ok (cont (j,S') :
          ControlFlow (Usize × Projective) Projective)) eS
      simpa only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok] using e
  · refine ⟨acc, ?_, ha, ?_⟩
    · unfold edwards.EdwardsPoint.vartime_mul_scalar_loop
      apply loop_last
      simp only [edwards.EdwardsPoint.vartime_mul_scalar_loop.body, show ¬ 1#usize < bit from more, ite_false]
    · rwa [show bit.val = 1 by omega] at hAcc
termination_by bit.val
decreasing_by change bit.val-1 < bit.val; omega

private theorem vartime_mul_scalar_class (P : Point) (s : scalar.Scalar)
    (hp : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.vartime_mul_scalar P s = ok R ∧
      ∃ hR : OnCurveRust R,
        rustClass R hR = ScalarProofs.toNatRust s • rustClass P hp := by
  obtain ⟨digits,bit,eW,hb,nW,valid,tail,leading⟩ := wnaf_spec s hs 5#usize (by decide) (by decide)
  by_cases zero : bit = 0#usize
  · subst bit
    obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
    have nz : ScalarProofs.toNatRust s = 0 := by
      have := suffix_zero digits 0 0 (by omega) tail
      rw [suffix_at_zero, nW] at this
      omega
    refine ⟨I, ?_, hI, by simp [rustClass, lI, pointClass_identity, nz]⟩
    simp +zetaHave only [edwards.EdwardsPoint.vartime_mul_scalar, eW, bind_ok]
    exact eI
  · have nonzero : 0 < bit.val := by
      have nn : bit.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      omega
    let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 415 := by omega
    have jb₁ : j.val+1 = bit.val := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    let d := digits[j.val]!
    have positive : 0 < d.val := leading nonzero
    obtain ⟨parity,bound⟩ := (valid j.val jb).resolve_left (by change d.val ≠ 0; omega)
    change d.val.natAbs < 16 at bound
    change d.val.natAbs % 2 = 1 at parity
    obtain ⟨idx,ei,ni⟩ := odd_index_spec d (by omega)
    have hi : idx.val < 8 := by omega
    obtain ⟨odd,eo,ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
    obtain ⟨hA,lA⟩ := ho idx.val hi
    have coeff : (2*idx.val+1 : Nat) = d.val.natAbs := by omega
    have asInt : (d.val.natAbs : Int) = d.val := by omega
    have init : rustClass odd[idx.val]! hA = suffixValue digits j.val • rustClass P hp := by
      rw [suffix_step digits j.val jb, jb₁, suffix_zero _ _ _ le_rfl tail, mul_zero, zero_add,
        lA, coeff, ← natCast_zsmul, asInt]
    have beginCall :
        edwards.EdwardsPoint.vartime_mul_scalar P s = (do
          if j = 0#usize then ok odd[idx.val]! else
            let A ← edwards.EdwardsPoint.vartime_mul_scalar_loop digits j odd (project odd[idx.val]!)
            let D ← edwards.ProjectivePoint.double_to_extended A
            let d ← Array.index_usize digits 0#usize
            if d = 0#i8 then ok D else edwards.EdwardsPoint.add_signed D odd.to_slice d) := by
      simp only [edwards.EdwardsPoint.vartime_mul_scalar, eW, bind_ok]
      change (if bit = 0#usize then _ else _) = _
      simp only [zero, ite_false, eo, ej, index_ok digits j jb, ← show d = digits[j.val]! from rfl,
        ei, index_ok odd idx hi, rust_edwards_projective, lift, bind_ok]
    by_cases zj : j = 0#usize
    · refine ⟨_, by rw [beginCall, ite_eq_left zj], hA, ?_⟩
      rw [zj, show (0#usize).val = 0 from rfl, suffix_at_zero, nW, natCast_zsmul] at init
      exact init
    · have jpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => zj (UScalar.eq_of_val_eq e))
      obtain ⟨A, eA, ha, la⟩ := single_scalar_loop P hp digits valid odd ho
        (project odd[idx.val]!) (project_onCurve _ hA) j ⟨jpos, jb⟩ init
      obtain ⟨D, eD, hd, ld⟩ := projective_double_to_extended_class A ha
      obtain ⟨R, eR, hr, lr⟩ := signed_or_zero D P hd hp odd ho digits[0]!
        (valid 0 (by decide)) (by decide)
      refine ⟨R, ?_, hr, ?_⟩
      · simp only [beginCall, zj, ite_false, eA, eD, bind_ok, index_ok digits 0#usize (by decide)]
        rw [show (0#usize).val = 0 from rfl]
        by_cases dz : digits[0]! = 0#i8
        · simpa only [dz, ite_true, show ((0#i8 : I8) != 0#i8) = false from rfl,
            Bool.false_eq_true, ite_false] using eR
        · simpa only [dz, ite_false, ite_eq_left (bne_iff_ne.mpr dz)] using eR
      · rw [lr, ld, la, smul_smul, ← add_zsmul, ← suffix_step digits 0 (by decide : 0 < 415),
          suffix_at_zero, nW, natCast_zsmul]


theorem rust_edwards_vartime_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hp : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.vartime_mul_scalar P s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨R, e, h, c⟩ := vartime_mul_scalar_class P s hp hs
  exact ⟨R, e, h, pointClass_eq.mp (c.trans (pointClass_scalarAction _ hp.2).symm)⟩

/-! ### Constant-time radix-32 scalar multiplication -/

theorem byte_testBit (bytes : Array U8 52#usize) (i : Nat) (hi : i < 416) :
    (ScalarCompleteProofs.bytesToNat bytes).testBit i =
      (bytes[i/8]!.val).testBit (i%8) := by
  have bridge (k : Nat) :
      ScalarCompleteProofs.digits 256 (ScalarCompleteProofs.byte bytes) k =
        readDigits 256 (ScalarCompleteProofs.byte bytes) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [ScalarCompleteProofs.digits, readDigits, ih]
  simp only [ScalarCompleteProofs.bytesToNat, bridge]
  simp only [Array.getElem!_Nat_eq, UScalar.val,
    show (52#usize).bv.toNat = 52 from rfl]
  simpa only [UScalar.val, show (2:Nat)^8 = 256 from rfl] using
    readDigits_bit 8 (by decide) (ScalarCompleteProofs.byte bytes) (fun k => bytes.val[k]!.bv.isLt) 52 i hi

private theorem byteWindowValue (bytes : Array U8 52#usize) (bit : Nat) (hb : bit + 6 ≤ 416)
    (lo hi : Nat) (hlo : lo = bytes[bit/8]!.val >>> (bit%8))
    (hhi : hi = if 2 < bit%8 then bytes[bit/8+1]!.val <<< (8-bit%8) else 0) :
    (lo ||| hi) % 64 = ScalarCompleteProofs.bytesToNat bytes / 2^bit % 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((lo ||| hi) % 2^6).testBit i =
    (ScalarCompleteProofs.bytesToNat bytes / 2^bit % 2^6).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < 6
  · simp only [h, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    rw [hlo, hhi, Nat.testBit_or, Nat.testBit_shiftRight]
    rw [byte_testBit bytes (i+bit) (by omega)]
    by_cases ilow : bit%8+i < 8
    · rw [show (i+bit)/8 = bit/8 by omega, show (i+bit)%8 = bit%8+i by omega]
      have zero : (if 2 < bit%8 then bytes[bit/8+1]!.val <<< (8-bit%8) else 0).testBit i = false := by
        split
        · rw [Nat.testBit_shiftLeft]
          simp only [show ¬ 8-bit%8 ≤ i by omega, decide_false, Bool.false_and]
        · exact Nat.zero_testBit _
      rw [zero, Bool.or_false]
    · rw [show (i+bit)/8 = bit/8+1 by omega, show (i+bit)%8 = i-(8-bit%8) by omega]
      have z : (bytes[bit/8]!.val).testBit (bit%8+i) = false :=
        Nat.testBit_lt_two_pow ((bytes[bit/8]!.bv.isLt : bytes[bit/8]!.val < 2^8).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [z, Bool.false_or, ite_eq_left (by omega : 2 < bit%8), Nat.testBit_shiftLeft]
      simp only [show 8-bit%8 ≤ i by omega, decide_true, Bool.true_and]
  · simp [h]

private theorem readSignedWindow (bytes : Array U8 52#usize) (w : Usize) (hw : w.val < 83) :
    ∃ bits : U8, (do
        let bit ← 5#usize * w
        let byte ← bit >>> 3#i32
        let shift := bit &&& 7#usize
        let low ← Array.index_usize bytes byte
        let lo ← core.convert.num.FromU16U8.from low >>> shift
        let both ← if shift > 2#usize then do
          let j ← byte + 1#usize
          let high ← Array.index_usize bytes j
          let s ← 8#usize - shift
          let hi ← core.convert.num.FromU16U8.from high <<< s
          ok (lo ||| hi)
        else ok lo
        ok (UScalar.cast .U8 both)) = ok bits ∧
      bits.val % 64 = ScalarCompleteProofs.bytesToNat bytes / 2^(5*w.val) % 64 := by
  obtain ⟨bit, ebit, nbit⟩ := ScalarProofs.spec_exists
    (Usize.mul_spec (x := 5#usize) (y := w) (by
      change 5*w.val ≤ Usize.max
      have bound : 416 ≤ Usize.max := by scalar_tac
      omega))
  have nb : bit.val = 5*w.val := nbit
  obtain ⟨j, ej, nj, _⟩ := ScalarProofs.spec_exists (Usize.ShiftRight_IScalar_spec bit 3#i32
    (by decide) (by have h := System.Platform.le_numBits; change 3 < (System.Platform.numBits : Int); omega))
  have jv : j.val = bit.val/8 := nj.trans (Nat.shiftRight_eq_div_pow ..)
  have jb : j.val < (52#usize).val := by change j.val < 52; omega
  let shift := bit &&& 7#usize
  have sv : shift.val = bit.val%8 := Nat.and_two_pow_sub_one_eq_mod bit.val 3
  obtain ⟨lo, elo, nlo, _⟩ := ScalarProofs.spec_exists
    (U16.ShiftRight_spec (core.convert.num.FromU16U8.from bytes[j.val]!) shift (by omega))
  have low : lo.val = bytes[bit.val/8]!.val >>> (bit.val%8) := by
    simpa only [jv, sv, core.convert.num.FromU16U8.from_val_eq] using nlo
  obtain ⟨both, eBoth, nBoth⟩ : ∃ both, (if shift > 2#usize then do
      let k ← j + 1#usize
      let high ← Array.index_usize bytes k
      let s ← 8#usize - shift
      let hi ← core.convert.num.FromU16U8.from high <<< s
      ok (lo ||| hi)
    else ok lo) = ok both ∧ both.val = lo.val |||
      (if 2 < bit.val%8 then bytes[bit.val/8+1]!.val <<< (8-bit.val%8) else 0) := by
    by_cases cross : 2 < bit.val%8
    · have hcross : 2#usize < shift := by change 2 < shift.val; omega
      let k := Usize.ofNat (j.val+1) (by change _ ≤ 4294967295; omega)
      have kv : k.val = j.val+1 := rfl
      have kb : k.val < (52#usize).val := by change k.val < 52; omega
      have ek : j + 1#usize = ok k := next_index _ _ _
      let sh := Usize.ofNatCore (8-shift.val) (Nat.lt_of_le_of_lt (Nat.sub_le ..) (8#usize).bv.isLt)
      have shv : sh.val = 8-shift.val := rfl
      have esh : 8#usize - shift = ok sh := sub_ok _ _ (by change shift.val ≤ 8; omega)
      obtain ⟨hi, ehi, nhi, _⟩ := ScalarProofs.spec_exists
        (U16.ShiftLeft_spec (core.convert.num.FromU16U8.from bytes[k.val]!) sh (by omega))
      have hiBound : bytes[k.val]!.val <<< sh.val < 2^16 := by
        rw [Nat.shiftLeft_eq]
        have shiftBound : 2^sh.val ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
        have byteBound : bytes[k.val]!.val < 2^8 := bytes[k.val]!.bv.isLt
        exact (Nat.mul_lt_mul_of_pos_right byteBound (Nat.two_pow_pos _)).trans_le
          (Nat.mul_le_mul_left _ shiftBound)
      refine ⟨lo ||| hi, by simp only [hcross, ite_true, ek, index_ok bytes k kb, esh, ehi, bind_ok], ?_⟩
      change lo.val ||| hi.val = _
      rw [nhi, core.convert.num.FromU16U8.from_val_eq, show U16.size = 2^16 by simp [U16.size, U16.numBits],
        Nat.mod_eq_of_lt hiBound, ite_eq_left cross, kv, jv, shv, sv]
    · have hcross : ¬ 2#usize < shift := by change ¬ 2 < shift.val; omega
      exact ⟨lo, ite_eq_right hcross, by rw [ite_eq_right cross, Nat.or_zero]⟩
  refine ⟨UScalar.cast .U8 both, ?_, ?_⟩
  · simp only [ebit, ej, index_ok bytes j jb, bind_ok, ← show shift = bit &&& 7#usize from rfl,
      elo, eBoth]
  · rw [UScalar.cast_val_eq, show (2 ^ UScalarTy.U8.numBits : Nat) = 256 from rfl,
      Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256), nBoth, ← nb]
    exact byteWindowValue bytes bit.val (by omega) lo.val _ low rfl

private theorem nextWindowBit (bits : U8) (w : Usize) (n : Nat)
    (h : bits.val % 64 = n / 2^(5*w.val) % 64) :
    ∃ b, bits >>> 5#i32 = ok b ∧
      (let top := UScalar.cast_fromBool .U8 (w = 82#usize)
       ((b &&& 1#u8) ||| top).val) = if w.val = 82 then 1 else n / 32^(w.val+1) % 2 := by
  obtain ⟨b, eb, nb, _⟩ := ScalarProofs.spec_exists
    (U8.ShiftRight_IScalar_spec bits 5#i32 (by decide) (by decide))
  refine ⟨b, eb, ?_⟩
  have bitVal : (b &&& 1#u8).val = n / 32^(w.val+1) % 2 := by
    change b.val &&& 1 = _
    rw [Nat.and_one_is_mod, nb, Nat.shiftRight_eq_div_pow]
    rw [show (32 : Nat)^(w.val+1) = 2^(5*w.val)*2^5 by
      rw [pow_succ, pow_mul]; rfl, ← Nat.div_div_eq_div_mul]
    change bits.val / 32 % 2 = n / 2^(5*w.val) / 32 % 2
    omega
  by_cases top : w.val = 82
  · have eq : w = 82#usize := UScalar.eq_of_val_eq top
    simp only [eq, decide_true]
    change b.val &&& 1 ||| 1 = 1
    rw [Nat.and_one_is_mod]
    have hb : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
    rcases hb with e | e <;> rw [e] <;> rfl
  · have ne : w ≠ 82#usize := fun e => top (congrArg UScalar.val e)
    rw [ite_eq_right top]
    change ((b &&& 1#u8) ||| UScalar.cast_fromBool .U8 (decide (w = 82#usize))).val = _
    rw [decide_eq_false ne]
    change (b.val &&& 1 ||| 0) = _
    exact (Nat.or_zero _).trans bitVal

private theorem select_odd_loop (P : Point) (hP : OnCurveRust P)
    (odd : Array Point 16#usize) (ho : OddTable P hP odd 16) (mag : U8)
    (hm : mag.val / 2 < 16) (A : Point) (hA : OnCurveRust A)
    (i : Usize) (hi : i.val ≤ 16) (selected : mag.val / 2 < i.val → A = odd[mag.val/2]!) :
    edwards.EdwardsPoint.select_signed_window_loop odd mag A i =
      ok odd[mag.val/2]! := by
  by_cases h : i.val < 16
  · obtain ⟨j, ej, nj, _⟩ := ScalarProofs.spec_exists
      (U8.ShiftRight_IScalar_spec mag 1#i32 (by decide) (by decide))
    have jm : j.val = mag.val / 2 := nj.trans (Nat.shiftRight_eq_div_pow ..)
    let k := UScalar.cast .U8 i
    have kv : k.val = i.val := by
      change (UScalar.cast .U8 i).val = _
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change i.val < 256; omega)
    let c := if j = k then 1#u8 else 0#u8
    obtain ⟨hQ, _⟩ := ho i.val h
    obtain ⟨R, eR, hR, z, o⟩ := rust_edwards_conditional_select_onCurve A odd[i.val]! c hA hQ
      (by unfold c; split <;> simp)
    let i' := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have step : i + 1#usize = ok i' := next_index _ _ _
    have next : mag.val/2 < i'.val → R = odd[mag.val/2]! := by
      intro hl
      by_cases eq : j = k
      · have ni : mag.val / 2 = i.val := by rw [← jm, eq, kv]
        rw [o (by simp [c, eq]), ni]
      · have ni : mag.val / 2 ≠ i.val := by
          intro he
          exact eq (UScalar.eq_of_val_eq (jm.trans (he.trans kv.symm)))
        rw [z (by simp [c, eq]), selected (by change mag.val/2 < i.val+1 at hl; omega)]
    have tail := select_odd_loop P hP odd ho mag hm R hR i' (by change i.val+1 ≤ 16; omega) next
    unfold edwards.EdwardsPoint.select_signed_window_loop at tail ⊢
    apply loop_next (y := (R, i')) _ tail
    simp only [edwards.EdwardsPoint.select_signed_window_loop.body, show i < 16#usize from h,
      ite_true,
      index_ok odd i h, ej, lift, bind_ok, step,
      U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]
    change (do
      let r ← edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select A odd[i.val]! c
      ok (cont (r, i'))) = _
    rw [eR, bind_tc_ok]
  · have eq := selected (by omega)
    rw [← eq]
    unfold edwards.EdwardsPoint.select_signed_window_loop
    apply loop_last
    simp only [edwards.EdwardsPoint.select_signed_window_loop.body, show ¬ i < 16#usize from h, ite_false]
termination_by 16-i.val
decreasing_by change 16-(i.val+1) < 16-i.val; omega

private def encodedRadixDigit (b : U8) (s : U8) : U8 :=
  core.num.U8.wrapping_sub (b ||| 1#u8) (UScalar.mk ((s ^^^ 1#u8).bv <<< (5 : Nat)))

def signedRadixDigit (x : Nat) (s : Nat) : Int := (x : Int) + (1 - (x%2 : Nat) : Int) - 32*(1 - (s : Int))

private def digitSign (d : U8) : U8 := UScalar.mk (d.bv >>> (7 : Nat))
private def digitMagnitude (d : U8) : U8 :=
  core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 (digitSign d)) (digitSign d)

private theorem signed_radix8 (b s : U8) (hb : b.val < 32) (hs : s.val < 2) :
    (s ^^^ 1#u8) <<< 5#i32 = ok (UScalar.mk ((s ^^^ 1#u8).bv <<< (5 : Nat))) ∧
    (encodedRadixDigit b s >>> 7#i32) = ok (digitSign (encodedRadixDigit b s)) ∧
    (encodedRadixDigit b 1#u8 = b ||| 1#u8) ∧
    let d := encodedRadixDigit b s
    let m := digitMagnitude d
    let c := digitSign d
    m.val < 32 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
      (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = signedRadixDigit b.val s.val := by
  refine ⟨rfl, rfl, ?_⟩
  let nibble (i : Fin 32) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 32 < 256))
  let bit (i : Fin 2) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 2 < 256))
  have certificate : ∀ (i : Fin 32) (j : Fin 2),
      let b := nibble i
      let s := bit j
      (encodedRadixDigit b 1#u8 = b ||| 1#u8) ∧
      let d := encodedRadixDigit b s
      let m := digitMagnitude d
      let c := digitSign d
      m.val < 32 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
        (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = signedRadixDigit b.val s.val := by
    decide +kernel
  have be : nibble ⟨b.val,hb⟩ = b := UScalar.eq_of_val_eq rfl
  have se : bit ⟨s.val,hs⟩ = s := UScalar.eq_of_val_eq rfl
  simpa only [be, se] using certificate ⟨b.val,hb⟩ ⟨s.val,hs⟩


private theorem choice_from_bit (s : U8) (h : s = 0#u8 ∨ s = 1#u8) :
    subtle.Choice.Insts.CoreConvertFromU8.from s = ok s := by
  rcases h with rfl | rfl <;> rfl

theorem rust_select_signed_window (P : Point) (hp : OnCurveRust P)
    (odd : Array Point 16#usize) (ho : OddTable P hp odd 16) (bytes : Array U8 52#usize)
    (w : Usize) (hw : w.val < 83) :
    ∃ R, edwards.EdwardsPoint.select_signed_window odd bytes w = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        signedRadixDigit (ScalarCompleteProofs.bytesToNat bytes / 32^w.val % 32)
          (if w.val = 82 then 1 else ScalarCompleteProofs.bytesToNat bytes / 32^(w.val+1) % 2) •
          rustClass P hp := by
  let n := ScalarCompleteProofs.bytesToNat bytes
  obtain ⟨bits, eb, hb⟩ := readSignedWindow bytes w hw
  obtain ⟨b, eB, lB⟩ := nextWindowBit bits w n hb
  let next := (b &&& 1#u8) ||| UScalar.cast_fromBool .U8 (w = 82#usize)
  let low := bits &&& 31#u8
  have ln : next.val = if w.val = 82 then 1 else n / 32^(w.val+1) % 2 := lB
  have hn : next.val < 2 := by rw [ln]; split <;> omega
  have ll : low.val = n / 32^w.val % 32 := by
    change bits.val &&& 31 = _
    rw [Nat.and_two_pow_sub_one_eq_mod bits.val 5,
      ← Nat.mod_mod_of_dvd bits.val (by decide : 32 ∣ 64), hb,
      Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 64), pow_mul (2 : Nat) 5]
    rfl
  have hl : low.val < 32 := by rw [ll]; exact Nat.mod_lt _ (by decide)
  obtain ⟨shift, sign, _, bounds⟩ := signed_radix8 low next hl hn
  let d := encodedRadixDigit low next
  let m := digitMagnitude d
  let c := digitSign d
  change m.val < 32 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧ _ at bounds
  obtain ⟨hm, parity, cb, coeff⟩ := bounds
  have hi : m.val / 2 < 16 := by omega
  obtain ⟨I, eI, hI, _⟩ := rust_edwards_identity_spec
  have eM := select_odd_loop P hp odd ho m hi I hI 0#usize (by decide)
    (fun h => (Nat.not_lt_zero _ h).elim)
  obtain ⟨hM, lM⟩ := ho (m.val / 2) hi
  obtain ⟨N, eN, hN, lN⟩ := rust_edwards_neg_onCurve odd[m.val / 2]! hM
  obtain ⟨R, eR, hR, z, o⟩ := rust_edwards_conditional_select_onCurve odd[m.val / 2]! N c hM hN cb
  refine ⟨R, ?_, hR, ?_⟩
  · let finish (bits' : U8) : Result Point := do
      let b' ← bits' >>> 5#i32
      let n' := (b' &&& 1#u8) ||| UScalar.cast_fromBool .U8 (w = 82#usize)
      let l' := bits' &&& 31#u8
      let sh ← (n' ^^^ 1#u8) <<< 5#i32
      let d' := core.num.U8.wrapping_sub (l' ||| 1#u8) sh
      let c' ← d' >>> 7#i32
      let m' := core.num.U8.wrapping_add (d' ^^^ core.num.U8.wrapping_sub 0#u8 c') c'
      let i ← edwards.EdwardsPoint.IDENTITY
      let q ← edwards.EdwardsPoint.select_signed_window_loop odd m' i 0#usize
      let neg ← edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg q
      let flag ← subtle.Choice.Insts.CoreConvertFromU8.from c'
      subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable q neg flag
    have run := congrArg (fun run => run >>= finish) eb
    simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok] at run
    rw [show edwards.EdwardsPoint.select_signed_window odd bytes w = _ from by
      simpa only [edwards.EdwardsPoint.select_signed_window, finish, lift, bind_tc_eq, bind_ok] using run]
    simp only [eB, bind_ok]
    change (do
      let sh ← (next ^^^ 1#u8) <<< 5#i32
      let c' ← core.num.U8.wrapping_sub (low ||| 1#u8) sh >>> 7#i32
      let i ← edwards.EdwardsPoint.IDENTITY
      let q ← edwards.EdwardsPoint.select_signed_window_loop odd
        (core.num.U8.wrapping_add ((core.num.U8.wrapping_sub (low ||| 1#u8) sh) ^^^
          core.num.U8.wrapping_sub 0#u8 c') c') i 0#usize
      let neg ← edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg q
      let flag ← subtle.Choice.Insts.CoreConvertFromU8.from c'
      subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable q neg flag) = _
    rw [shift, bind_tc_ok]
    change (do
      let c' ← d >>> 7#i32
      let i ← edwards.EdwardsPoint.IDENTITY
      let q ← edwards.EdwardsPoint.select_signed_window_loop odd
        (core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 c') c') i 0#usize
      let neg ← edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg q
      let flag ← subtle.Choice.Insts.CoreConvertFromU8.from c'
      subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable q neg flag) = _
    rw [show d >>> 7#i32 = ok c from sign, bind_tc_ok]
    simp only [eI, bind_tc_ok]
    change (do
      let q ← edwards.EdwardsPoint.select_signed_window_loop odd m I 0#usize
      let neg ← edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg q
      let flag ← subtle.Choice.Insts.CoreConvertFromU8.from c
      subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable q neg flag) = _
    rw [eM, bind_tc_ok, eN, bind_tc_ok, choice_from_bit c cb, bind_tc_ok]
    exact eR
  · rw [← ll, ← ln, ← coeff]
    have md : 2 * (m.val / 2) + 1 = m.val := by omega
    rcases cb with e | e
    · rw [ite_eq_left e]
      exact (pointClass_eq_of_eq (congrArg toModelPoint (z e)) hR.2 hM.2).trans
        (by change rustClass _ hM = _; rw [lM, md, natCast_zsmul])
    · have nz : c ≠ 0#u8 := by rw [e]; decide
      rw [ite_eq_right nz]
      refine (pointClass_eq_of_eq ((congrArg toModelPoint (o e)).trans lN) hR.2 (neg_onCurve hM.2)).trans ?_
      rw [pointClass_neg hM.2]
      change -rustClass _ hM = _
      rw [lM, md, neg_zsmul, natCast_zsmul]

/-- Signed radix-32 suffix, including the low bit forced by the recoding. -/
def radix32Prefix (n w : Nat) : Int :=
  if w < 83 then (n / 32^w : Nat) + (1 : Int) - (n / 32^w % 2 : Nat) else 0

theorem radix32Prefix_step (n w : Nat) (hn : n < 32^83) (hw : w < 83) :
    radix32Prefix n w = 32 * radix32Prefix n (w+1) +
      signedRadixDigit (n / 32^w % 32) (if w = 82 then 1 else n / 32^(w+1) % 2) := by
  have more : n / 32^(w+1) = n / 32^w / 32 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have mass := Nat.mod_add_div (n / 32^w) 32
  have parity : n / 32^w % 32 % 2 = n / 32^w % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  by_cases last : w = 82
  · subst w
    have top : n / 32^(82+1) = 0 := Nat.div_eq_of_lt hn
    rw [more] at top
    simp only [radix32Prefix, show 82 < 83 by decide, show ¬ 82+1 < 83 by decide, ite_true,
      ite_false, signedRadixDigit, parity]
    omega
  · simp only [radix32Prefix, hw, show w+1 < 83 by omega, ite_true, last, ite_false,
      signedRadixDigit, parity, more]
    omega

private theorem scalar_radix_loop (P : Point) (hp : OnCurveRust P)
    (odd : Array Point 16#usize) (ho : OddTable P hp odd 16)
    (bytes : Array U8 52#usize) (hn : ScalarCompleteProofs.bytesToNat bytes < 32^83)
    (A : Projective) (ha : OnCurveProjective A) (w : Usize) (hw : 1 ≤ w.val ∧ w.val < 83)
    (acc : projectiveClass A ha = radix32Prefix (ScalarCompleteProofs.bytesToNat bytes) w.val • rustClass P hp) :
    ∃ R, edwards.EdwardsPoint.mul_scalar_loop ⟨odd⟩ ⟨bytes⟩ w ⟨A⟩ = ok ⟨R⟩ ∧
      ∃ hR : OnCurveProjective R,
        projectiveClass R hR = radix32Prefix (ScalarCompleteProofs.bytesToNat bytes) 1 • rustClass P hp := by
  by_cases more : 1 < w.val
  · let j := Usize.ofNatCore (w.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.bv.isLt)
    have jv : j.val = w.val-1 := rfl
    have jw : j.val+1 = w.val := by omega
    have ej : w - 1#usize = ok j := sub_ok _ _ hw.1
    obtain ⟨M, eM, hM, lM⟩ := rust_select_signed_window P hp odd ho bytes j (by omega)
    obtain ⟨D, eD, hD, lD⟩ := rust_projective_double_n_to_extended A ha 5#usize (by decide)
    obtain ⟨S, eS, hS, lS⟩ := add_to_projective_class D M hD hM
    have step : projectiveClass S hS =
        radix32Prefix (ScalarCompleteProofs.bytesToNat bytes) j.val • rustClass P hp := by
      rw [lS, lD, acc, lM, radix32Prefix_step _ j.val hn (by omega), jw, smul_smul, add_zsmul]
      rfl
    obtain ⟨R, eR, hR, lR⟩ := scalar_radix_loop P hp odd ho bytes hn S hS j (by omega) step
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.EdwardsPoint.mul_scalar_loop at eR ⊢
    apply loop_next (y := (j, zeroize.Zeroizing.mk S)) _ eR
    simp +zetaHave only [edwards.EdwardsPoint.mul_scalar_loop.body, show 1#usize < w from more,
      ite_true, ej, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, eM, eD, eS, bind_ok]
    rfl
  · refine ⟨A, ?_, ha, ?_⟩
    · unfold edwards.EdwardsPoint.mul_scalar_loop
      apply loop_last
      simp only [edwards.EdwardsPoint.mul_scalar_loop.body, show ¬ 1#usize < w from more, ite_false]
    · rwa [show w.val = 1 by omega] at acc
termination_by w.val
decreasing_by change w.val-1 < w.val; omega

theorem rust_edwards_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hp : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.mul_scalar P s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨odd, eo, ho⟩ := odd_multiples_spec P hp 16#usize (by decide)
  obtain ⟨bytes, eb, lb⟩ := ScalarCompleteProofs.rust_scalar_to_bytes_spec s hs
  let n := ScalarCompleteProofs.bytesToNat bytes
  have hn : n < 32^83 := by
    exact (lb.trans_lt hs).trans (by decide : Solidus416Math.n < 32^83)
  obtain ⟨A, eA, hA, lA⟩ := rust_select_signed_window P hp odd ho bytes 82#usize (by decide)
  have init : rustClass A hA = radix32Prefix n 82 • rustClass P hp := by
    rw [radix32Prefix_step n 82 hn (by decide)]
    simpa only [radix32Prefix, show ¬ 82+1 < 83 by decide, ite_false, mul_zero, zero_add, ite_true, show (82#usize).val = 82 from rfl] using lA
  obtain ⟨Q, eQ, hQ, lQ⟩ := scalar_radix_loop P hp odd ho bytes hn (project A)
    (project_onCurve A hA) 82#usize (by decide) init
  obtain ⟨M, eM, hM, lM⟩ := rust_select_signed_window P hp odd ho bytes 0#usize (by decide)
  obtain ⟨D, eD, hD, lD⟩ := rust_projective_double_n_to_extended Q hQ 5#usize (by decide)
  obtain ⟨B, eB, hB, lB⟩ := rust_edwards_add_onCurve D M hD hM
  have accValue : rustClass B hB = radix32Prefix n 0 • rustClass P hp := by
    rw [show rustClass B hB = rustClass D hD + rustClass M hM from
      (pointClass_eq.mpr lB).trans (pointClass_add hD.2 hM.2),
      lD, lQ, lM, radix32Prefix_step n 0 hn (by decide), smul_smul, add_zsmul]
    rfl
  obtain ⟨N, eN, hN, lN⟩ := rust_edwards_neg_onCurve P hp
  obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
  let bit := bytes[0]! &&& 1#u8
  have bitVal : bit.val = n % 2 := by
    change bytes[0]!.val &&& 1 = n % 2
    rw [Nat.and_one_is_mod]
    have eq : n.testBit 0 = bytes[0]!.val.testBit 0 :=
      byte_testBit bytes 0 (by decide)
    simpa only [read_bit_value, unsignedDigit, pow_zero, Nat.div_one] using congrArg Bool.toNat eq.symm
  have binary : bit = 0#u8 ∨ bit = 1#u8 := by
    have small := Nat.mod_lt n (by decide : 0 < 2)
    exact (show bit.val = 0 ∨ bit.val = 1 by omega).imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq
  let c := bit ^^^ 1#u8
  have cb : c = 0#u8 ∨ c = 1#u8 := by
    rcases binary with e | e <;> simp only [c, e] <;> decide
  obtain ⟨T, eT, hT, zT, oT⟩ := rust_edwards_conditional_select_onCurve I N c hI hN cb
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_add_onCurve B T hB hT
  refine ⟨R, ?_, hR, (pointClass_eq (hp := hR.2) (hq := scalarAction_onCurve _ hp.2)).mp ?_⟩
  · simp +zetaHave only [edwards.EdwardsPoint.mul_scalar, eo, eb, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, eA, rust_edwards_projective, eQ, eM, eD, eB,
      eN, eI, index_ok bytes 0#usize (by decide), lift, bind_ok,
      ← show bit = bytes[(0#usize).val]! &&& 1#u8 from rfl,
      ← show c = bit ^^^ 1#u8 from rfl, choice_from_bit c cb, eT, eR]
  · rw [pointClass_scalarAction _ hp.2]
    change rustClass R hR = ScalarProofs.toNatRust s • rustClass P hp
    rw [show rustClass R hR = rustClass B hB + rustClass T hT from
      (pointClass_eq.mpr lR).trans (pointClass_add hB.2 hT.2), accValue]
    rcases binary with e | e
    · have bt : bit.val = 0 := congrArg UScalar.val e
      have parity : n % 2 = 0 := bitVal.symm.trans bt
      have cn : c = 1#u8 := by rw [show c = bit ^^^ 1#u8 from rfl, e]; rfl
      have lc : rustClass T hT = -rustClass P hp := by
        have eq := congrArg toModelPoint (oT cn)
        exact (pointClass_eq_of_eq (eq.trans lN) hT.2 _).trans (pointClass_neg hp.2)
      rw [lc, radix32Prefix, ite_eq_left (by decide : 0 < 83), pow_zero, Nat.div_one, parity,
        Nat.cast_zero, sub_zero, add_zsmul, one_zsmul, add_neg_cancel_right, ← natCast_zsmul, show n = ScalarProofs.toNatRust s from lb]
    · have bt : bit.val = 1 := congrArg UScalar.val e
      have parity : n % 2 = 1 := bitVal.symm.trans bt
      have ci : c = 0#u8 := by rw [show c = bit ^^^ 1#u8 from rfl, e]; rfl
      have lc : rustClass T hT = 0 := by
        have eq := congrArg toModelPoint (zT ci)
        exact (pointClass_eq_of_eq (eq.trans lI) hT.2 _).trans pointClass_identity
      rw [lc, add_zero, radix32Prefix, ite_eq_left (by decide : 0 < 83), pow_zero, Nat.div_one,
        parity, Nat.cast_one, add_sub_cancel_right, ← natCast_zsmul, show n = ScalarProofs.toNatRust s from lb]

end Solidus416Core.EdwardsCoreProofs
