import Liquidus416Core.FieldCompleteProofs
import Liquidus416Core.EdwardsCombCertificate
import Liquidus416Core.ScalarProofs
import Liquidus416Core.Shake256Proofs
import Solidus416Math.Liquidus416
import Batteries.Tactic.OpenPrivate

/-! Refinement of the extended and affine Edwards coordinates in the Rust MIR. -/

open Aeneas Aeneas.Std Result ControlFlow WP liquidus416 liquidus416.field
open Solidus416Math (nL residueN d_L)
open scoped BigOperators

namespace Liquidus416Core.EdwardsProofs

open FieldProofs hiding F
open Solidus416Math.Liquidus416 hiding add_assoc add_comm

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024

local notation "Point" => edwards.ExtendedPoint
local notation "Affine" => edwards.AffinePoint
local notation "Projective" => edwards.ProjectivePoint
local notation "Completed" => edwards.CompletedPoint
local notation "Cached" => edwards.ProjectiveNiels

private def project (P : Point) : Projective := ⟨P.x, P.y, P.z⟩

private theorem rust_edwards_projective (P : Point) :
    edwards.ExtendedPoint.projective P = ok (project P) := rfl

abbrev ValidPoint (P : Point) : Prop :=
  ValidRust P.x ∧ ValidRust P.y ∧ ValidRust P.z ∧ ValidRust P.t

abbrev ValidAffine (P : Affine) : Prop := ValidRust P.x ∧ ValidRust P.y

private theorem valid_affine_pair (x y : FieldElement) (hx : ValidRust x) (hy : ValidRust y) :
    ValidAffine ⟨x, y⟩ := ⟨hx, hy⟩

def toModelPoint (P : Point) : Coords :=
  ⟨toField P.x, toField P.y, toField P.z, toField P.t⟩

def toModelAffine (P : Affine) : Coords := affine (toField P.x) (toField P.y)

abbrev OnCurveRust (P : Point) : Prop := ValidPoint P ∧ OnCurve (toModelPoint P)

private abbrev OnCurveProjective (P : Projective) : Prop :=
  ∃ Q : Point, project Q = P ∧ OnCurveRust Q

private theorem project_onCurve (P : Point) (hp : OnCurveRust P) :
    OnCurveProjective (project P) := ⟨P, rfl, hp⟩

private theorem rust_projective_identity :
    ∃ I, edwards.ExtendedPoint.IDENTITY = ok I ∧
      edwards.ProjectivePoint.IDENTITY = ok (project I) := by
  obtain ⟨z, ez, _, _⟩ := rust_zero_spec
  obtain ⟨o, eo, _, _⟩ := rust_one_spec
  exact ⟨⟨z,o,o,z⟩, by simp only [edwards.ExtendedPoint.IDENTITY, ez, eo, bind_ok],
    by simp only [edwards.ProjectivePoint.IDENTITY, ez, eo, bind_ok, project]⟩

abbrev InSubgroup (P : Point) : Prop :=
  OnCurveRust P ∧ ProjEq (scalarAction nL (toModelPoint P)) identity


private instance (x : FieldElement) : Decidable (ValidRust x) := by
  unfold ValidRust
  infer_instance

private instance (P : Coords) : Decidable (OnCurve P) := by
  unfold OnCurve Curve
  infer_instance

theorem rust_edwards_identity_spec :
    ∃ R, edwards.ExtendedPoint.IDENTITY = ok R ∧ OnCurveRust R ∧
      toModelPoint R = identity := by
  obtain ⟨z, ez, hz, lz⟩ := rust_zero_spec
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  have model : toModelPoint ⟨z, o, o, z⟩ = identity := by
    simp only [toModelPoint, lz, lo, identity, affine, Lean.Grind.Semiring.zero_mul]
  exact ⟨⟨z, o, o, z⟩, by simp only [edwards.ExtendedPoint.IDENTITY, ez, eo, bind_ok],
    ⟨⟨hz, ho, ho, hz⟩, model ▸ identity_onCurve⟩, model⟩

theorem rust_affine_to_extended_spec (P : Affine) (hp : ValidAffine P) :
    ∃ R, edwards.AffinePoint.to_extended P = ok R ∧ ValidPoint R ∧
      toModelPoint R = toModelAffine P := by
  obtain ⟨t, et, ht, lt⟩ := rust_mul_spec P.x P.y hp.1 hp.2
  obtain ⟨z, ez, hz, lz⟩ := rust_one_spec
  exact ⟨⟨P.x, P.y, z, t⟩, by
    simp only [edwards.AffinePoint.to_extended,
      FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul, et, ez, bind_ok],
    ⟨hp.1, hp.2, hz, ht⟩, by simp only [toModelPoint, toModelAffine, affine, lz, lt]⟩

theorem rust_affine_identity_spec :
    ∃ I, edwards.AffinePoint.IDENTITY = ok I ∧ ValidAffine I ∧ toModelAffine I = identity := by
  obtain ⟨z, ez, hz, lz⟩ := rust_zero_spec
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  exact ⟨⟨z, o⟩, by simp only [edwards.AffinePoint.IDENTITY, ez, eo, bind_ok], ⟨hz, ho⟩,
    by simp only [toModelAffine, lz, lo, identity]⟩

theorem rust_affine_conditional_select_spec (a b : Affine) (flag : Bool) :
    edwards.AffinePoint.Insts.SubtleConditionallySelectable.conditional_select a b (choiceOfBool flag) =
      ok (if flag then b else a) := by
  simp only [edwards.AffinePoint.Insts.SubtleConditionallySelectable.conditional_select,
    rust_conditional_select_bool, bind_ok]
  cases flag <;> cases a <;> cases b <;> rfl

private def finishValue (a b c d : F) : Coords :=
  ⟨(b - a) * (d - c), (d + c) * (b + a), (d - c) * (d + c), (b - a) * (b + a)⟩

private theorem value_double (x : F) : x + x = 2 * x := by
  change x + x = (1 + 1) * x
  rw [Lean.Grind.Semiring.right_distrib, Lean.Grind.Semiring.one_mul]

private theorem value_d_product (x y : F) :
    -(x * y * residueN (25836#u32).val) = 2 * d_L * x * y := by
  have coefficient : -residueN (25836#u32).val = 2 * d_L := by decide +kernel
  rw [← Lean.Grind.Ring.mul_neg, Lean.Grind.CommSemiring.mul_comm (x * y), coefficient,
    ← Lean.Grind.Semiring.mul_assoc]

private def ValidCompleted (C : Completed) : Prop :=
  ValidRust C.e ∧ ValidRust C.f ∧ ValidRust C.g ∧ ValidRust C.h

private def completedModel (C : Completed) : Coords :=
  ⟨toField C.e * toField C.f, toField C.g * toField C.h,
    toField C.f * toField C.g, toField C.e * toField C.h⟩

private theorem completed_outputs (C : Completed) (hc : ValidCompleted C) :
    ∃ R, edwards.CompletedPoint.to_extended C = ok R ∧
      edwards.CompletedPoint.to_projective C = ok (project R) ∧
      ValidPoint R ∧ toModelPoint R = completedModel C := by
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec C.e C.f hc.1 hc.2.1
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec C.g C.h hc.2.2.1 hc.2.2.2
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec C.f C.g hc.2.1 hc.2.2.1
  obtain ⟨t, et, ht, lt⟩ := rust_mul_spec C.e C.h hc.1 hc.2.2.2
  refine ⟨⟨x,y,z,t⟩, ?_, ?_, ⟨hx,hy,hz,ht⟩, ?_⟩
  · simp only [edwards.CompletedPoint.to_extended,
      FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul, ex, ey, ez, et, bind_ok]
  · simp only [edwards.CompletedPoint.to_projective, project,
      FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul, ex, ey, ez, bind_ok]
  · simp only [toModelPoint, completedModel, lx, ly, lz, lt]

private theorem finish_add_outputs (a b c d : FieldElement)
    (ha : ValidRust a) (hb : ValidRust b) (hc : ValidRust c) (hd : ValidRust d) :
    ∃ C R, edwards.ExtendedPoint.finish_add a b c d = ok C ∧
      edwards.CompletedPoint.to_extended C = ok R ∧
      edwards.CompletedPoint.to_projective C = ok (project R) ∧ ValidPoint R ∧
      toModelPoint R = finishValue (toField a) (toField b) (-toField c) (toField d) := by
  obtain ⟨e, ee, he, le⟩ := rust_sub_spec b a hb ha
  obtain ⟨f, ef, hf, lf⟩ := rust_add_spec d c hd hc
  obtain ⟨g, eg, hg, lg⟩ := rust_sub_spec d c hd hc
  obtain ⟨h, eh, hh, lh⟩ := rust_add_spec b a hb ha
  obtain ⟨R, eR, eP, hR, lR⟩ :=
    completed_outputs ⟨e,f,g,h⟩ ⟨he,hf,hg,hh⟩
  refine ⟨⟨e,f,g,h⟩, R, ?_, eR, eP, hR, lR.trans ?_⟩
  · simp only [edwards.ExtendedPoint.finish_add,
      FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub,
      FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add, ee, ef, eg, eh, bind_ok]
  · simp only [completedModel, finishValue, le, lf, lg, lh,
      Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.neg_neg]

theorem rust_edwards_add_spec (P : Point) (Q : Point)
    (hp : ValidPoint P) (hq : ValidPoint Q) :
    ∃ R, edwards.ExtendedPoint.add P Q = ok R ∧ ValidPoint R ∧
      toModelPoint R = add (toModelPoint P) (toModelPoint Q) := by
  obtain ⟨pm, epm, hpm, lpm⟩ := rust_sub_spec P.y P.x hp.2.1 hp.1
  obtain ⟨qm, eqm, hqm, lqm⟩ := rust_sub_spec Q.y Q.x hq.2.1 hq.1
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec pm qm hpm hqm
  obtain ⟨pp, epp, hpp, lpp⟩ := rust_add_spec P.y P.x hp.2.1 hp.1
  obtain ⟨qp, eqp, hqp, lqp⟩ := rust_add_spec Q.y Q.x hq.2.1 hq.1
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec pp qp hpp hqp
  obtain ⟨ts, ets, hts, lts⟩ := rust_mul_spec P.t Q.t hp.2.2.2 hq.2.2.2
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_small_spec ts hts 25836#u32
  obtain ⟨zs, ezs, hzs, lzs⟩ := rust_mul_spec P.z Q.z hp.2.2.1 hq.2.2.1
  obtain ⟨d, ed, hd, ld⟩ := rust_add_spec zs zs hzs hzs
  obtain ⟨C, R, eC, eR, _, hR, lR⟩ := finish_add_outputs a b c d ha hb hc hd
  have factors : edwards.ExtendedPoint.add_factors P Q = ok C := by
    simp only [edwards.ExtendedPoint.add_factors,
      FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub,
      FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul,
      FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add,
      epm, eqm, ea, epp, eqp, eb, ets, ec, ezs, ed, FieldElement.double, eC, bind_ok]
  refine ⟨R, by simp only [edwards.ExtendedPoint.add, factors, eR, bind_ok], hR, ?_⟩
  have na : toField a = (toField P.y - toField P.x) * (toField Q.y - toField Q.x) := by
    rw [la, lpm, lqm]
  have nb : toField b = (toField P.y + toField P.x) * (toField Q.y + toField Q.x) := by
    rw [lb, lpp, lqp]
  have nc : -toField c = 2 * d_L * toField P.t * toField Q.t := by
    rw [lc, lts]
    exact value_d_product _ _
  have nd : toField d = 2 * toField P.z * toField Q.z := by
    rw [ld, value_double, lzs, Lean.Grind.Semiring.mul_assoc]
  exact lR.trans (by
    rw [na, nb, nc, nd]
    rfl)

theorem rust_edwards_add_affine_spec (P : Point) (Q : Affine)
    (hp : ValidPoint P) (hq : ValidAffine Q) :
    ∃ R, edwards.ExtendedPoint.add_affine P Q = ok R ∧ ValidPoint R ∧
      toModelPoint R = add_affine (toModelPoint P) (toField Q.x) (toField Q.y) := by
  obtain ⟨pm, epm, hpm, lpm⟩ := rust_sub_spec P.y P.x hp.2.1 hp.1
  obtain ⟨qm, eqm, hqm, lqm⟩ := rust_sub_spec Q.y Q.x hq.2 hq.1
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec pm qm hpm hqm
  obtain ⟨pp, epp, hpp, lpp⟩ := rust_add_spec P.y P.x hp.2.1 hp.1
  obtain ⟨qp, eqp, hqp, lqp⟩ := rust_add_spec Q.y Q.x hq.2 hq.1
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec pp qp hpp hqp
  obtain ⟨qt, eqt, hqt, lqt⟩ := rust_mul_spec Q.x Q.y hq.1 hq.2
  obtain ⟨ts, ets, hts, lts⟩ := rust_mul_spec P.t qt hp.2.2.2 hqt
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_small_spec ts hts 25836#u32
  obtain ⟨d, ed, hd, ld⟩ := rust_add_spec P.z P.z hp.2.2.1 hp.2.2.1
  obtain ⟨_, R, eC, eR, _, hR, lR⟩ := finish_add_outputs a b c d ha hb hc hd
  refine ⟨R, by
    simp only [edwards.ExtendedPoint.add_affine, FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub, FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul, FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add,
      epm, eqm, ea,
      epp, eqp, eb, eqt,
      ets, ec, ed,
      FieldElement.double, eC, eR, bind_ok], hR, ?_⟩
  have na : toField a = (toField P.y - toField P.x) * (toField Q.y - toField Q.x) := by
    rw [la, lpm, lqm]
  have nb : toField b = (toField P.y + toField P.x) * (toField Q.y + toField Q.x) := by
    rw [lb, lpp, lqp]
  have nc : -toField c = 2 * d_L * toField P.t * (toField Q.x * toField Q.y) := by
    rw [lc, lts, lqt]
    exact value_d_product _ _
  have nd : toField d = 2 * toField P.z := ld.trans (value_double _)
  exact lR.trans (by
    rw [na, nb, nc, nd]
    rfl)

private theorem rust_projective_double_outputs (P : Point) (hp : ValidPoint P) :
    ∃ R, edwards.ProjectivePoint.double_to_extended (project P) = ok R ∧
      edwards.ProjectivePoint.double (project P) = ok (project R) ∧ ValidPoint R ∧
      toModelPoint R = double (toModelPoint P) := by
  obtain ⟨a, ea, ha, la⟩ := rust_square_spec P.x hp.1
  obtain ⟨b, eb, hb, lb⟩ := rust_square_spec P.y hp.2.1
  obtain ⟨zz, ezz, hzz, lzz⟩ := rust_square_spec P.z hp.2.2.1
  obtain ⟨c, ec, hc, lc⟩ := rust_add_spec zz zz hzz hzz
  obtain ⟨d, ed, hd, ld⟩ := rust_neg_spec a ha
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec P.x P.y hp.1 hp.2.1
  obtain ⟨ss, ess, hss, lss⟩ := rust_square_spec s hs
  obtain ⟨ss_a, ess_a, hss_a, lss_a⟩ := rust_sub_spec ss a hss ha
  obtain ⟨e, ee, he, le⟩ := rust_sub_spec ss_a b hss_a hb
  obtain ⟨g, eg, hg, lg⟩ := rust_sub_spec b a hb ha
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec g c hg hc
  obtain ⟨h, eh, hh, lh⟩ := rust_sub_spec d b hd hb
  obtain ⟨R, eR, eP, hR, lR⟩ := completed_outputs ⟨e,f,g,h⟩ ⟨he,hf,hg,hh⟩
  have factors : edwards.ProjectivePoint.double_factors (project P) = ok ⟨e,f,g,h⟩ := by
    simp only [edwards.ProjectivePoint.double_factors, project,
      FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add,
      FieldElement.Insts.CoreOpsArithNegFieldElement.neg,
      FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub,
      ea, eb, ezz, ec, ed, es, ess, ess_a, ee, eg, ef, eh, FieldElement.double, bind_ok]
  refine ⟨R, by simp only [edwards.ProjectivePoint.double_to_extended, factors, eR, bind_ok],
    by simp only [edwards.ProjectivePoint.double, factors, eP, bind_ok], hR, lR.trans ?_⟩
  have nc : toField c = 2 * toField P.z ^ 2 := by rw [lc, value_double, lzz]
  have ng : toField g = -toField P.x ^ 2 + toField P.y ^ 2 := by
    rw [lg, lb, la]
    grobner
  simp only [completedModel, toModelPoint, double, lh, lf, ng, le, lss_a, lss, ls, ld, nc, lb, la]

theorem rust_edwards_double_spec (P : Point) (hp : ValidPoint P) :
    ∃ R, edwards.ExtendedPoint.double P = ok R ∧ ValidPoint R ∧
      toModelPoint R = double (toModelPoint P) := by
  obtain ⟨R, eR, _, hR, lR⟩ := rust_projective_double_outputs P hp
  exact ⟨R, by simp only [edwards.ExtendedPoint.double, rust_edwards_projective, eR, bind_ok], hR, lR⟩

theorem rust_edwards_neg_spec (P : Point) (hp : ValidPoint P) :
    ∃ R, edwards.ExtendedPoint.neg P = ok R ∧ ValidPoint R ∧
      toModelPoint R = neg (toModelPoint P) := by
  obtain ⟨x, ex, hx, lx⟩ := rust_neg_spec P.x hp.1
  obtain ⟨t, et, ht, lt⟩ := rust_neg_spec P.t hp.2.2.2
  exact ⟨{ P with x := x, t := t }, by
    simp only [edwards.ExtendedPoint.neg, FieldElement.Insts.CoreOpsArithNegFieldElement.neg,
      ex, et, bind_ok],
    ⟨hx, hp.2.1, hp.2.2.1, ht⟩, by simp only [toModelPoint, neg, lx, lt]⟩

theorem rust_edwards_sub_spec (P Q : Point) (hp : ValidPoint P) (hq : ValidPoint Q) :
    ∃ R, edwards.ExtendedPoint.sub P Q = ok R ∧ ValidPoint R ∧
      toModelPoint R = add (toModelPoint P) (neg (toModelPoint Q)) := by
  obtain ⟨N, en, hn, ln⟩ := rust_edwards_neg_spec Q hq
  obtain ⟨R, er, hr, lr⟩ := rust_edwards_add_spec P N hp hn
  exact ⟨R, by simp only [edwards.ExtendedPoint.sub, en, bind_ok, er], hr, by rw [lr, ln]⟩

theorem rust_edwards_cofactor_spec (P : Point) (hp : OnCurveRust P) :
    ∃ R, edwards.ExtendedPoint.mul_by_cofactor P = ok R ∧ OnCurveRust R ∧
      toModelPoint R = mul_by_cofactor (toModelPoint P) ∧
      ProjEq (toModelPoint R) (scalarAction 4 (toModelPoint P)) := by
  obtain ⟨D, _, eD, hD, lD⟩ := rust_projective_double_outputs P hp.1
  obtain ⟨R, eR, _, hR, lR⟩ := rust_projective_double_outputs D hD
  have l : toModelPoint R = mul_by_cofactor (toModelPoint P) := lR.trans (congrArg double lD)
  have curve : OnCurve (toModelPoint R) :=
    Eq.mpr (congrArg OnCurve l) (mul_by_cofactor_complete hp.2)
  have relation : ProjEq (toModelPoint R) (scalarAction 4 (toModelPoint P)) :=
    Eq.mpr (congrArg (fun A => ProjEq A (scalarAction 4 (toModelPoint P))) l) (mul_by_cofactor_spec hp.2)
  exact ⟨R, by simp only [edwards.ExtendedPoint.mul_by_cofactor, edwards.ExtendedPoint.double_to_projective,
    rust_edwards_projective, eD, eR, bind_ok],
    ⟨hR, curve⟩, l, relation⟩

theorem rust_edwards_add_onCurve (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.ExtendedPoint.add P Q = ok R ∧ OnCurveRust R ∧
      toModelPoint R = add (toModelPoint P) (toModelPoint Q) := by
  obtain ⟨R, e, h, l⟩ := rust_edwards_add_spec P Q hp.1 hq.1
  exact ⟨R, e, ⟨h, l ▸ add_complete hp.2 hq.2⟩, l⟩

theorem rust_edwards_add_affine_onCurve (P : Point) (Q : Affine) (hp : OnCurveRust P)
    (hq : ValidAffine Q) (hc : AffineCurve (toField Q.x) (toField Q.y)) :
    ∃ R, edwards.ExtendedPoint.add_affine P Q = ok R ∧ OnCurveRust R ∧
      toModelPoint R = add_affine (toModelPoint P) (toField Q.x) (toField Q.y) := by
  obtain ⟨R, e, h, l⟩ := rust_edwards_add_affine_spec P Q hp.1 hq
  exact ⟨R, e, ⟨h, l ▸ add_affine_complete hp.2 hc⟩, l⟩

theorem rust_edwards_double_onCurve (P : Point) (hp : OnCurveRust P) :
    ∃ R, edwards.ExtendedPoint.double P = ok R ∧ OnCurveRust R ∧
      toModelPoint R = double (toModelPoint P) := by
  obtain ⟨R, e, h, l⟩ := rust_edwards_double_spec P hp.1
  exact ⟨R, e, ⟨h, l ▸ double_complete hp.2⟩, l⟩

theorem rust_edwards_neg_onCurve (P : Point) (hp : OnCurveRust P) :
    ∃ R, edwards.ExtendedPoint.neg P = ok R ∧ OnCurveRust R ∧
      toModelPoint R = neg (toModelPoint P) := by
  obtain ⟨R, e, h, l⟩ := rust_edwards_neg_spec P hp.1
  exact ⟨R, e, ⟨h, l ▸ neg_onCurve hp.2⟩, l⟩

theorem rust_edwards_sub_onCurve (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.ExtendedPoint.sub P Q = ok R ∧ OnCurveRust R ∧
      toModelPoint R = add (toModelPoint P) (neg (toModelPoint Q)) := by
  obtain ⟨R, e, h, l⟩ := rust_edwards_sub_spec P Q hp.1 hq.1
  exact ⟨R, e, ⟨h, l ▸ add_complete hp.2 (neg_onCurve hq.2)⟩, l⟩

theorem rust_edwards_select_spec (P Q : Point) (c : Bool) :
    edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select
      P Q (choiceOfBool c) = ok (if c then Q else P) := by
  simp only [edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select,
    rust_conditional_select_bool, bind_ok]
  cases c <;> cases P <;> cases Q <;> rfl

private theorem rust_edwards_conditional_select_onCurve (P Q : Point) (c : U8)
    (hp : OnCurveRust P) (hq : OnCurveRust Q) (hc : c = 0#u8 ∨ c = 1#u8) :
    ∃ R, edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select P Q c = ok R ∧
      OnCurveRust R ∧ (c = 0#u8 → R = P) ∧ (c = 1#u8 → R = Q) := by
  rcases hc with rfl | rfl
  · exact ⟨P, rust_edwards_select_spec P Q false, hp, fun _ => rfl,
      fun h => ((by decide : (0#u8 : U8) ≠ 1#u8) h).elim⟩
  · exact ⟨Q, rust_edwards_select_spec P Q true, hq,
      fun h => ((by decide : (1#u8 : U8) ≠ 0#u8) h).elim, fun _ => rfl⟩

instance projEqDecidable (P Q : Coords) : Decidable (ProjEq P Q) := by
  unfold ProjEq
  infer_instance

private theorem choice_and_prop (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then 1#u8 else 0#u8) &&& (if b then 1#u8 else 0#u8)) =
      (if a ∧ b then 1#u8 else 0#u8) := by
  by_cases ha : a <;> by_cases hb : b
  · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩]
    rfl
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

theorem rust_edwards_ct_eq_spec (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    edwards.ExtendedPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if ProjEq (toModelPoint P) (toModelPoint Q) then 1#u8 else 0#u8) := by
  obtain ⟨x, ex, hx, nx⟩ := rust_mul_spec P.x Q.z hp.1.1 hq.1.2.2.1
  obtain ⟨x', ex', hx', nx'⟩ := rust_mul_spec Q.x P.z hq.1.1 hp.1.2.2.1
  obtain ⟨y, ey, hy, ny⟩ := rust_mul_spec P.y Q.z hp.1.2.1 hq.1.2.2.1
  obtain ⟨y', ey', hy', ny'⟩ := rust_mul_spec Q.y P.z hq.1.2.1 hp.1.2.2.1
  have xeq := rust_ct_eq_spec x x' hx hx'
  have yeq := rust_ct_eq_spec y y' hy hy'
  rw [nx, nx'] at xeq
  rw [ny, ny'] at yeq
  simp only [edwards.ExtendedPoint.Insts.SubtleConstantTimeEq.ct_eq,
    FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul, ex, ex', ey, ey',
    bind_ok, xeq, yeq, subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand,
    choiceOfBool, decide_eq_true_eq]
  exact congrArg Result.ok (choice_and_prop _ _)

theorem rust_edwards_to_affine_spec (P : Point) (hp : OnCurveRust P) :
    ∃ Q, edwards.ExtendedPoint.to_affine P = ok Q ∧ ValidAffine Q ∧
      toField Q.x = (toModelPoint P).x / (toModelPoint P).z ∧
      toField Q.y = (toModelPoint P).y / (toModelPoint P).z := by
  obtain ⟨inv, ei, hi, li⟩ := rust_invert_spec P.z hp.1.2.2.1
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec P.x inv hp.1.1 hi
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec P.y inv hp.1.2.1 hi
  exact ⟨⟨x, y⟩, by simp only [edwards.ExtendedPoint.to_affine, ei, ex, ey,
    FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul,
    bind_ok],
    ⟨hx, hy⟩, by rw [lx, li]; rfl, by rw [ly, li]; rfl⟩

private abbrev CurvePoint := { P : Coords // OnCurve P }

private def pointSetoid : Setoid CurvePoint where
  r P Q := ProjEq P.val Q.val
  iseqv := ⟨fun _ => projEq_refl _, fun h => projEq_symm h,
    fun {_ Q _} h₁ h₂ => projEq_trans Q.property h₁ h₂⟩

/-- The Liquidus416 Edwards group before restricting to the prime-order subgroup. -/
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
        | h R => exact pointClass_eq.mpr (Solidus416Math.Liquidus416.add_assoc P.property Q.property R.property)
  zero_add A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (add_identity_left P.property)
  add_zero A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (add_identity_right P.property)
  neg_add_cancel A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (add_neg_left P.property)
  add_comm A B := by
    induction A using Quotient.inductionOn with
    | h P =>
      induction B using Quotient.inductionOn with
      | h Q => exact pointClass_eq.mpr (Solidus416Math.Liquidus416.add_comm P.val Q.val)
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

-- Scalar actions enter subsequent proofs through their group law. Keep
-- elaboration from expanding the numerical subgroup order in curve goals.
attribute [local irreducible] scalarAction

abbrev rustClass (P : Point) (hp : OnCurveRust P) : EdwardsGroup :=
  pointClass (toModelPoint P) hp.2

private theorem project_eq_class {P Q : Point} (hP : OnCurveRust P) (hQ : OnCurveRust Q)
    (e : project P = project Q) : rustClass P hP = rustClass Q hQ := by
  have ex := congrArg edwards.ProjectivePoint.x e
  have ey := congrArg edwards.ProjectivePoint.y e
  have ez := congrArg edwards.ProjectivePoint.z e
  change P.x = Q.x at ex
  change P.y = Q.y at ey
  change P.z = Q.z at ez
  apply pointClass_eq.mpr
  simpa only [ProjEq, toModelPoint, ex, ey, ez] using
    (show toField Q.x * toField Q.z = toField Q.x * toField Q.z ∧
      toField Q.y * toField Q.z = toField Q.y * toField Q.z from ⟨rfl, rfl⟩)

private noncomputable def projectiveClass (P : Projective) (hp : OnCurveProjective P) :
    EdwardsGroup := rustClass (Classical.choose hp) (Classical.choose_spec hp).2

private theorem projectiveClass_project (P : Point) (hp : OnCurveRust P)
    (h : OnCurveProjective (project P)) : projectiveClass (project P) h = rustClass P hp :=
  project_eq_class (Classical.choose_spec h).2 hp (Classical.choose_spec h).1

private def ValidCached (C : Cached) : Prop :=
  ValidRust C.y_plus_x ∧ ValidRust C.y_minus_x ∧ ValidRust C.z2 ∧ ValidRust C.two_k_t

private def CachedRep (C : Cached) (P : Point) : Prop :=
  toField C.y_plus_x = toField P.y + toField P.x ∧
  toField C.y_minus_x = toField P.y - toField P.x ∧
  toField C.z2 = 2 * toField P.z ∧
  toField C.two_k_t = toField P.t * residueN (25836#u32).val

def CachedClass (C : Cached) (g : EdwardsGroup) : Prop :=
  ValidCached C ∧ ∃ P, ∃ hp : OnCurveRust P, CachedRep C P ∧ rustClass P hp = g

instance : Inhabited Cached := ⟨⟨default, default, default, default⟩⟩

private theorem cached_spec (P : Point) (hp : OnCurveRust P) :
    ∃ C, edwards.ExtendedPoint.cached P = ok C ∧ CachedClass C (rustClass P hp) := by
  obtain ⟨p, ep, vp, np⟩ := rust_add_spec P.y P.x hp.1.2.1 hp.1.1
  obtain ⟨m, em, vm, nm⟩ := rust_sub_spec P.y P.x hp.1.2.1 hp.1.1
  obtain ⟨z, ez, vz, nz⟩ := rust_add_spec P.z P.z hp.1.2.2.1 hp.1.2.2.1
  obtain ⟨t, et, vt, nt⟩ := rust_mul_small_spec P.t hp.1.2.2.2 25836#u32
  exact ⟨⟨p,m,z,t⟩, by simp only [edwards.ExtendedPoint.cached,
    FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add,
    FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub, FieldElement.double,
    ep, em, ez, et, bind_ok], ⟨vp,vm,vz,vt⟩, P, hp, ⟨np,nm,nz.trans (value_double _),nt⟩, rfl⟩

private theorem cached_identity_spec :
    ∃ I, edwards.ProjectiveNiels.IDENTITY = ok I ∧ CachedClass I 0 := by
  obtain ⟨P, _, hp, lp⟩ := rust_edwards_identity_spec
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨z, ez, hz, lz⟩ := rust_zero_spec
  obtain ⟨d, ed, hd, nd⟩ := rust_from_u64_spec 2#u64
  have ld : toField d = (2 : F) := by
    apply Fin.ext
    rw [toField_val_of_valid d hd, nd]
    rfl
  refine ⟨⟨o,o,d,z⟩, by simp only [edwards.ProjectiveNiels.IDENTITY, eo, ez, ed, bind_ok],
    ⟨ho,ho,hd,hz⟩, P, hp, ?_, ?_⟩
  · have ex := congrArg Coords.x lp
    have ey := congrArg Coords.y lp
    have ez' := congrArg Coords.z lp
    have et := congrArg Coords.t lp
    change toField P.x = 0 at ex
    change toField P.y = 1 at ey
    change toField P.z = 1 at ez'
    change toField P.t = 0 at et
    simp [CachedRep, lo, ld, lz, ex, ey, ez', et]
  · exact (pointClass_eq_of_eq lp hp.2 identity_onCurve).trans pointClass_identity

private theorem cached_neg_class (C : Cached) {g : EdwardsGroup} (hc : CachedClass C g) :
    ∃ R, edwards.ProjectiveNiels.neg C = ok R ∧ CachedClass R (-g) := by
  obtain ⟨v, P, hp, l, e⟩ := hc
  obtain ⟨N, _, hN, lN⟩ := rust_edwards_neg_onCurve P hp
  obtain ⟨t, et, vt, nt⟩ := rust_neg_spec C.two_k_t v.2.2.2
  refine ⟨⟨C.y_minus_x,C.y_plus_x,C.z2,t⟩, by simp only [edwards.ProjectiveNiels.neg,
    FieldElement.Insts.CoreOpsArithNegFieldElement.neg, et, bind_ok],
    ⟨v.2.1,v.1,v.2.2.1,vt⟩, N, hN, ?_, ?_⟩
  · obtain ⟨lp,lm,lz,lt⟩ := l
    have nx : toField N.x = -toField P.x := congrArg Coords.x lN
    have ny : toField N.y = toField P.y := congrArg Coords.y lN
    have nz : toField N.z = toField P.z := congrArg Coords.z lN
    have nt' : toField N.t = -toField P.t := congrArg Coords.t lN
    unfold CachedRep
    dsimp only
    rw [lm, lp, lz, nt, lt, nx, ny, nz, nt', sub_neg_eq_add, sub_eq_add_neg, neg_mul]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ((pointClass_eq_of_eq lN hN.2 _).trans (pointClass_neg hp.2)).trans (congrArg Neg.neg e)

private theorem cached_select_spec (a b : Cached) (flag : Bool) :
    edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable.conditional_select a b
      (choiceOfBool flag) = ok (if flag then b else a) := by
  simp only [edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable.conditional_select,
    rust_conditional_select_bool, bind_ok]
  cases flag <;> cases a <;> cases b <;> rfl

private theorem add_cached_outputs (P : Point) (C : Cached) (hp : OnCurveRust P)
    {g : EdwardsGroup} (hc : CachedClass C g) :
    ∃ R, edwards.ExtendedPoint.add_cached P C = ok R ∧
      edwards.ExtendedPoint.add_to_projective P C = ok (project R) ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass P hp + g := by
  obtain ⟨vc, Q, hq, ⟨qp,qm,qz,qt⟩, eq⟩ := hc
  obtain ⟨pm, epm, hpm, lpm⟩ := rust_sub_spec P.y P.x hp.1.2.1 hp.1.1
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec pm C.y_minus_x hpm vc.2.1
  obtain ⟨pp, epp, hpp, lpp⟩ := rust_add_spec P.y P.x hp.1.2.1 hp.1.1
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec pp C.y_plus_x hpp vc.1
  obtain ⟨c, ec, vc', lc⟩ := rust_mul_spec P.t C.two_k_t hp.1.2.2.2 vc.2.2.2
  obtain ⟨d, ed, vd, ld⟩ := rust_mul_spec P.z C.z2 hp.1.2.2.1 vc.2.2.1
  obtain ⟨K, R, eK, eR, eP, vR, lR⟩ := finish_add_outputs a b c d ha hb vc' vd
  have factors : edwards.ExtendedPoint.add_cached_factors P C = ok K := by
    simp only [edwards.ExtendedPoint.add_cached_factors,
      FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub,
      FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul,
      FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add,
      epm, ea, epp, eb, ec, ed, eK, bind_ok]
  have nc : -toField c = 2 * d_L * toField P.t * toField Q.t := by
    rw [lc, qt, ← Lean.Grind.Semiring.mul_assoc]
    exact value_d_product _ _
  have nd : toField d = 2 * toField P.z * toField Q.z := by
    rw [ld, qz]
    grobner
  have l : toModelPoint R = add (toModelPoint P) (toModelPoint Q) := by
    rw [lR, la, lpm, qm, lb, lpp, qp, nc, nd]
    rfl
  have hR : OnCurveRust R := ⟨vR, l ▸ add_complete hp.2 hq.2⟩
  exact ⟨R, by simp only [edwards.ExtendedPoint.add_cached, factors, eR, bind_ok],
    by simp only [edwards.ExtendedPoint.add_to_projective, factors, eP, bind_ok], hR,
    ((pointClass_eq_of_eq l hR.2 _).trans (pointClass_add hp.2 hq.2)).trans (congrArg (_ + ·) eq)⟩

private theorem add_cached_class (P : Point) (C : Cached) (hp : OnCurveRust P)
    {g : EdwardsGroup} (hc : CachedClass C g) :
    ∃ R, edwards.ExtendedPoint.add_cached P C = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass P hp + g := by
  obtain ⟨R, eR, _, hR, lR⟩ := add_cached_outputs P C hp hc
  exact ⟨R, eR, hR, lR⟩

private theorem add_to_projective_class (P : Point) (C : Cached) (hp : OnCurveRust P)
    {g : EdwardsGroup} (hc : CachedClass C g) :
    ∃ R, edwards.ExtendedPoint.add_to_projective P C = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = rustClass P hp + g := by
  obtain ⟨R, _, eR, hR, lR⟩ := add_cached_outputs P C hp hc
  exact ⟨project R, eR, project_onCurve R hR, (projectiveClass_project R hR _).trans lR⟩

private theorem projective_double_class (P : Projective) (hp : OnCurveProjective P) :
    ∃ R, edwards.ProjectivePoint.double P = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = (2 : Int) • projectiveClass P hp := by
  obtain ⟨Q, rfl, hQ⟩ := hp
  obtain ⟨R, _, eR, vR, lR⟩ := rust_projective_double_outputs Q hQ.1
  have hR : OnCurveRust R := ⟨vR, lR ▸ double_complete hQ.2⟩
  refine ⟨project R, eR, project_onCurve R hR, ?_⟩
  rw [projectiveClass_project R hR, projectiveClass_project Q hQ,
    show (2 : Int) = ((2 : Nat) : Int) from rfl, natCast_zsmul]
  exact (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_double hQ.2)

private theorem projective_double_to_extended_class (P : Projective) (hp : OnCurveProjective P) :
    ∃ R, edwards.ProjectivePoint.double_to_extended P = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (2 : Int) • projectiveClass P hp := by
  obtain ⟨Q, rfl, hQ⟩ := hp
  obtain ⟨R, eR, _, vR, lR⟩ := rust_projective_double_outputs Q hQ.1
  have hR : OnCurveRust R := ⟨vR, lR ▸ double_complete hQ.2⟩
  refine ⟨R, eR, hR, ?_⟩
  rw [projectiveClass_project Q hQ, show (2 : Int) = ((2 : Nat) : Int) from rfl, natCast_zsmul]
  exact (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_double hQ.2)

theorem inSubgroup_iff (P : Point) (hP : OnCurveRust P) :
    InSubgroup P ↔ nL • rustClass P hP = 0 := by
  rw [show (0 : EdwardsGroup) = pointClass identity identity_onCurve from rfl,
    ← pointClass_scalarAction nL hP.2, pointClass_eq]
  exact ⟨And.right, fun h => ⟨hP, h⟩⟩

private def hasOrdinate (u : F) : Prop := ∃ v, OnMontgomery u v

private abbrev ValidAbscissa := {u : F // hasOrdinate u}
private abbrev InvalidAbscissa := {u : F // ¬ hasOrdinate u}

private theorem montgomeryB_ne_zero : B_L ≠ 0 := by decide +kernel

private def firstCandidate (r : F) : F := -A_L / elligatorDenominator r

private theorem firstCandidate_mul (r : F) : firstCandidate r * elligatorDenominator r = -A_L :=
  Lean.Grind.Field.div_mul_cancel (elligator_denominator_ne_zero r)

private theorem firstCandidate_ne_zero (r : F) : firstCandidate r ≠ 0 := by
  intro h
  have e := firstCandidate_mul r
  rw [h, Lean.Grind.Semiring.zero_mul] at e
  exact (by decide +kernel : (0 : F) ≠ -A_L) e

private theorem secondCandidate_rhs (r : F) :
    montgomeryRhs (-firstCandidate r - A_L) = 2 * r^2 * montgomeryRhs (firstCandidate r) := by
  let u := firstCandidate r
  have mul : u * (1 + 2 * r^2) = -A_L := firstCandidate_mul r
  have second : -u - A_L = 2 * r^2 * u := by grobner
  have quadratics : (-u - A_L)^2 + A_L * (-u - A_L) + 1 = u^2 + A_L * u + 1 := by grobner
  change montgomeryRhs (-u - A_L) = 2 * r^2 * montgomeryRhs u
  unfold montgomeryRhs
  rw [quadratics, second, Lean.Grind.Semiring.mul_assoc]

private theorem secondCandidate_missing (r : F) (hr : r ≠ 0) (h : hasOrdinate (firstCandidate r)) :
    ¬ hasOrdinate (-firstCandidate r - A_L) := by
  obtain ⟨v, hv⟩ := h
  rintro ⟨w, hw⟩
  have vnz := mt (montgomery_v_zero_iff hv).mp (firstCandidate_ne_zero r)
  have rv : r * v ≠ 0 := Solidus416Math.ECPP.mul_ne₀ hr vnz
  let k := r * v
  let s := w / k
  have sk : s * k = w := Lean.Grind.Field.div_mul_cancel rv
  have nonzero : B_L * k^2 ≠ 0 := Solidus416Math.ECPP.mul_ne₀ montgomeryB_ne_zero
    (fun e => rv (Lean.Grind.Field.of_pow_eq_zero _ _ e))
  apply Solidus416Math.two_nonsquare s
  apply Solidus416Math.ECPP.mul_cancel₀ nonzero
  calc
    B_L * k^2 * s^2 = B_L * (s * k)^2 := by grobner
    _ = montgomeryRhs (-firstCandidate r - A_L) := by rw [sk]; exact hw
    _ = 2 * r^2 * (B_L * v^2) := by rw [secondCandidate_rhs, ← hv]
    _ = B_L * k^2 * 2 := by unfold k; grobner

private theorem candidate_squares_eq {r t : F} (h : firstCandidate r = firstCandidate t) : r^2 = t^2 := by
  have e := firstCandidate_mul r
  have f := firstCandidate_mul t
  rw [← h] at f
  have den := Solidus416Math.ECPP.mul_cancel₀ (firstCandidate_ne_zero r) (e.trans f.symm)
  change 1 + 2 * r^2 = 1 + 2 * t^2 at den
  have two : (2 : F) ≠ 0 := by decide
  apply Solidus416Math.ECPP.mul_cancel₀ two
  grobner

private def halfRepresentative (i : Fin ((Solidus416Math.n - 1) / 2)) : F :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

private theorem halfRepresentative_ne_zero (i : Fin ((Solidus416Math.n - 1) / 2)) :
    halfRepresentative i ≠ 0 := by
  intro e
  have h : i.val + 1 = 0 := congrArg Fin.val e
  omega

private theorem halfRepresentative_sq_injective :
    Function.Injective (fun i => (halfRepresentative i)^2) := by
  intro i j h
  rcases Solidus416Math.ECPP.square_eq h with e | e
  · apply Fin.ext
    have same : i.val + 1 = j.val + 1 := congrArg Fin.val e
    omega
  · have sum := congrArg Fin.val e
    rw [Fin.val_neg'] at sum
    change i.val + 1 = (Solidus416Math.n - (j.val+1)) % Solidus416Math.n at sum
    have hi := i.isLt
    have hj := j.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at sum
    omega

/-- The branch bit recovers the first candidate from a missing abscissa. -/
private noncomputable def missingAbscissa (i : Fin ((Solidus416Math.n - 1) / 2)) : InvalidAbscissa × Bool := by
  classical
  let r := halfRepresentative i
  exact if h : hasOrdinate (firstCandidate r) then
    (⟨-firstCandidate r - A_L, secondCandidate_missing r (halfRepresentative_ne_zero i) h⟩, true)
  else (⟨firstCandidate r, h⟩, false)

private theorem missingAbscissa_injective : Function.Injective missingAbscissa := by
  classical
  let recover (p : InvalidAbscissa × Bool) : F := if p.2 then -p.1.val - A_L else p.1.val
  have eq (i : Fin ((Solidus416Math.n - 1) / 2)) : recover (missingAbscissa i) = firstCandidate (halfRepresentative i) := by
    by_cases h : hasOrdinate (firstCandidate (halfRepresentative i))
    · simp only [missingAbscissa, dite_eq_left h, recover, ite_true]
      grobner
    · simp only [missingAbscissa, dite_eq_right h, recover, Bool.false_eq_true, ite_false]
  intro i j h
  apply halfRepresentative_sq_injective
  apply candidate_squares_eq
  rw [← eq i, ← eq j, h]

private noncomputable def groupFromMontgomery (P : MontgomeryPoint) (h : P.OnCurve) : EdwardsGroup :=
  pointClass (affine (montgomeryToEdwards P).1 (montgomeryToEdwards P).2)
    (affine_onCurve (montgomeryToEdwards_onCurve h))

private noncomputable def chosenOrdinate (p : ValidAbscissa) : F := Classical.choose p.property

private theorem chosenOrdinate_curve (p : ValidAbscissa) : OnMontgomery p.val (chosenOrdinate p) :=
  Classical.choose_spec p.property

private noncomputable def groupFromAbscissa : (ValidAbscissa × Bool) ⊕ Unit → EdwardsGroup
  | .inr () => groupFromMontgomery .infinity trivial
  | .inl (u, negative) =>
    let v := chosenOrdinate u
    groupFromMontgomery (.affine u.val (if negative then -v else v)) (by
      change OnMontgomery u.val (if negative then -v else v)
      have hv := chosenOrdinate_curve u
      cases negative
      · exact hv
      · change OnMontgomery u.val (-v)
        have e : (-v)^2 = v^2 := by grobner
        unfold OnMontgomery
        rw [e]
        exact hv)

private theorem groupFromAbscissa_covers (M : MontgomeryPoint) (hM : M.OnCurve) :
    ∃ p, groupFromAbscissa p = groupFromMontgomery M hM := by
  cases M with
  | infinity => exact ⟨.inr (), rfl⟩
  | affine u v =>
    let p : ValidAbscissa := ⟨u, ⟨v, hM⟩⟩
    have hv : v^2 = (chosenOrdinate p)^2 := Solidus416Math.ECPP.mul_cancel₀ montgomeryB_ne_zero
      (hM.trans (chosenOrdinate_curve p).symm)
    rcases Solidus416Math.ECPP.square_eq hv with he | he
    · refine ⟨.inl (p, false), ?_⟩
      apply pointClass_eq_of_eq
      exact congrArg (fun w => affine (montgomeryToEdwards (.affine u w)).1
        (montgomeryToEdwards (.affine u w)).2) he.symm
    · refine ⟨.inl (p, true), ?_⟩
      apply pointClass_eq_of_eq
      exact congrArg (fun w => affine (montgomeryToEdwards (.affine u w)).1
        (montgomeryToEdwards (.affine u w)).2) he.symm

private theorem groupFromAbscissa_surjective : Function.Surjective groupFromAbscissa := by
  intro A
  induction A using Quotient.inductionOn with
  | h P =>
    obtain ⟨x, y, ha, scaleP⟩ := chart P.property
    let M := edwardsToMontgomery x y
    have hM : M.OnCurve := edwardsToMontgomery_onCurve ha
    have eM : montgomeryToEdwards M = (x, y) := montgomeryToEdwards_edwardsToMontgomery ha
    have e : groupFromMontgomery M hM = pointClass P.val P.property := by
      refine pointClass_eq.mpr (projEq_symm ?_)
      apply (projEq_iff_scale P.property (affine_onCurve (montgomeryToEdwards_onCurve hM))).mpr
      exact ⟨P.val.z, P.property.1, by rw [eM]; exact scaleP⟩
    obtain ⟨p, hp⟩ := groupFromAbscissa_covers M hM
    exact ⟨p, hp.trans e⟩

private instance : Finite EdwardsGroup := Finite.of_surjective _ groupFromAbscissa_surjective

private theorem edwards_card_upper : Nat.card EdwardsGroup < 8 * nL := by
  classical
  have lower := Nat.card_le_card_of_injective _ missingAbscissa_injective
  rw [Nat.card_fin, Nat.card_prod] at lower
  have upper := Nat.card_le_card_of_surjective _ groupFromAbscissa_surjective
  rw [Nat.card_sum, Nat.card_prod] at upper
  have unitCard : Nat.card Unit = 1 := by simp
  rw [unitCard] at upper
  have total := Nat.card_congr (Equiv.sumCompl hasOrdinate)
  rw [Nat.card_sum] at total
  change Nat.card ValidAbscissa + Nat.card InvalidAbscissa = Nat.card (Fin Solidus416Math.n) at total
  rw [Nat.card_fin] at total
  have boolCard : Nat.card Bool = 2 := by simp
  rw [boolCard] at lower upper
  have numeric : 2 * Solidus416Math.n + 1 - (Solidus416Math.n - 1) / 2 < 8 * nL := by decide
  omega

private theorem edwards_card_multiple : 4 * nL ∣ Nat.card EdwardsGroup := by
  let g := pointClass G_E_L G_E_L_onCurve
  have gPeriod : nL • g = 0 := by
    rw [← pointClass_scalarAction, ← pointClass_identity, pointClass_eq]
    exact G_E_L_period
  have gNonzero : g ≠ 0 := fun h => G_E_L_ne_identity (pointClass_eq.mp h)
  let : Fact nL.Prime := ⟨Nat.prime_def_lt'.mpr ⟨by decide, Solidus416Math.nL_prime⟩⟩
  have gOrder := addOrderOf_eq_prime gPeriod gNonzero
  let T := affine Solidus416Math.SQRT_M1 0
  have hT : OnCurve T := affine_onCurve (by unfold AffineCurve; decide +kernel)
  let t := pointClass T hT
  have doubleT : 2 • t ≠ 0 := by
    change (2 : Nat) • pointClass T hT ≠ 0
    rw [← pointClass_scalarAction, ← pointClass_identity]
    exact fun h => (by decide +kernel : ¬ ProjEq (scalarAction 2 T) identity) (pointClass_eq.mp h)
  have fourT : 4 • t = 0 := by
    change (4 : Nat) • pointClass T hT = 0
    rw [← pointClass_scalarAction, ← pointClass_identity, pointClass_eq]
    decide +kernel
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have tOrder : addOrderOf t = 4 := addOrderOf_eq_prime_pow (p := 2) (n := 1) doubleT fourT
  have coprime : Nat.Coprime 4 nL := by decide +kernel
  exact coprime.mul_dvd_of_dvd_of_dvd (tOrder ▸ addOrderOf_dvd_natCard t)
    (gOrder ▸ addOrderOf_dvd_natCard g)

theorem edwards_card : Nat.card EdwardsGroup = 4 * nL := by
  obtain ⟨k, e⟩ := edwards_card_multiple
  have ub := edwards_card_upper
  let : Nonempty EdwardsGroup := ⟨0⟩
  have pos : 0 < Nat.card EdwardsGroup := Nat.card_pos
  have orderPositive : 0 < nL := by decide
  rw [e] at pos ub
  have kpos : k ≠ 0 := by rintro rfl; simp only [Nat.mul_zero] at pos; omega
  have ksmall : k < 2 := by
    by_contra! h
    have le := Nat.mul_le_mul_left (4 * nL) h
    omega
  have one : k = 1 := by omega
  rw [e, one, Nat.mul_one]

theorem clear_cofactor_in_subgroup (P R : Point) (hp : OnCurveRust P) (hr : OnCurveRust R)
    (h : ProjEq (toModelPoint R) (scalarAction 4 (toModelPoint P))) : InSubgroup R := by
  apply (inSubgroup_iff R hr).mpr
  have eq : rustClass R hr = (4 : Nat) • rustClass P hp :=
    (pointClass_eq.mpr h).trans (pointClass_scalarAction 4 hp.2)
  rw [eq, smul_smul, show nL * 4 = 4 * nL from Nat.mul_comm _ _, ← edwards_card]
  exact card_nsmul_eq_zero'

theorem rust_edwards_cofactor_subgroup (P : Point) (hp : OnCurveRust P) :
    ∃ R, edwards.ExtendedPoint.mul_by_cofactor P = ok R ∧ InSubgroup R ∧
      ProjEq (toModelPoint R) (scalarAction 4 (toModelPoint P)) := by
  obtain ⟨R, e, hR, _, eq⟩ := rust_edwards_cofactor_spec P hp
  exact ⟨R, e, clear_cofactor_in_subgroup P R hp hR eq, eq⟩

theorem rust_subgroup_to_extended (P : edwards.SubgroupPoint) :
    edwards.SubgroupPoint.to_extended P = ok P := rfl

theorem rust_compressed_to_bytes (bs : edwards.CompressedPoint) :
    edwards.CompressedPoint.to_bytes bs = ok bs := rfl


instance : Inhabited Point := ⟨⟨default, default, default, default⟩⟩

private theorem spec_exists {α : Type} {m : Result α} {p : α → Prop}
    (h : spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

/-- The order-chain accumulator starts at one copy of the input point. -/
def evalOrderChain : Int :=
  edwards.basepoint_tables.ORDER_CHAIN.val.foldl
    (fun acc (doublings, digit) => acc * 2 ^ doublings.val + digit.val)
    1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem evalOrderChain_eq : evalOrderChain = (Solidus416Math.nL : Int) := by
  unfold evalOrderChain
  rw [edwards.basepoint_tables.ORDER_CHAIN.eq_def]
  decide +kernel

def OddTable (P : Point) (hp : OnCurveRust P) {N : Usize} (odd : Array Cached N)
    (count : Nat) : Prop :=
  ∀ i < count, CachedClass odd[i]! ((2*i+1) • rustClass P hp)

private theorem odd_multiples_loop_spec (P D : Point) (hp : OnCurveRust P) (hd : OnCurveRust D)
    (ed : rustClass D hd = (2 : Nat) • rustClass P hp)
    {N : Usize} (odd : Array Cached N) (i : Usize) (hi : 1 ≤ i.val) (hin : i.val ≤ N.val)
    (hodd : OddTable P hp odd i.val) :
    ∃ out, edwards.ExtendedPoint.odd_multiples_loop D odd i = ok out ∧
      OddTable P hp out N.val := by
  by_cases h : i.val < N.val
  · let k := Usize.ofNatCore (i.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hk : k.val = i.val - 1 := rfl
    have ek : i - 1#usize = ok k := sub_ok _ _ hi
    obtain ⟨A, ea, ha, la⟩ := add_cached_class D odd[k.val]! hd (hodd k.val (by omega))
    obtain ⟨C, eC, hC⟩ := cached_spec A ha
    let j := Usize.ofNatCore (i.val + 1)
      (Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ N.val) N.bv.isLt)
    have hj : j.val = i.val + 1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    let odd' := odd.set i C
    have hodd' : OddTable P hp odd' j.val := by
      intro t ht
      by_cases eq : i.val = t
      · rw [read_set odd i C t eq (by omega), ← eq]
        have model : rustClass A ha = (2*i.val+1) • rustClass P hp := by
          rw [la, ed, ← add_nsmul]
          congr 1
          omega
        rw [model] at hC
        exact hC
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
        exact hodd t (by omega)
    obtain ⟨out, eout, hout⟩ := odd_multiples_loop_spec P D hp hd ed odd' j
      (by omega) (by omega) hodd'
    refine ⟨out, ?_, hout⟩
    unfold edwards.ExtendedPoint.odd_multiples_loop at eout ⊢
    apply loop_next (y := (odd', j)) _ eout
    simp only [edwards.ExtendedPoint.odd_multiples_loop.body, show i < N from h, ite_true,
      ek, bind_ok, index_ok odd k (by omega), ea, eC, update_ok odd i C h, ej, odd']
  · have ei : i.val = N.val := by omega
    exact ⟨odd, by
      unfold edwards.ExtendedPoint.odd_multiples_loop
      apply loop_last
      simp only [edwards.ExtendedPoint.odd_multiples_loop.body, show ¬ i < N from h, ite_false],
      ei ▸ hodd⟩
termination_by N.val - i.val
decreasing_by change N.val-(i.val+1) < N.val-i.val; omega

theorem odd_multiples_spec (P : Point) (hp : OnCurveRust P)
    (N : Usize) (hn : 1 ≤ N.val) :
    ∃ odd, edwards.ExtendedPoint.odd_multiples N P = ok odd ∧ OddTable P hp odd N.val := by
  obtain ⟨D, eD, hD, lD⟩ := rust_edwards_double_onCurve P hp
  have ed : rustClass D hD = (2 : Nat) • rustClass P hp := by
    simpa only [rustClass, lD] using pointClass_double hp.2
  obtain ⟨C, eC, hC⟩ := cached_spec P hp
  obtain ⟨odd, eo, ho⟩ := odd_multiples_loop_spec P D hp hD ed
    (Array.repeat N C) 1#usize (by decide) hn (by
      intro i hi
      have e : i = 0 := by change i < 1 at hi; omega
      subst i
      rw [read_repeat C 0 (by omega)]
      simpa only [Nat.mul_zero, Nat.zero_add, one_nsmul] using hC)
  exact ⟨odd, by simp only [edwards.ExtendedPoint.odd_multiples, eD, eC, bind_ok, eo], ho⟩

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
      obtain ⟨x, ex, nx⟩ := spec_exists (IScalar.neg_step digit hn)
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
  obtain ⟨b, eb, nb, _⟩ := spec_exists
    (U8.ShiftRight_IScalar_spec a 1#i32 (by decide) (by decide))
  refine ⟨core.convert.num.FromUsizeU8.from b, ?_, ?_⟩
  · simp only [edwards.odd_index, ex, bind_ok, lift, ← show a = IScalar.hcast .U8 x from rfl, eb]
  · rw [core.convert.num.FromUsizeU8.from_val_eq, nb, Nat.shiftRight_eq_div_pow]
    change a.val / 2 = digit.val.natAbs / 2
    congr 1
    omega

private theorem signed_multiple_spec (P : Point) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Cached N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hd : digit.val.natAbs < 128) (hr : digit.val.natAbs / 2 < N.val)
    (parity : digit.val.natAbs % 2 = 1) :
    ∃ R, edwards.ExtendedPoint.signed_multiple odd.to_slice digit = ok R ∧
      CachedClass R (digit.val • rustClass P hp) := by
  obtain ⟨idx, ei, ni⟩ := odd_index_spec digit hd
  have hi : idx.val < N.val := ni ▸ hr
  have hK := ho idx.val hi
  have er : Slice.index_usize odd.to_slice idx = ok odd[idx.val]! := by
    have ib : idx.val < odd.to_slice.val.length := by simpa using hi
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem ib,
      Array.getElem!_Nat_eq, ← Array.val_to_slice, getElem!_pos odd.to_slice.val idx.val ib]
  have coeff : 2 * idx.val + 1 = digit.val.natAbs := by omega
  rw [coeff] at hK
  by_cases hn : digit < 0#i8
  · obtain ⟨R, eR, hR⟩ := cached_neg_class _ hK
    refine ⟨R, by simp only [edwards.ExtendedPoint.signed_multiple, ei, er, hn, ite_true,
      eR, bind_ok], ?_⟩
    change digit.val < 0 at hn
    have sign : -(digit.val.natAbs : Int) = digit.val := by omega
    rwa [← natCast_zsmul, ← neg_zsmul, sign] at hR
  · refine ⟨odd[idx.val]!, by
      simp only [edwards.ExtendedPoint.signed_multiple, ei, er, hn, ite_false, bind_ok], ?_⟩
    change ¬ digit.val < 0 at hn
    have sign : (digit.val.natAbs : Int) = digit.val := by omega
    rwa [← natCast_zsmul, sign] at hK

theorem add_signed_spec (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Cached N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hd : digit.val.natAbs < 32) (hr : digit.val.natAbs / 2 < N.val)
    (parity : digit.val.natAbs % 2 = 1) :
    ∃ R, edwards.ExtendedPoint.add_signed A odd.to_slice digit = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha + digit.val • rustClass P hp := by
  obtain ⟨Q, eQ, hQ⟩ := signed_multiple_spec P hp odd ho digit (by omega) hr parity
  obtain ⟨R, eR, hR, lR⟩ := add_cached_class A Q ha hQ
  exact ⟨R, by simp only [edwards.ExtendedPoint.add_signed, eQ, eR, bind_ok], hR, lR⟩

private theorem add_signed_to_projective_class (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Cached N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hd : digit.val.natAbs < 128) (hr : digit.val.natAbs / 2 < N.val)
    (parity : digit.val.natAbs % 2 = 1) :
    ∃ R, (do let Q ← edwards.ExtendedPoint.signed_multiple odd.to_slice digit
             edwards.ExtendedPoint.add_to_projective A Q) = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = rustClass A ha + digit.val • rustClass P hp := by
  obtain ⟨Q, eQ, hQ⟩ := signed_multiple_spec P hp odd ho digit hd hr parity
  obtain ⟨R, eR, hR, lR⟩ := add_to_projective_class A Q ha hQ
  exact ⟨R, by simp only [eQ, eR, bind_ok], hR, lR⟩

private theorem order_doublings (A : Projective) (ha : OnCurveProjective A)
    (gap : U8) (j : Usize) (hj : j.val ≤ gap.val) :
    ∃ R, edwards.ExtendedPoint.is_torsion_free_loop0_loop0 A gap j = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = (2 ^ (gap.val - j.val) : Nat) • projectiveClass A ha := by
  let n := core.convert.num.FromUsizeU8.from gap
  have nval : n.val = gap.val := core.convert.num.FromUsizeU8.from_val_eq _
  by_cases h : j.val < gap.val
  · have hb : gap.val < 256 := gap.bv.isLt
    let k := Usize.ofNat (j.val + 1) (by change _ ≤ 4294967295; omega)
    have nk : k.val = j.val + 1 := rfl
    have ek : j + 1#usize = ok k := next_index _ _ _
    obtain ⟨D, eD, hD, lD⟩ := projective_double_class A ha
    obtain ⟨R, eR, hR, lR⟩ := order_doublings D hD gap k (by omega)
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.ExtendedPoint.is_torsion_free_loop0_loop0 at eR ⊢
      apply loop_next (y := (D, k)) _ eR
      have inside : j < core.convert.num.FromUsizeU8.from gap := by
        change j.val < n.val
        omega
      simp only [edwards.ExtendedPoint.is_torsion_free_loop0_loop0.body, lift, bind_ok,
        inside, ite_true, eD, ek]
    · rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, natCast_zsmul] at lD
      rw [lR, lD, smul_smul, ← pow_succ, show gap.val - k.val + 1 = gap.val - j.val by omega]
  · refine ⟨A, ?_, ha, ?_⟩
    · unfold edwards.ExtendedPoint.is_torsion_free_loop0_loop0
      apply loop_last
      have outside : ¬ j < core.convert.num.FromUsizeU8.from gap := by
        change ¬ j.val < n.val
        omega
      simp only [edwards.ExtendedPoint.is_torsion_free_loop0_loop0.body, lift, bind_ok,
        outside, ite_false]
    · rw [show gap.val - j.val = 0 by omega, pow_zero, one_nsmul]
termination_by gap.val - j.val
decreasing_by change gap.val - (j.val + 1) < gap.val - j.val; omega

private def orderPrefix (i : Nat) : Int :=
  (edwards.basepoint_tables.ORDER_CHAIN.val.take i).foldl
    (fun acc (doublings, digit) => acc * 2 ^ doublings.val + digit.val) 1

private theorem orderPrefix_succ (i : Nat) (hi : i < 35) :
    orderPrefix (i+1) = orderPrefix i * 2 ^ edwards.basepoint_tables.ORDER_CHAIN[i]!.1.val +
      edwards.basepoint_tables.ORDER_CHAIN[i]!.2.val := by
  unfold orderPrefix
  have h : i < edwards.basepoint_tables.ORDER_CHAIN.val.length := by simpa using hi
  rw [List.take_succ_eq_append_getElem h, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [Array.getElem!_Nat_eq, getElem!_pos edwards.basepoint_tables.ORDER_CHAIN.val i h]

private theorem order_step_valid :
    ∀ i : Fin 35, let e := edwards.basepoint_tables.ORDER_CHAIN[i.val]!
      1 ≤ e.1.val ∧ e.2.val.natAbs < 16 ∧ e.2.val.natAbs % 2 = 1 := by
  rw [edwards.basepoint_tables.ORDER_CHAIN.eq_def]
  decide +kernel

private theorem order_loop_spec (A : Projective) (P : Point)
    (ha : OnCurveProjective A) (hp : OnCurveRust P)
    (odd : Array Cached 8#usize) (ho : OddTable P hp odd 8)
    (i : Usize) (hi : i.val ≤ 35)
    (hA : projectiveClass A ha = orderPrefix i.val • rustClass P hp) :
    ∃ R, edwards.ExtendedPoint.is_torsion_free_loop0 odd A i = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = evalOrderChain • rustClass P hp := by
  by_cases h : i.val < 35
  · let e := edwards.basepoint_tables.ORDER_CHAIN[i.val]!
    obtain ⟨gap, bound, parity⟩ := order_step_valid ⟨i.val, h⟩
    change 1 ≤ e.1.val at gap
    change e.2.val.natAbs < 16 at bound
    change e.2.val.natAbs % 2 = 1 at parity
    obtain ⟨D, eD, hD, lD⟩ := order_doublings A ha e.1 1#usize gap
    obtain ⟨Q, eQ, hQ⟩ := signed_multiple_spec P hp odd ho e.2
      (by omega) (by change e.2.val.natAbs / 2 < 8; omega) parity
    obtain ⟨E, eE, hE, lE⟩ := projective_double_to_extended_class D hD
    obtain ⟨S, eS, hS, lS⟩ := add_to_projective_class E Q hE hQ
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := next_index _ _ _
    have hs : projectiveClass S hS = orderPrefix j.val • rustClass P hp := by
      have hdouble : rustClass E hE = (2^e.1.val : Nat) • projectiveClass A ha := by
        rw [lE, lD, show (2 : Int) = ((2 : Nat) : Int) from rfl, natCast_zsmul, smul_smul,
          ← pow_succ', show e.1.val - (1#usize).val + 1 = e.1.val from Nat.sub_add_cancel gap]
      rw [lS, hdouble, hA, nj, orderPrefix_succ _ h, ← natCast_zsmul, smul_smul, ← add_zsmul]
      push_cast
      change (_ + e.2.val) • rustClass P hp = (orderPrefix i.val * 2^e.1.val + e.2.val) • rustClass P hp
      rw [mul_comm (2^e.1.val : Int)]
    obtain ⟨R, eR, hR, lR⟩ := order_loop_spec S P hS hp odd ho j (by omega) hs
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.ExtendedPoint.is_torsion_free_loop0 at eR ⊢
    apply loop_next (y := (S,j)) _ eR
    have inside : i < Slice.len edwards.basepoint_tables.ORDER_CHAIN.to_slice := by
      change i.val < (Slice.len edwards.basepoint_tables.ORDER_CHAIN.to_slice).val
      simpa using h
    simp only [edwards.ExtendedPoint.is_torsion_free_loop0.body, lift, bind_ok, inside, ite_true,
      index_ok edwards.basepoint_tables.ORDER_CHAIN i h,
      ← show e = edwards.basepoint_tables.ORDER_CHAIN[i.val]! from rfl, ej]
    change (do
      let D ← edwards.ExtendedPoint.is_torsion_free_loop0_loop0 A e.1 1#usize
      let Q ← edwards.ExtendedPoint.signed_multiple odd.to_slice e.2
      let E ← edwards.ProjectivePoint.double_to_extended D
      let S ← edwards.ExtendedPoint.add_to_projective E Q
      ok (cont (S,j))) = _
    simp only [eD, eQ, eE, eS, bind_tc_ok]
  · have eq : i.val = 35 := by omega
    refine ⟨A, ?_, ha, ?_⟩
    · unfold edwards.ExtendedPoint.is_torsion_free_loop0
      apply loop_last
      have outside : ¬ i < Slice.len edwards.basepoint_tables.ORDER_CHAIN.to_slice := by
        change ¬ i.val < (Slice.len edwards.basepoint_tables.ORDER_CHAIN.to_slice).val
        simpa using h
      simp only [edwards.ExtendedPoint.is_torsion_free_loop0.body, lift, bind_ok, outside, ite_false]
    · rw [hA, eq, orderPrefix, evalOrderChain, List.take_of_length_le (by simp)]
termination_by 35 - i.val
decreasing_by change 35 - (i.val + 1) < 35 - i.val; omega

theorem rust_edwards_is_torsion_free_spec (P : Point) (hp : OnCurveRust P) :
    ∃ c, edwards.ExtendedPoint.is_torsion_free P = ok c ∧
      (c = 1#u8 ↔ ProjEq (scalarAction Solidus416Math.nL (toModelPoint P)) Solidus416Math.Liquidus416.identity) ∧
      (c = 0#u8 ∨ c = 1#u8) := by
  obtain ⟨odd, eo, ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
  obtain ⟨R, eR, hR, lR⟩ := order_loop_spec (project P) P (project_onCurve P hp) hp odd ho
    0#usize (by decide) (by rw [projectiveClass_project P hp]; exact (one_zsmul _).symm)
  obtain ⟨Q, rfl, hQ⟩ := hR
  rw [projectiveClass_project Q hQ] at lR
  have eq : ProjEq (toModelPoint Q) identity ↔
      ProjEq (scalarAction nL (toModelPoint P)) identity := by
    rw [← pointClass_eq (hp := hQ.2) (hq := identity_onCurve),
      ← pointClass_eq (hp := scalarAction_onCurve nL hp.2) (hq := identity_onCurve),
      pointClass_scalarAction nL hp.2]
    change (rustClass Q hQ = _) ↔ _
    rw [lR, evalOrderChain_eq, natCast_zsmul]
  have model : ProjEq (toModelPoint Q) identity ↔
      toField Q.x = 0 ∧ toField Q.y = toField Q.z := by
    simp only [ProjEq, toModelPoint, identity, affine, Lean.Grind.Semiring.one_mul,
      Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.zero_mul]
  refine ⟨if ProjEq (toModelPoint Q) identity then 1#u8 else 0#u8, ?_, ?_, ?_⟩
  · simp only [edwards.ExtendedPoint.is_torsion_free, eo, rust_edwards_projective, eR, bind_ok]
    change (do
      let c ← FieldElement.is_zero Q.x
      let c1 ← FieldElement.Insts.SubtleConstantTimeEq.ct_eq Q.y Q.z
      subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand c c1) = _
    simp only [rust_is_zero_spec Q.x hQ.1.1, rust_ct_eq_spec Q.y Q.z hQ.1.2.1 hQ.1.2.2.1,
      bind_tc_ok, subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand, choiceOfBool,
      decide_eq_true_eq, choice_and_prop, ← model]
  · by_cases h : ProjEq (toModelPoint Q) identity
    · simp [h, eq.mp h]
    · simp [h, mt eq.mpr h]
  · split <;> simp

private theorem montgomery_b_spec :
    ∃ b, edwards.MONTGOMERY_B = ok b ∧ ValidRust b ∧ toField b = B_L := by
  rw [edwards.MONTGOMERY_B.eq_def, FieldElement.from_limbs]
  refine ⟨_, rfl, ?_⟩
  decide +kernel

private theorem sqrt_2_div_i_spec :
    ∃ i, edwards.SQRT_2_DIV_I = ok i ∧ ValidRust i ∧ toField i = Solidus416Math.SQRT_2_DIV_I := by
  rw [edwards.SQRT_2_DIV_I.eq_def, FieldElement.from_limbs]
  refine ⟨_, rfl, ?_⟩
  decide +kernel


private theorem valid_field_ite (c : Bool) {x y : FieldElement}
    (hx : ValidRust x) (hy : ValidRust y) : ValidRust (if c then x else y) := by
  cases c
  · exact hy
  · exact hx

private theorem elligator_nonzero_chart (r : F) (h : r ≠ 0) :
    map_to_curve_elligator2 r = montgomeryChart (elligatorMontgomery r).1 (elligatorMontgomery r).2 := by
  rw [map_to_curve_elligator2, ite_eq_right h]

private theorem select_when (ordinary exceptional : Point) (test : Prop) [Decidable test] :
    edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select ordinary exceptional
      (choiceOfBool (decide test)) = ok (if test then exceptional else ordinary) := by
  have h := rust_edwards_select_spec ordinary exceptional (decide test)
  simpa only [decide_eq_true_eq] using h

private theorem valid_point_ite (test : Prop) [Decidable test] {a b : Point}
    (ha : ValidPoint a) (hb : ValidPoint b) : ValidPoint (if test then a else b) := by
  by_cases h : test
  · rw [ite_eq_left h]
    exact ha
  · rw [ite_eq_right h]
    exact hb

section

open Lean.Grind (Field)

private theorem sqrt_ratio_i_scale (s u v : F) (hs : s ≠ 0) (hv : v ≠ 0) :
    sqrt_ratio_i (s * u) (s * v) = sqrt_ratio_i u v := by
  have hsv : s * v ≠ 0 := Solidus416Math.ECPP.mul_ne₀ hs hv
  have divEq : (s * u) / (s * v) = u / v := by
    have left : (s * u) / (s * v) * (s * v) = s * u := Field.div_mul_cancel hsv
    have right : u / v * v = u := Field.div_mul_cancel hv
    apply Solidus416Math.ECPP.mul_cancel₀ hsv
    grobner
  have left := sqrt_ratio_i_spec (u := s * u) hsv
  have right := sqrt_ratio_i_spec (u := u) hv
  have flag : (sqrt_ratio_i (s * u) (s * v)).1 = (sqrt_ratio_i u v).1 := by
    apply Bool.eq_iff_iff.mpr
    refine left.1.trans ?_
    rw [divEq]
    exact right.1.symm
  apply Prod.ext flag
  have scaled := left.2.1
  rw [flag] at scaled
  have sq : (sqrt_ratio_i (s * u) (s * v)).2^2 = (sqrt_ratio_i u v).2^2 := by
    have ordinary := right.2.1
    apply Solidus416Math.ECPP.mul_cancel₀ hsv
    cases h : (sqrt_ratio_i u v).1 <;>
      simp only [h, Bool.false_eq_true, ite_false, ite_true] at scaled ordinary <;> grobner
  rcases Solidus416Math.ECPP.square_eq sq with h | h
  · exact h
  · by_cases hz : (sqrt_ratio_i u v).2 = 0
    · simpa only [hz, Lean.Grind.AddCommGroup.neg_zero] using h
    · have parity := Solidus416Math.opposite_parityN hz
      have even := left.2.2
      rw [h] at even
      have ordinaryEven := right.2.2
      omega

private theorem elligator_ratio_numerator (s d : F) (hs : d = 1 + s) (hd : d ≠ 0) :
    d^3 * montgomeryRhs (-A_L / d) = -A_L * (d^2 - A_L^2 * s) := by
  have hu : -A_L / d * d = -A_L := Field.div_mul_cancel hd
  unfold montgomeryRhs
  grobner

private theorem elligator_second_u (s d : F) (hs : d = 1 + s) (hd : d ≠ 0) :
    (-(-A_L / d) - A_L) * d = -A_L * s := by
  have hu : -A_L / d * d = -A_L := Field.div_mul_cancel hd
  grobner

private theorem elligator_chart_scale (d u v U : F) (h : U = u * d) :
    (⟨U * (U + d), (v * d) * (U - d), (v * d) * (U + d), U * (U - d)⟩ : Coords) =
      scale (d^2) (montgomeryChart u v) := by
  simp only [h, scale, montgomeryChart, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner, by grobner⟩

end

private theorem montgomery_neg_a_spec :
    ∃ a, edwards.MONTGOMERY_NEG_A = ok a ∧ ValidRust a ∧ toField a = -A_L := by
  rw [edwards.MONTGOMERY_NEG_A.eq_def, FieldElement.from_limbs]
  refine ⟨_, rfl, ?_⟩
  decide +kernel

private theorem montgomery_a_squared_spec :
    ∃ a, edwards.MONTGOMERY_A_SQUARED = ok a ∧ ValidRust a ∧ toField a = A_L^2 := by
  rw [edwards.MONTGOMERY_A_SQUARED.eq_def, FieldElement.from_limbs]
  refine ⟨_, rfl, ?_⟩
  decide +kernel

theorem rust_elligator_spec (r : FieldElement) (hr : ValidRust r) :
    ∃ R, edwards.ExtendedPoint.map_to_curve_elligator2 r = ok R ∧ OnCurveRust R ∧
      toModelPoint R =
        scale (elligatorDenominator (toField r)^2) (map_to_curve_elligator2 (toField r)) := by
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨ma, ema, hma, lma⟩ := montgomery_neg_a_spec
  obtain ⟨a₂, ea₂, ha₂, la₂⟩ := montgomery_a_squared_spec
  obtain ⟨b, eb, hb, lb⟩ := montgomery_b_spec
  obtain ⟨i, ei, hi, li⟩ := sqrt_2_div_i_spec
  obtain ⟨q, eq, hq, lq⟩ := rust_square_spec r hr
  obtain ⟨qq, eqq, hqq, lqq⟩ := rust_add_spec q q hq hq
  obtain ⟨den, eDen, hDen, lDen⟩ := rust_add_spec o qq ho hqq
  obtain ⟨d₂, ed₂, hd₂, ld₂⟩ := rust_square_spec den hDen
  obtain ⟨a₂q, ea₂q, ha₂q, la₂q⟩ := rust_mul_spec a₂ qq ha₂ hqq
  obtain ⟨s, es, hs, ls⟩ := rust_sub_spec d₂ a₂q hd₂ ha₂q
  obtain ⟨g, eg, hg, lg⟩ := rust_mul_spec ma s hma hs
  obtain ⟨d₃, ed₃, hd₃, ld₃⟩ := rust_mul_spec d₂ den hd₂ hDen
  obtain ⟨bD, ebD, hbD, lbD⟩ := rust_mul_spec b d₃ hb hd₃
  obtain ⟨flag, v₁, eRoot, hv₁, hFlag, lv₁⟩ := rust_sqrt_ratio_i_spec g bD hg hbD
  obtain ⟨u₂, eu₂, hu₂, lu₂⟩ := rust_mul_spec ma qq hma hqq
  obtain ⟨vr, evr, hvr, lvr⟩ := rust_mul_spec v₁ r hv₁ hr
  obtain ⟨vri, evri, hvri, lvri⟩ := rust_mul_spec vr i hvr hi
  obtain ⟨av, eav, hav, lav⟩ := rust_ct_abs_spec vri hvri
  obtain ⟨v₂, ev₂, hv₂, lv₂⟩ := rust_neg_spec av hav
  let square := (sqrt_ratio_i (toField g) (toField bD)).1
  have sel_u := rust_conditional_select_bool u₂ ma square
  have sel_v := rust_conditional_select_bool v₂ v₁ square
  let u := if square then ma else u₂
  let v := if square then v₁ else v₂
  have hu : ValidRust u := valid_field_ite square hma hu₂
  have hv : ValidRust v := valid_field_ite square hv₁ hv₂
  obtain ⟨vD, evD, hvD, lvD⟩ := rust_mul_spec v den hv hDen
  obtain ⟨up, eup, hup, lup⟩ := rust_add_spec u den hu hDen
  obtain ⟨um, eum, hum, lum⟩ := rust_sub_spec u den hu hDen
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec u up hu hup
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec vD um hvD hum
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec vD up hvD hup
  obtain ⟨t, et, ht, lt⟩ := rust_mul_spec u um hu hum
  obtain ⟨zero, eZero, hZero, lZero⟩ := rust_zero_spec
  obtain ⟨minusOne, eMinusOne, hMinusOne, lMinusOne⟩ := rust_minus_one_spec
  let ordinary : Point := ⟨x, y, z, t⟩
  let exceptional : Point := ⟨zero, minusOne, o, zero⟩
  let result := if toField r = 0 then exceptional else ordinary
  let Rf := toField r
  let D := elligatorDenominator Rf
  let U := -A_L / D
  let root := sqrt_ratio_i (montgomeryRhs U) B_L
  have ld : toField den = D := by
    rw [lDen, lo, lqq, lq, value_double]
    rfl
  have hsD : D = 1 + toField qq := by rw [← ld, lDen, lo]
  have hDn : D ≠ 0 := elligator_denominator_ne_zero Rf
  have hD₂ : D^2 ≠ 0 := fun h => hDn (Lean.Grind.Field.of_pow_eq_zero D 2 h)
  have hD₃ : D^3 ≠ 0 := fun h => hDn (Lean.Grind.Field.of_pow_eq_zero D 3 h)
  have lg' : toField g = D^3 * montgomeryRhs U := by
    rw [lg, lma, ls, ld₂, ld, la₂q, la₂]
    exact (elligator_ratio_numerator (toField qq) D hsD hDn).symm
  have lbD' : toField bD = D^3 * B_L := by
    rw [lbD, lb, ld₃, ld₂, ld]
    grobner
  have rootEq : sqrt_ratio_i (toField g) (toField bD) = root := by
    unfold root
    rw [lg', lbD']
    exact sqrt_ratio_i_scale _ _ _ hD₃ (by decide +kernel)
  have flagEq : square = root.1 := congrArg Prod.fst rootEq
  have lv₁' : toField v₁ = root.2 := lv₁.trans (congrArg Prod.snd rootEq)
  have lv₂' : toField v₂ = -ct_abs (root.2 * Rf * Solidus416Math.SQRT_2_DIV_I) := by
    rw [lv₂, lav, lvri, lvr, lv₁', li]
  have lu₁' : toField ma = U * D := lma.trans (Lean.Grind.Field.div_mul_cancel hDn).symm
  have lu₂' : toField u₂ = (-U - A_L) * D := by
    rw [lu₂, lma]
    exact (elligator_second_u (toField qq) D hsD hDn).symm
  have uv : toField u = (elligatorMontgomery Rf).1 * D ∧
      toField v = (elligatorMontgomery Rf).2 := by
    change toField (if square then ma else u₂) =
      (if root.1 then (U, root.2) else (-U - A_L, -ct_abs (root.2 * Rf * Solidus416Math.SQRT_2_DIV_I))).1 * D ∧
      toField (if square then v₁ else v₂) =
      (if root.1 then (U, root.2) else (-U - A_L, -ct_abs (root.2 * Rf * Solidus416Math.SQRT_2_DIV_I))).2
    rw [flagEq]
    cases h : root.1
    · simpa only [Bool.false_eq_true, ite_false] using And.intro lu₂' lv₂'
    · simpa only [ite_true] using And.intro lu₁' lv₁'
  have ordinaryModel : toModelPoint ordinary =
      scale (D^2) (montgomeryChart (elligatorMontgomery Rf).1 (elligatorMontgomery Rf).2) := by
    simp only [ordinary, toModelPoint, lx, ly, lz, lt, lvD, lup, lum, ld, uv.2]
    exact elligator_chart_scale _ _ _ _ uv.1
  have model : toModelPoint result = scale (D^2) (map_to_curve_elligator2 Rf) := by
    unfold result
    by_cases zeroCase : Rf = 0
    · rw [ite_eq_left zeroCase, zeroCase, map_to_curve_elligator2_zero]
      have dOne : D = 1 := by change elligatorDenominator Rf = 1; rw [zeroCase]; decide
      simp only [exceptional, toModelPoint, lZero, lMinusOne, lo, affine, dOne, scale,
        Lean.Grind.Semiring.one_pow, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.zero_mul]
    · rw [ite_eq_right zeroCase, elligator_nonzero_chart Rf zeroCase]
      exact ordinaryModel
  have valid : ValidPoint result :=
    valid_point_ite (toField r = 0) (a := exceptional) (b := ordinary)
      ⟨hZero, hMinusOne, ho, hZero⟩ ⟨hx, hy, hz, ht⟩
  have onCurve : OnCurve (toModelPoint result) := by
    rw [model]
    exact scale_onCurve hD₂ (map_to_curve_elligator2_onCurve Rf)
  refine ⟨result, ?_, ⟨valid, onCurve⟩, model⟩
  simp only [edwards.ExtendedPoint.map_to_curve_elligator2, eq, eqq, eo, eDen, ed₂, ema,
    ea₂, ea₂q, es, eg, ed₃, eb, ebD, eRoot, eu₂, ei, hFlag,
    ← show square = (sqrt_ratio_i (toField g) (toField bD)).1 from rfl,
    eZero, eMinusOne, rust_is_zero_spec r hr,
    FieldElement.double, FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul,
    FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add,
    FieldElement.Insts.CoreOpsArithNegFieldElement.neg,
    FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub, bind_ok]
  change (do
    let vr' ← v₁.mul r
    let vri' ← vr'.mul i
    let av' ← vri'.ct_abs
    let v₂' ← av'.neg
    let u' ← FieldElement.Insts.SubtleConditionallySelectable.conditional_select u₂ ma (choiceOfBool square)
    let v' ← FieldElement.Insts.SubtleConditionallySelectable.conditional_select v₂' v₁ (choiceOfBool square)
    let vD' ← v'.mul den
    let up' ← u'.add den
    let um' ← u'.sub den
    let x' ← u'.mul up'
    let y' ← vD'.mul um'
    let z' ← vD'.mul up'
    let t' ← u'.mul um'
    edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select
      ⟨x', y', z', t'⟩ exceptional (choiceOfBool (decide (toField r = 0)))) = _
  simp only [evr, evri, eav, ev₂, sel_u, sel_v, bind_tc_ok,
    ← show u = (if square then ma else u₂) from rfl,
    ← show v = (if square then v₁ else v₂) from rfl, evD, eup, eum, ex, ey, ez, et]
  exact select_when ordinary exceptional (toField r = 0)

theorem rust_compressed_ct_eq_spec (a b : edwards.CompressedPoint) :
    edwards.CompressedPoint.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simpa only [edwards.CompressedPoint.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok] using
    array_ct_eq_spec U8.Insts.SubtleConstantTimeEq
      (fun x y => by simp only [U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]) a b

private theorem byte_conditional_select (x y : U8) (c : Bool) :
    U8.Insts.SubtleConditionallySelectable.conditional_select x y (choiceOfBool c) =
      ok (if c then y else x) := by
  cases c
  · unfold U8.Insts.SubtleConditionallySelectable.conditional_select
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    change (x.bv ^^^ (0#8 &&& (x.bv ^^^ y.bv))).toNat = x.bv.toNat
    rw [BitVec.zero_and, BitVec.xor_zero]
  · unfold U8.Insts.SubtleConditionallySelectable.conditional_select
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    change (x.bv ^^^ (BitVec.allOnes 8 &&& (x.bv ^^^ y.bv))).toNat = y.bv.toNat
    rw [BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem rust_compressed_select_spec (a b : edwards.CompressedPoint) (c : Bool) :
    edwards.CompressedPoint.Insts.SubtleConditionallySelectable.conditional_select a b (choiceOfBool c) =
      ok (if c then b else a) := by
  let target := if c then b else a
  let body (s : edwards.CompressedPoint × edwards.CompressedPoint × edwards.CompressedPoint × Usize) :=
    edwards.CompressedPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body
      (choiceOfBool c) s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨out, eout, hout⟩ := array_write_loop_spec body (fun bs i => (a, b, bs, i))
    (fun i => target[i]!)
    (fun bs i hi => by
      let j := Usize.ofNat (i.val + 1) (by change i.val < 52 at hi; change _ ≤ 4294967295; omega)
      have next : i + 1#usize = ok j := next_index _ _ _
      have inside : i < edwards.BYTE_LEN := by rw [edwards.BYTE_LEN]; exact hi
      have select : U8.Insts.SubtleConditionallySelectable.conditional_select
          a[i.val]! b[i.val]! (choiceOfBool c) = ok target[i.val]! := by
        cases c
        · exact byte_conditional_select a[i.val]! b[i.val]! false
        · exact byte_conditional_select a[i.val]! b[i.val]! true
      exact ⟨j, rfl, by
        simp only [body, edwards.CompressedPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
          inside, ite_true, index_ok _ i hi, bind_ok, select, update_ok _ i _ hi, next]⟩)
    (fun bs i hi => by
      have outside : ¬ i < edwards.BYTE_LEN := by rw [edwards.BYTE_LEN]; exact Nat.not_lt.mpr hi
      simp only [body, edwards.CompressedPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        outside, ite_false])
    (Array.repeat 52#usize 0#u8) 0#usize (by decide) (fun _ h => (Nat.not_lt_zero _ h).elim)
  have h : out = target := array_ext_of_reads hout
  subst out
  change Std.bind (loop body (a, b, Array.repeat 52#usize 0#u8, 0#usize)) Result.ok = _
  rw [eout, bind_ok]

theorem rust_subgroup_ct_eq_spec (a b : edwards.SubgroupPoint) (ha : InSubgroup a) (hb : InSubgroup b) :
    edwards.SubgroupPoint.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if ProjEq (toModelPoint a) (toModelPoint b) then 1#u8 else 0#u8) :=
  rust_edwards_ct_eq_spec a b ha.1 hb.1

theorem rust_subgroup_select_spec (a b : edwards.SubgroupPoint) (c : Bool)
    (ha : InSubgroup a) (hb : InSubgroup b) :
    edwards.SubgroupPoint.Insts.SubtleConditionallySelectable.conditional_select a b (choiceOfBool c) =
      ok (if c then b else a) ∧ InSubgroup (if c then b else a) := by
  refine ⟨?_, by split <;> assumption⟩
  simp only [edwards.SubgroupPoint.Insts.SubtleConditionallySelectable.conditional_select,
    rust_edwards_select_spec a b c, bind_ok]

theorem rust_subgroup_to_affine_spec (P : edwards.SubgroupPoint) (hp : InSubgroup P) :
    ∃ Q, edwards.SubgroupPoint.to_affine P = ok Q ∧ ValidAffine Q ∧
      toField Q.x = (toModelPoint P).x / (toModelPoint P).z ∧
      toField Q.y = (toModelPoint P).y / (toModelPoint P).z :=
  rust_edwards_to_affine_spec P hp.1

private theorem annihilated_add (n : Nat) (a b : EdwardsGroup)
    (ha : n • a = 0) (hb : n • b = 0) : n • (a + b) = 0 := by
  rw [nsmul_add, ha, hb, zero_add]

private theorem annihilated_neg (n : Nat) (a : EdwardsGroup) (ha : n • a = 0) :
    n • (-a) = 0 := by
  rw [smul_neg, ha, neg_zero]

private theorem annihilated_smul (n k : Nat) (a : EdwardsGroup) (ha : n • a = 0) :
    n • (k • a) = 0 := by
  rw [smul_comm n k, ha, smul_zero]

private theorem bind_return {α : Type} (r : Result α) : Std.bind r Result.ok = r :=
  Aeneas.Std.bind_pure r

theorem rust_subgroup_add_spec (P Q : edwards.SubgroupPoint) (hp : InSubgroup P) (hq : InSubgroup Q) :
    ∃ R, edwards.SubgroupPoint.add P Q = ok R ∧ InSubgroup R ∧
      toModelPoint R = add (toModelPoint P) (toModelPoint Q) := by
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_add_onCurve P Q hp.1 hq.1
  have eq : rustClass R hR = rustClass P hp.1 + rustClass Q hq.1 :=
    (pointClass_eq_of_eq lR hR.2 (add_complete hp.1.2 hq.1.2)).trans (pointClass_add hp.1.2 hq.1.2)
  refine ⟨R, by simp only [edwards.SubgroupPoint.add, eR, bind_ok], (inSubgroup_iff R hR).mpr ?_, lR⟩
  exact (congrArg (fun V : EdwardsGroup => nL • V) eq).trans
    (annihilated_add nL _ _ ((inSubgroup_iff P hp.1).mp hp) ((inSubgroup_iff Q hq.1).mp hq))

theorem rust_subgroup_double_spec (P : edwards.SubgroupPoint) (hp : InSubgroup P) :
    ∃ R, edwards.SubgroupPoint.double P = ok R ∧ InSubgroup R ∧
      toModelPoint R = double (toModelPoint P) := by
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_double_onCurve P hp.1
  have eq : rustClass R hR = (2 : Nat) • rustClass P hp.1 :=
    (pointClass_eq_of_eq lR hR.2 (double_complete hp.1.2)).trans (pointClass_double hp.1.2)
  refine ⟨R, by simp only [edwards.SubgroupPoint.double, eR, bind_ok], (inSubgroup_iff R hR).mpr ?_, lR⟩
  have h := (inSubgroup_iff P hp.1).mp hp
  exact (congrArg (fun V : EdwardsGroup => nL • V) (eq.trans (two_nsmul _))).trans
    (annihilated_add nL _ _ h h)

theorem rust_subgroup_neg_spec (P : edwards.SubgroupPoint) (hp : InSubgroup P) :
    ∃ R, edwards.SubgroupPoint.neg P = ok R ∧ InSubgroup R ∧
      toModelPoint R = neg (toModelPoint P) := by
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_neg_onCurve P hp.1
  have eq : rustClass R hR = -rustClass P hp.1 :=
    (pointClass_eq_of_eq lR hR.2 (neg_onCurve hp.1.2)).trans (pointClass_neg hp.1.2)
  refine ⟨R, by simp only [edwards.SubgroupPoint.neg,
    edwards.ExtendedPoint.Insts.CoreOpsArithNegExtendedPoint.neg, eR, bind_ok],
    (inSubgroup_iff R hR).mpr ?_, lR⟩
  exact (congrArg (fun V : EdwardsGroup => nL • V) eq).trans
    (annihilated_neg nL _ ((inSubgroup_iff P hp.1).mp hp))

theorem rust_subgroup_sub_spec (P Q : edwards.SubgroupPoint) (hp : InSubgroup P) (hq : InSubgroup Q) :
    ∃ R, edwards.SubgroupPoint.sub P Q = ok R ∧ InSubgroup R ∧
      toModelPoint R = add (toModelPoint P) (neg (toModelPoint Q)) := by
  obtain ⟨N, eN, hN, lN⟩ := rust_subgroup_neg_spec Q hq
  obtain ⟨R, eR, hR, lR⟩ := rust_subgroup_add_spec P N hp hN
  have negCall : edwards.ExtendedPoint.neg Q = ok N := by
    simpa only [edwards.SubgroupPoint.neg, edwards.ExtendedPoint.Insts.CoreOpsArithNegExtendedPoint.neg,
      bind_return] using eN
  have addCall : edwards.ExtendedPoint.add P N = ok R := by
    simpa only [edwards.SubgroupPoint.add, bind_return] using eR
  exact ⟨R, by simp only [edwards.SubgroupPoint.sub, edwards.ExtendedPoint.sub, negCall, addCall, bind_ok],
    hR, by rw [lR, lN]⟩

theorem rust_subgroup_is_torsion_free_spec (P : edwards.SubgroupPoint) (hp : InSubgroup P) :
    edwards.ExtendedPoint.is_torsion_free P = ok 1#u8 := by
  obtain ⟨c, e, test, _⟩ := rust_edwards_is_torsion_free_spec P hp.1
  rw [e, test.mpr hp.2]

theorem pointClass_rust_double (P D : Point) (hp : OnCurveRust P) (hd : OnCurveRust D)
    (e : toModelPoint D = Solidus416Math.Liquidus416.double (toModelPoint P)) :
    rustClass D hd = (2 : Int) • rustClass P hp := by
  change rustClass D hd = ((2 : Nat) : Int) • rustClass P hp
  rw [natCast_zsmul]
  simpa only [rustClass, e] using pointClass_double hp.2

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

private theorem read_bit_value (n i : Nat) :
    (n.testBit i).toNat = unsignedDigit n 2 i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold unsignedDigit
  have h : n / 2^i % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases e : n / 2^i % 2 = 1
  · simp [e]
  · have e0 : n / 2^i % 2 = 0 := by omega
    simp [e0]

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

private theorem byte_bits_nat (bytes : Array U8 52#usize) :
    readDigits 256 (fun i => bytes.val[i]!.val) 52 = bytesToNat bytes := by
  unfold bytesToNat
  simp only [Array.getElem!_Nat_eq, show (52#usize).val = 52 from rfl]
  have eq (k : Nat) : readDigits 256 (fun i => bytes.val[i]!.val) k =
      leDigits 256 k (fun i => bytes.val[i]!.val) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [readDigits, ih, leDigits_append 256 k 1]
      simp only [leDigits, Nat.mul_zero, Nat.add_zero]
  exact eq 52

def bitByte (b : Bool) : U8 := UScalar.cast_fromBool .U8 b

theorem bitByte_binary (b : Bool) : bitByte b = 0#u8 ∨ bitByte b = 1#u8 := by
  cases b <;> decide

theorem bitByte_xor (b c : Bool) :
    bitByte b ^^^ bitByte c = bitByte (Bool.xor b c) := by
  cases b <;> cases c <;> decide

theorem bitByte_not (b : Bool) : bitByte b ^^^ 1#u8 = bitByte (!b) := by
  cases b <;> decide

theorem bitByte_and (a : U8) (i : Nat) (h : a.val &&& 1 = i % 2) :
    a &&& 1#u8 = bitByte (decide (i % 2 = 1)) := by
  apply UScalar.eq_of_val_eq
  change a.val &&& 1 = (bitByte _).val
  rw [h, bitByte, UScalar.cast_fromBool_val_eq]
  have hi := Nat.mod_lt i (by decide : 0 < 2)
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with e | e <;> simp [e]

private theorem read_byte_bit (bytes : Array U8 52#usize) (bit : Usize) (h : bit.val < 416) :
    (do
      let index ← bit >>> 3#i32
      let a ← Array.index_usize bytes index
      let x ← a >>> (bit &&& 7#usize)
      ok (x &&& 1#u8)) = ok (bitByte (byteBit bytes bit.val)) := by
  obtain ⟨index, eIndex, nIndex, _⟩ := spec_exists
    (Usize.ShiftRight_IScalar_spec bit 3#i32 (by decide) (by
      have h := System.Platform.le_numBits
      change 3 < (System.Platform.numBits : Int)
      omega))
  have ni : index.val = bit.val / 8 := nIndex.trans (Nat.shiftRight_eq_div_pow ..)
  let shift := bit &&& 7#usize
  have ns : shift.val = bit.val % 8 := Nat.and_two_pow_sub_one_eq_mod bit.val 3
  have ii : index.val < 52 := by omega
  obtain ⟨x, ex, lx, _⟩ := spec_exists
    (U8.ShiftRight_spec bytes[index.val]! shift (by omega))
  simp only [eIndex, index_ok bytes index ii, bind_ok]
  change (do let x ← bytes[index.val]! >>> shift; ok (x &&& 1#u8)) = _
  rw [ex, bind_tc_ok]
  congr 1
  rw [byteBit, Nat.testBit_eq_decide_div_mod_eq, ← ni, ← ns, ← Array.getElem!_Nat_eq]
  apply bitByte_and
  rw [Nat.and_one_is_mod, lx, Nat.shiftRight_eq_div_pow]

private theorem byte_testBit (bytes : Array U8 52#usize) (i : Nat) (hi : i < 416) :
    (bytesToNat bytes).testBit i = (bytes[i/8]!.val).testBit (i%8) := by
  rw [← byte_bits_nat]
  simp only [Array.getElem!_Nat_eq]
  exact readDigits_bit 8 (by decide) (fun k => bytes.val[k]!.val)
    (fun k => bytes.val[k]!.bv.isLt) 52 i hi

private theorem byte_bit_value (bytes : Array U8 52#usize) (i : Nat) (hi : i < 416) :
    (byteBit bytes i).toNat = bytesToNat bytes / 2^i % 2 := by
  have e : (bytesToNat bytes).testBit i = byteBit bytes i := by
    simpa only [byteBit, Array.getElem!_Nat_eq] using byte_testBit bytes i hi
  rw [← e]
  exact read_bit_value _ _

private theorem select_odd_loop (odd : Array Cached 16#usize) (mag : U8)
    (hm : mag.val / 2 < 16) (A : Cached)
    (i : Usize) (hi : i.val ≤ 16) (selected : mag.val / 2 < i.val → A = odd[mag.val/2]!) :
    edwards.ExtendedPoint.mul_scalar_loop0_loop0 ⟨odd⟩ mag A i =
      ok odd[mag.val/2]! := by
  by_cases h : i.val < 16
  · obtain ⟨j, ej, nj, _⟩ := spec_exists
      (U8.ShiftRight_IScalar_spec mag 1#i32 (by decide) (by decide))
    have jm : j.val = mag.val / 2 := nj.trans (Nat.shiftRight_eq_div_pow ..)
    let k := UScalar.cast .U8 i
    have kv : k.val = i.val := by
      change (UScalar.cast .U8 i).val = _
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change i.val < 256; omega)
    let flag := decide (j = k)
    let R := if flag then odd[i.val]! else A
    have eR := cached_select_spec A odd[i.val]! flag
    have ec : choiceOfBool flag = (if j = k then 1#u8 else 0#u8) := by
      simp only [choiceOfBool, flag, decide_eq_true_eq]
    let i' := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have step : i + 1#usize = ok i' := next_index _ _ _
    have next : mag.val/2 < i'.val → R = odd[mag.val/2]! := by
      intro hl
      by_cases eq : j = k
      · have ni : mag.val / 2 = i.val := by rw [← jm, eq, kv]
        simp only [R, flag, eq, decide_true, ite_true, ni]
      · have ni : mag.val / 2 ≠ i.val := by
          intro he
          exact eq (UScalar.eq_of_val_eq (jm.trans (he.trans kv.symm)))
        simp only [R, flag, eq, decide_false, Bool.false_eq_true, ite_false,
          selected (by change mag.val/2 < i.val+1 at hl; omega)]
    have tail := select_odd_loop odd mag hm R i' (by change i.val+1 ≤ 16; omega) next
    unfold edwards.ExtendedPoint.mul_scalar_loop0_loop0 at tail ⊢
    apply loop_next (y := (R, i')) _ tail
    simp only [edwards.ExtendedPoint.mul_scalar_loop0_loop0.body, show i < 16#usize from h,
      ite_true,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, index_ok odd i h, ej, lift, bind_ok, step,
      U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq,
      subtle.ConditionallySelectable.conditional_assign.default]
    change (do
      let r ← edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable.conditional_select A odd[i.val]!
        (if j = k then 1#u8 else 0#u8)
      ok (cont (r, i'))) = _
    rw [← ec, eR, bind_tc_ok]
  · have eq := selected (by omega)
    rw [← eq]
    unfold edwards.ExtendedPoint.mul_scalar_loop0_loop0
    apply loop_last
    simp only [edwards.ExtendedPoint.mul_scalar_loop0_loop0.body, show ¬ i < 16#usize from h, ite_false]
termination_by 16-i.val
decreasing_by change 16-(i.val+1) < 16-i.val; omega

private theorem scalar_projective_doubles (A : Projective) (hA : OnCurveProjective A) (i : Usize) (hi : i.val ≤ 5) :
    ∃ R, edwards.ExtendedPoint.mul_scalar_loop0_loop1 ⟨A⟩ i = ok ⟨R⟩ ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = (2^(5-i.val) : Int) • projectiveClass A hA := by
  by_cases h : i.val < 5
  · obtain ⟨D, eD, hD, lD⟩ := projective_double_class A hA
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have ej : i + 1#usize = ok j := next_index _ _ _
    obtain ⟨R, eR, hR, lR⟩ := scalar_projective_doubles D hD j (by change i.val+1 ≤ 5; omega)
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.ExtendedPoint.mul_scalar_loop0_loop1 at eR ⊢
      apply loop_next (y := (zeroize.Zeroizing.mk D,j)) _ eR
      simp only [edwards.ExtendedPoint.mul_scalar_loop0_loop1.body, edwards.WINDOW_BITS.eq_def, show i < 5#usize from h, ite_true,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, eD, ej, bind_ok]
      rfl
    · rw [lR, lD, smul_smul, ← pow_succ,
        show 5-j.val+1 = 5-i.val by change 5-(i.val+1)+1 = 5-i.val; omega]
  · refine ⟨A, ?_, hA, by rw [show 5-i.val = 0 by omega, pow_zero, one_zsmul]⟩
    unfold edwards.ExtendedPoint.mul_scalar_loop0_loop1
    apply loop_last
    simp only [edwards.ExtendedPoint.mul_scalar_loop0_loop1.body, edwards.WINDOW_BITS.eq_def, show ¬ i < 5#usize from h, ite_false]
termination_by 5-i.val
decreasing_by change 5-(i.val+1) < 5-i.val; omega

private def encodedRadixDigit (b : U8) (s : U8) : U8 :=
  core.num.U8.wrapping_sub (b ||| 1#u8) (UScalar.mk ((s ^^^ 1#u8).bv <<< (5 : Nat)))

private def signedRadixDigit (x : Nat) (s : Nat) : Int := (x : Int) + (1 - (x%2 : Nat) : Int) - 32*(1 - (s : Int))

private def digitSign (d : U8) : U8 := UScalar.mk (d.bv >>> (7 : Nat))
private def digitMagnitude (d : U8) : U8 :=
  core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 (digitSign d)) (digitSign d)

private theorem signed_radix8 (b s : U8) (hb : b.val < 32) (hs : s.val < 2) :
    (s ^^^ 1#u8) <<< edwards.WINDOW_BITS = ok (UScalar.mk ((s ^^^ 1#u8).bv <<< (5 : Nat))) ∧
    (encodedRadixDigit b s >>> 7#i32) = ok (digitSign (encodedRadixDigit b s)) ∧
    (encodedRadixDigit b 1#u8 = b ||| 1#u8) ∧
    let d := encodedRadixDigit b s
    let m := digitMagnitude d
    let c := digitSign d
    m.val < 32 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
      (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = signedRadixDigit b.val s.val := by
  refine ⟨by rw [edwards.WINDOW_BITS.eq_def]; rfl, rfl, ?_⟩
  let window (i : Fin 32) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 32 < 256))
  let bit (i : Fin 2) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 2 < 256))
  have certificate : ∀ (i : Fin 32) (j : Fin 2),
      let b := window i
      let s := bit j
      (encodedRadixDigit b 1#u8 = b ||| 1#u8) ∧
      let d := encodedRadixDigit b s
      let m := digitMagnitude d
      let c := digitSign d
      m.val < 32 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
        (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = signedRadixDigit b.val s.val := by
    decide +kernel
  have be : window ⟨b.val,hb⟩ = b := UScalar.eq_of_val_eq rfl
  have se : bit ⟨s.val,hs⟩ = s := UScalar.eq_of_val_eq rfl
  simpa only [be, se] using certificate ⟨b.val,hb⟩ ⟨s.val,hs⟩


private theorem choice_from_bit (s : U8) (h : s = 0#u8 ∨ s = 1#u8) :
    subtle.Choice.Insts.CoreConvertFromU8.from s = ok s := by
  rcases h with rfl | rfl <;> rfl

private theorem select_radix_term (P : Point) (hP : OnCurveRust P)
    (odd : Array Cached 16#usize) (ho : OddTable P hP odd 16)
    (b s : U8) (hb : b.val < 32) (hs : s.val < 2) :
    let d := encodedRadixDigit b s
    ∃ R, (do
      let sign ← d >>> 7#i32
      let magnitude := core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 sign) sign
      let initial ← edwards.ProjectiveNiels.IDENTITY
      let multiple ← edwards.ExtendedPoint.mul_scalar_loop0_loop0 ⟨odd⟩ magnitude initial 0#usize
      let negative ← edwards.ProjectiveNiels.neg multiple
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from sign
      subtle.ConditionallySelectable.conditional_assign.default
        edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable multiple negative choice) = ok R ∧
      CachedClass R (signedRadixDigit b.val s.val • rustClass P hP) := by
  let d := encodedRadixDigit b s
  let m := digitMagnitude d
  let c := digitSign d
  obtain ⟨_, ec, _, hm, parity, bit, coeff⟩ := signed_radix8 b s hb hs
  have mi : m.val/2 < 16 := by change m.val < 32 at hm; omega
  obtain ⟨I, eI, _⟩ := cached_identity_spec
  have sel := select_odd_loop odd m mi I 0#usize (by decide)
    (fun h => (Nat.not_lt_zero _ h).elim)
  let Q := odd[m.val/2]!
  have hQ := ho _ mi
  have nc : 2*(m.val/2)+1 = m.val := by change m.val % 2 = 1 at parity; omega
  have nQ : CachedClass Q ((m.val : Int) • rustClass P hP) := by
    rw [natCast_zsmul, ← nc]
    exact hQ
  obtain ⟨N, eN, hN⟩ := cached_neg_class Q nQ
  change c = 0#u8 ∨ c = 1#u8 at bit
  change (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) =
    signedRadixDigit b.val s.val at coeff
  have eT : edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable.conditional_select
      Q N c = ok (if c = 0#u8 then Q else N) := by
    rcases bit with z | o
    · rw [ite_eq_left z, z]
      exact cached_select_spec Q N false
    · rw [o, ite_eq_right (show (1#u8 : U8) ≠ 0#u8 by decide)]
      exact cached_select_spec Q N true
  refine ⟨if c = 0#u8 then Q else N, ?_, ?_⟩
  · change (do
      let sign ← d >>> 7#i32
      let magnitude := core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 sign) sign
      let initial ← edwards.ProjectiveNiels.IDENTITY
      let multiple ← edwards.ExtendedPoint.mul_scalar_loop0_loop0 ⟨odd⟩ magnitude initial 0#usize
      let negative ← edwards.ProjectiveNiels.neg multiple
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from sign
      edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable.conditional_select
        multiple negative choice) = _
    change d >>> 7#i32 = ok c at ec
    rw [ec, bind_tc_ok, eI, bind_tc_ok]
    change (do
      let multiple ← edwards.ExtendedPoint.mul_scalar_loop0_loop0 ⟨odd⟩ m I 0#usize
      let negative ← edwards.ProjectiveNiels.neg multiple
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from c
      edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable.conditional_select
        multiple negative choice) = _
    rw [sel, bind_tc_ok]
    change (do
      let negative ← edwards.ProjectiveNiels.neg Q
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from c
      edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable.conditional_select Q negative choice) = _
    rw [eN, bind_tc_ok, choice_from_bit c bit, bind_tc_ok, eT]
  · rw [← coeff]
    by_cases z : c = 0#u8
    · rwa [ite_eq_left z, ite_eq_left z]
    · rw [ite_eq_right z, ite_eq_right z, neg_zsmul]
      exact hN

private def radixPrefix (n w : Nat) : Int :=
  if w < 83 then (n/32^w : Nat) + (1 - (n/32^w%2 : Nat) : Int) else 0

private theorem radix_prefix_step (n w : Nat) (hn : n < 32^83) (hw : w < 83) :
    radixPrefix n w = 32 * radixPrefix n (w+1) +
      signedRadixDigit (n / 32^w % 32) (if w = 82 then 1 else n / 32^(w+1) % 2) := by
  have more : n / 32^(w+1) = n / 32^w / 32 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have mass := Nat.mod_add_div (n / 32^w) 32
  have parity : n / 32^w % 32 % 2 = n / 32^w % 2 := Nat.mod_mod_of_dvd _ (by decide)
  by_cases last : w = 82
  · subst w
    have hi : n / 32^83 = 0 := Nat.div_eq_of_lt hn
    simp only [radixPrefix, show 82 < 83 by decide, show ¬ 82+1 < 83 by decide, ite_true,
      ite_false, signedRadixDigit, parity]
    change n / 32^(82+1) = 0 at hi
    rw [more] at hi
    omega
  · simp only [radixPrefix, hw, show w+1 < 83 by omega, ite_true, last, ite_false,
      signedRadixDigit, parity, more]
    omega

private theorem scalar_chunk_window (bytes : Array U8 52#usize) (bit : Nat) (hb : bit+5 ≤ 416)
    (chunk : Nat) (hc : chunk = bytes[bit/8]!.val |||
      (if bit/8+1 < 52 then bytes[bit/8+1]!.val <<< 8 else 0)) :
    (chunk >>> (bit%8)) % 32 = bytesToNat bytes / 2^bit % 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((chunk >>> (bit%8)) % 2^5).testBit i = (bytesToNat bytes / 2^bit % 2^5).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < 5
  · simp only [h, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    rw [Nat.testBit_shiftRight, hc, Nat.testBit_or, byte_testBit bytes (i+bit) (by omega)]
    by_cases low : bit%8+i < 8
    · rw [show (i+bit)/8 = bit/8 by omega, show (i+bit)%8 = bit%8+i by omega]
      have zero : (if bit/8+1 < 52 then bytes[bit/8+1]!.val <<< 8 else 0).testBit
          (bit%8+i) = false := by
        split
        · rw [Nat.testBit_shiftLeft]
          simp only [show ¬ 8 ≤ bit%8+i by omega, decide_false, Bool.false_and]
        · exact Nat.zero_testBit _
      rw [zero, Bool.or_false]
    · have cross : bit/8+1 < 52 := by omega
      rw [show (i+bit)/8 = bit/8+1 by omega, show (i+bit)%8 = bit%8+i-8 by omega]
      have zero : (bytes[bit/8]!.val).testBit (bit%8+i) = false :=
        Nat.testBit_lt_two_pow ((bytes[bit/8]!.bv.isLt : bytes[bit/8]!.val < 2^8).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [zero, Bool.false_or, ite_eq_left cross, Nat.testBit_shiftLeft]
      simp only [show 8 ≤ bit%8+i by omega, decide_true, Bool.true_and]
  · simp [h]

private theorem read_radix_window (bytes : Array U8 52#usize) (bit : Usize) (hb : bit.val+5 ≤ 416) :
    ∃ unsigned : U8, (do
      let byte ← bit >>> 3#i32
      let low ← Array.index_usize bytes byte
      let chunk := core.convert.num.FromU16U8.from low
      let next ← byte + 1#usize
      let both ← if next < edwards.BYTE_LEN then do
        let high ← Array.index_usize bytes next
        let hi ← core.convert.num.FromU16U8.from high <<< 8#i32
        ok (chunk ||| hi)
      else ok chunk
      let bits ← both >>> (bit &&& 7#usize)
      ok (UScalar.cast .U8 bits &&& 31#u8)) = ok unsigned ∧
      unsigned.val = bytesToNat bytes / 2^bit.val % 32 := by
  obtain ⟨byte, eByte, nByte, _⟩ := spec_exists
    (Usize.ShiftRight_IScalar_spec bit 3#i32 (by decide) (by
      have h := System.Platform.le_numBits
      change 3 < (System.Platform.numBits : Int)
      omega))
  have nb : byte.val = bit.val/8 := nByte.trans (Nat.shiftRight_eq_div_pow ..)
  have bb : byte.val < 52 := by omega
  let next := Usize.ofNat (byte.val+1) (by change _ ≤ 4294967295; omega)
  have nn : next.val = bit.val/8+1 := by change byte.val+1 = _; rw [nb]
  have en : byte + 1#usize = ok next := next_index _ _ _
  let chunk := core.convert.num.FromU16U8.from bytes[byte.val]!
  have nc : chunk.val = bytes[bit.val/8]!.val := by
    simp only [chunk, core.convert.num.FromU16U8.from_val_eq, nb]
  obtain ⟨both, eBoth, nBoth⟩ : ∃ both,
      (if next < edwards.BYTE_LEN then do
        let high ← Array.index_usize bytes next
        let hi ← core.convert.num.FromU16U8.from high <<< 8#i32
        ok (chunk ||| hi)
      else ok chunk) = ok both ∧
      both.val = bytes[bit.val/8]!.val |||
        (if bit.val/8+1 < 52 then bytes[bit.val/8+1]!.val <<< 8 else 0) := by
    rw [edwards.BYTE_LEN.eq_def]
    by_cases inside : next.val < 52
    · obtain ⟨hi, eHi, nHi, _⟩ := spec_exists (U16.ShiftLeft_IScalar_spec
        (core.convert.num.FromU16U8.from bytes[next.val]!) 8#i32 (by decide) (by decide))
      have highBound : bytes[next.val]!.val <<< 8 < 2^16 := by
        rw [Nat.shiftLeft_eq]
        have bound : bytes[next.val]!.val < 256 := bytes[next.val]!.bv.isLt
        omega
      refine ⟨chunk ||| hi, by simp only [show next < 52#usize from inside, ite_true,
        index_ok bytes next inside, eHi, bind_ok], ?_⟩
      change chunk.val ||| hi.val = _
      rw [nc, nHi, core.convert.num.FromU16U8.from_val_eq,
        show U16.size = 2^16 by simp [U16.size,U16.numBits],
        show (8#i32).toNat = 8 from rfl, Nat.mod_eq_of_lt highBound,
        nn, ite_eq_left (nn ▸ inside)]
    · exact ⟨chunk, ite_eq_right (show ¬ next < 52#usize from inside),
        by rw [nc, ite_eq_right (nn ▸ inside), Nat.or_zero]⟩
  let shift := bit &&& 7#usize
  have ns : shift.val = bit.val%8 := Nat.and_two_pow_sub_one_eq_mod bit.val 3
  obtain ⟨bits, eBits, nBits, _⟩ := spec_exists (U16.ShiftRight_spec both shift (by omega))
  refine ⟨UScalar.cast .U8 bits &&& 31#u8, ?_, ?_⟩
  · simp only [eByte, index_ok bytes byte bb, en, bind_ok,
      ← show chunk = core.convert.num.FromU16U8.from bytes[byte.val]! from rfl,
      eBoth, ← show shift = bit &&& 7#usize from rfl, eBits]
  · change (UScalar.cast .U8 bits).val &&& 31 = _
    rw [Nat.and_two_pow_sub_one_eq_mod _ 5, UScalar.cast_val_eq,
      show (2 ^ UScalarTy.U8.numBits : Nat) = 256 from rfl,
      Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 256), nBits, ns]
    exact scalar_chunk_window bytes bit.val hb _ nBoth

private theorem scalar_radix_step (P A : Point) (hP : OnCurveRust P)
    (hA : OnCurveRust A) (odd : Array Cached 16#usize) (ho : OddTable P hP odd 16)
    (bytes : Array U8 52#usize) (scratch : Projective) (w : Usize)
    (hw : w.val ≤ 83) (wp : w.val ≠ 0) :
    ∃ j R scratch', j.val = w.val-1 ∧
      edwards.ExtendedPoint.mul_scalar_loop0.body 83#usize ⟨odd⟩ ⟨bytes⟩ ⟨A⟩ ⟨scratch⟩ w =
        ok (cont (zeroize.Zeroizing.mk R,zeroize.Zeroizing.mk scratch',j)) ∧
      ∃ hR : OnCurveRust R,
        rustClass R hR = (if j = 0#usize then (1 : Int) else 32) •
          (rustClass A hA + signedRadixDigit (bytesToNat bytes / 32^j.val % 32)
            (if j.val = 82 then 1 else bytesToNat bytes / 32^(j.val+1) % 2) • rustClass P hP) := by
  let j := Usize.ofNatCore (w.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.bv.isLt)
  have nj : j.val = w.val-1 := rfl
  have ej : w - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ w.val; omega)
  let bit := Usize.ofNat (5*j.val) (by change _ ≤ 4294967295; omega)
  have nBit : bit.val = 5*j.val := rfl
  have eBit : j * 5#usize = ok bit := by
    rw [mul_index j 5#usize (by change j.val*5 ≤ 4294967295; omega)]
    exact congrArg ok (UScalar.eq_of_val_eq (by change j.val*5 = 5*j.val; omega))
  obtain ⟨u, eu, nu⟩ := read_radix_window bytes bit (by omega)
  rw [nBit, pow_mul] at nu
  change u.val = bytesToNat bytes / 32^j.val % 32 at nu
  have hu : u.val < 32 := nu ▸ Nat.mod_lt _ (by decide)
  obtain ⟨low, eDigit, nLow, hLow⟩ : ∃ low : U8,
      (if j = 82#usize then ok (u ||| 1#u8) else do
        let next ← bit + edwards.WINDOW_BITS
        let v ← (do let k ← next >>> 3#i32
                    let b ← Array.index_usize bytes k
                    let x ← b >>> (next &&& 7#usize)
                    ok (x &&& 1#u8))
        let adjust ← (v ^^^ 1#u8) <<< edwards.WINDOW_BITS
        ok (core.num.U8.wrapping_sub (u ||| 1#u8) adjust)) = ok (encodedRadixDigit u low) ∧
      low.val = (if j.val = 82 then 1 else bytesToNat bytes / 32^(j.val+1) % 2) ∧
      low.val < 2 := by
    by_cases top : j = 82#usize
    · exact ⟨1#u8, by rw [ite_eq_left top, (signed_radix8 u 1#u8 hu (by decide)).2.2.1],
        by rw [top]; rfl, by decide⟩
    · have notTop : j.val ≠ 82 := fun e => top (UScalar.eq_of_val_eq e)
      let next := Usize.ofNat (bit.val+5) (by change _ ≤ 4294967295; omega)
      have en : bit + edwards.WINDOW_BITS = ok next := by
        rw [edwards.WINDOW_BITS.eq_def]
        exact next_index _ _ _
      let v := bitByte (byteBit bytes next.val)
      have nextBound : next.val < 416 := by change bit.val+5 < 416; omega
      have ev := read_byte_bit bytes next nextBound
      have nv : v.val = bytesToNat bytes / 32^(j.val+1) % 2 := by
        rw [show v.val = (byteBit bytes next.val).toNat from UScalar.cast_fromBool_val_eq _ _,
          byte_bit_value bytes next.val nextBound]
        change bytesToNat bytes / 2^(bit.val+5) % 2 = _
        rw [nBit, ← Nat.mul_succ, pow_mul]
        rfl
      have hv : v.val < 2 := nv ▸ Nat.mod_lt _ (by decide)
      refine ⟨v, ?_, by rw [ite_eq_right notTop, nv], hv⟩
      rw [ite_eq_right top]
      simp only [en, ev, bind_ok]
      change (do
        let adjust ← (v ^^^ 1#u8) <<< edwards.WINDOW_BITS
        ok (core.num.U8.wrapping_sub (u ||| 1#u8) adjust)) = _
      simp only [(signed_radix8 u v hu hv).1, bind_tc_ok, encodedRadixDigit]
  obtain ⟨T, eT, hT⟩ := select_radix_term P hP odd ho u low hu hLow
  obtain ⟨R, scratch', eR, hR, lR⟩ : ∃ R scratch',
      (if j = 0#usize then do
        let S ← edwards.ExtendedPoint.add_cached A T
        ok (S, scratch)
      else do
        let Q ← edwards.ExtendedPoint.add_to_projective A T
        let D ← edwards.ExtendedPoint.mul_scalar_loop0_loop1 ⟨Q⟩ 1#usize
        let S ← edwards.ProjectivePoint.double_to_extended D.value
        ok (S, D.value)) = ok (R,scratch') ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (if j = 0#usize then (1 : Int) else 32) •
        (rustClass A hA + signedRadixDigit u.val low.val • rustClass P hP) := by
    by_cases last : j = 0#usize
    · obtain ⟨R,eR,hR,lR⟩ := add_cached_class A T hA hT
      exact ⟨R, scratch, by simp only [last, ite_true, eR, bind_ok], hR,
        by rw [ite_eq_left last, one_zsmul]; exact lR⟩
    · obtain ⟨Q,eQ,hQ,lQ⟩ := add_to_projective_class A T hA hT
      obtain ⟨D,eD,hD,lD⟩ := scalar_projective_doubles Q hQ 1#usize (by decide)
      obtain ⟨R,eR,hR,lR⟩ := projective_double_to_extended_class D hD
      exact ⟨R, D, by simp only [last, ite_false, eQ, eD, eR, bind_ok], hR,
        by rw [ite_eq_right last, lR, lD, lQ, smul_smul]; rfl⟩
  refine ⟨j,R,scratch',nj,?_,hR,by rw [lR,nu,nLow]⟩
  have wn : w ≠ 0#usize := fun e => wp (congrArg UScalar.val e)
  have top : 83#usize - 1#usize = ok 82#usize := sub_ok _ _ (by decide)
  simp only [edwards.ExtendedPoint.mul_scalar_loop0.body,
    ite_eq_left (bne_iff_ne.mpr wn), ej, edwards.WINDOW_BITS.eq_def, eBit,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, lift]
  let read : Result U8 := do
    let byte ← bit >>> 3#i32
    let low ← Array.index_usize bytes byte
    let chunk := core.convert.num.FromU16U8.from low
    let next ← byte + 1#usize
    let both ← if next < edwards.BYTE_LEN then do
      let high ← Array.index_usize bytes next
      let hi ← core.convert.num.FromU16U8.from high <<< 8#i32
      ok (chunk ||| hi)
    else ok chunk
    let bits ← both >>> (bit &&& 7#usize)
    ok (UScalar.cast .U8 bits &&& 31#u8)
  let digit (u : U8) : Result U8 := if j = 82#usize then ok (u ||| 1#u8) else do
    let next ← bit + edwards.WINDOW_BITS
    let v ← (do let k ← next >>> 3#i32
                let b ← Array.index_usize bytes k
                let x ← b >>> (next &&& 7#usize)
                ok (x &&& 1#u8))
    let adjust ← (v ^^^ 1#u8) <<< edwards.WINDOW_BITS
    ok (core.num.U8.wrapping_sub (u ||| 1#u8) adjust)
  let select (d : U8) : Result Cached := do
    let sign ← d >>> 7#i32
    let magnitude := core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 sign) sign
    let initial ← edwards.ProjectiveNiels.IDENTITY
    let multiple ← edwards.ExtendedPoint.mul_scalar_loop0_loop0 ⟨odd⟩ magnitude initial 0#usize
    let negative ← edwards.ProjectiveNiels.neg multiple
    let choice ← subtle.Choice.Insts.CoreConvertFromU8.from sign
    subtle.ConditionallySelectable.conditional_assign.default
      edwards.ProjectiveNiels.Insts.SubtleConditionallySelectable multiple negative choice
  let update (T : Cached) : Result (Point × Projective) :=
    if j = 0#usize then do
      let S ← edwards.ExtendedPoint.add_cached A T
      ok (S, scratch)
    else do
      let Q ← edwards.ExtendedPoint.add_to_projective A T
      let D ← edwards.ExtendedPoint.mul_scalar_loop0_loop1 ⟨Q⟩ 1#usize
      let S ← edwards.ProjectivePoint.double_to_extended D.value
      ok (S, D.value)
  let pack (S : Point × Projective) :
      ControlFlow (zeroize.Zeroizing Point × zeroize.Zeroizing Projective × Usize) (zeroize.Zeroizing Point) :=
    cont (⟨S.1⟩, ⟨S.2⟩, j)
  have er : read = ok u := eu
  have ed : digit u = ok (encodedRadixDigit u low) := eDigit
  have es : select (encodedRadixDigit u low) = ok T := eT
  have eup : update T = ok (R,scratch') := eR
  calc
    _ = (do
      let u ← read
      let d ← digit u
      let T ← select d
      let S ← update T
      ok (pack S)) := by
        simp only [read, digit, select, update, pack, edwards.WINDOW_BITS.eq_def,
          top, Aeneas.Std.bind_assoc, bind_ok,
          subtle.ConditionallySelectable.conditional_assign.default]
        by_cases last : j = 0#usize <;>
          simp only [last, ite_true, ite_false, Aeneas.Std.bind_assoc, bind_ok] <;> rfl
    _ = _ := by
      simp only [er, ed, es, eup, bind_ok, pack]

private theorem scalar_radix_loop (P A : Point) (hP : OnCurveRust P)
    (hA : OnCurveRust A) (odd : Array Cached 16#usize) (ho : OddTable P hP odd 16)
    (bytes : Array U8 52#usize) (m : Nat) (bm : m < 32^83)
    (bytesVal : bytesToNat bytes = m) (scratch : Projective) (w : Usize) (hw : w.val ≤ 83)
    (invariant : rustClass A hA = (if w = 0#usize then (1 : Int) else 32) •
      (radixPrefix m w.val • rustClass P hP)) :
    ∃ R, edwards.ExtendedPoint.mul_scalar_loop0 83#usize ⟨odd⟩ ⟨bytes⟩ ⟨A⟩ ⟨scratch⟩ w = ok ⟨R⟩ ∧
      ∃ hR : OnCurveRust R, rustClass R hR = radixPrefix m 0 • rustClass P hP := by
  by_cases z : w.val = 0
  · have eq : w = 0#usize := UScalar.eq_of_val_eq z
    subst w
    exact ⟨A, loop_last rfl, hA, by simpa only [ite_true, one_zsmul, show (0#usize).val = 0 from rfl] using invariant⟩
  · have wn : w ≠ 0#usize := fun e => z (congrArg UScalar.val e)
    obtain ⟨j, D, scratch', jv, ed, hd, ld⟩ := scalar_radix_step P A hP hA odd ho bytes scratch w hw z
    have jlt : j.val < 83 := by omega
    have next : rustClass D hd = (if j = 0#usize then (1 : Int) else 32) •
        (radixPrefix m j.val • rustClass P hP) := by
      rw [ld, invariant, ite_eq_right wn, bytesVal, smul_smul, ← add_zsmul,
        radix_prefix_step m j.val bm jlt, show j.val+1 = w.val by omega]
    obtain ⟨R, er, hr, lr⟩ := scalar_radix_loop P D hP hd odd ho bytes m bm bytesVal scratch' j (by omega) next
    exact ⟨R, loop_next ed er, hr, lr⟩
termination_by w.val
decreasing_by omega

theorem rust_edwards_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hP : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.ExtendedPoint.mul_scalar P s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨odd, eo, ho⟩ := odd_multiples_spec P hP 16#usize (by decide)
  obtain ⟨bytes, eb, lb⟩ := ScalarProofs.rust_scalar_to_bytes_spec s hs
  obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
  obtain ⟨J, _, eP⟩ := rust_projective_identity
  have eWindows : edwards.SCALAR_WINDOWS = ok 83#usize := by
    rw [edwards.SCALAR_WINDOWS.eq_def, edwards.SCALAR_BITS.eq_def, edwards.WINDOW_BITS.eq_def]
    rfl
  let m := ScalarProofs.toNatRust s
  have mlt : m < 32^83 := Nat.lt_trans hs (by decide)
  have iZero : rustClass I hI = 0 :=
    (pointClass_eq_of_eq lI hI.2 identity_onCurve).trans pointClass_identity
  obtain ⟨A, eA, hA, lA⟩ := scalar_radix_loop P I hP hI odd ho bytes m mlt lb (project J) 83#usize
    (by decide) (by
      have top : radixPrefix m (83#usize).val = 0 := rfl
      rw [iZero, top, zero_zsmul, smul_zero])
  obtain ⟨N, eN, hN, lN⟩ := rust_edwards_neg_onCurve P hP
  let b := bytes[0]!
  let c := (b &&& 1#u8) ^^^ 1#u8
  have parity : b &&& 1#u8 = bitByte (byteBit bytes 0) := by
    unfold b byteBit
    simp only [Nat.zero_div, Nat.zero_mod, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one,
      Array.getElem!_Nat_eq]
    exact bitByte_and _ _ (Nat.and_one_is_mod _)
  have cBit : c = bitByte (!byteBit bytes 0) := by
    change (b &&& 1#u8) ^^^ 1#u8 = _
    rw [parity, bitByte_not]
  have cb : c.val = 1-m%2 := by
    have e := byte_bit_value bytes 0 (by decide)
    rw [lb, pow_zero, Nat.div_one] at e
    change c.val = 1 - ScalarProofs.toNatRust s % 2
    rw [← e, cBit, bitByte, UScalar.cast_fromBool_val_eq]
    cases byteBit bytes 0 <;> rfl
  have bit : c = 0#u8 ∨ c = 1#u8 := by rw [cBit]; exact bitByte_binary _
  obtain ⟨T, eT, hT, z, o⟩ := rust_edwards_conditional_select_onCurve I N c hI hN bit
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_add_onCurve A T hA hT
  refine ⟨R, ?_, hR, ?_⟩
  · simp only [edwards.ExtendedPoint.mul_scalar, eo, eb, eI, eP, eWindows, eA,
      edwards.ExtendedPoint.Insts.CoreOpsArithNegExtendedPoint.neg, eN, index_ok bytes 0#usize (by decide),
      zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      lift, bind_ok]
    change (do
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from c
      let T' ← edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select I N choice
      edwards.ExtendedPoint.add A T') = _
    simp only [choice_from_bit c bit, eT, eR, bind_tc_ok]
  · have tval : rustClass T hT = -(c.val : Int) • rustClass P hP := by
      rcases bit with cz | co
      · have eq := z cz
        subst T
        rw [cz, iZero, show -(↑(0#u8).val : Int) = 0 from rfl, zero_zsmul]
      · have eq := o co
        subst T
        rw [co]
        change rustClass N hN = (-1 : Int) • rustClass P hP
        rw [neg_one_zsmul]
        exact (pointClass_eq_of_eq lN hN.2 _).trans (pointClass_neg hP.2)
    apply (pointClass_eq (hp := hR.2) (hq := scalarAction_onCurve m hP.2)).mp
    rw [pointClass_scalarAction]
    change rustClass R hR = m • rustClass P hP
    have addClass : rustClass R hR = rustClass A hA + rustClass T hT :=
      (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_add hA.2 hT.2)
    rw [addClass, lA, tval,
      ← add_zsmul, ← natCast_zsmul]
    have expEq : radixPrefix m 0 + -(c.val : Int) = (m : Int) := by
      simp only [radixPrefix, show 0 < 83 by decide, ite_true, pow_zero, Nat.div_one, cb]
      omega
    exact congrArg (fun d : Int => d • rustClass P hP) expEq


open private finishAdd leBytesList leBytes toLEBytes pack toLEBytes_leBytes recoverX withSign from Solidus416Math.Liquidus416

private theorem wireValue_digits (xs : List UInt8) :
    leBytesList xs = leDigits 256 xs.length (fun i => xs[i]!.toNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [leBytesList, List.length_cons, leDigits, List.getElem!_cons_zero, ih]
    apply congrArg (fun v => x.toNat + 256 * v)
    apply leDigits_congr
    intro i _
    simp only [List.getElem!_cons_succ]

private theorem wireValue_vector {len : Nat} (v : Vector UInt8 len) (f : Nat → Nat)
    (hf : ∀ i (hi : i < len), v[i].toNat = f i) :
    leBytesList v.toList = leDigits 256 len f := by
  have e := wireValue_digits v.toList
  rw [Vector.length_toList] at e
  refine e.trans (leDigits_congr 256 len ?_)
  intro i hi
  have h : i < v.toList.length := by simpa only [Vector.length_toList] using hi
  have hList := getElem!_pos v.toList i h
  have hVector := Vector.getElem_toList (xs := v) h
  exact (congrArg UInt8.toNat (hList.trans hVector)).trans (hf i hi)

private theorem wireValue_array (bs : edwards.CompressedPoint) :
    leBytesList (toByteVector bs).toList = bytesToNat bs :=
  wireValue_vector (toByteVector bs) (fun i => bs[i]!.val)
    (fun i hi => congrArg UInt8.toNat (vector_byte bs i hi))

private theorem encodedY_wire (b : Vector UInt8 52) :
    encodedY b = leBytesList b.toList % 2^415 := by
  rfl

theorem encodedY_value (bs : edwards.CompressedPoint) :
    encodedY (toByteVector bs) = bytesToNat bs % 2^415 :=
  (encodedY_wire _).trans (congrArg (fun n => n % 2^415) (wireValue_array bs))

private theorem encodedSign_wire (b : Vector UInt8 52) :
    encodedSign b = decide (2^415 ≤ leBytesList b.toList) := by rfl

theorem encodedSign_value (bs : edwards.CompressedPoint) :
    encodedSign (toByteVector bs) = decide (2^415 ≤ bytesToNat bs) :=
  (encodedSign_wire _).trans (congrArg (fun n => decide (2^415 ≤ n)) (wireValue_array bs))

private def byteTop (bs : edwards.CompressedPoint) := bs[51]!

private def clearSign (bs : edwards.CompressedPoint) : edwards.CompressedPoint :=
  bs.set 51#usize (byteTop bs &&& 127#u8)

private theorem bytes_last (bs : edwards.CompressedPoint) :
    bytesToNat bs = leDigits 256 51 (fun i => bs[i]!.val) + 256^51 * (byteTop bs).val := by
  change leDigits 256 (51+1) _ = _
  rw [leDigits_append]
  simp only [leDigits, Nat.add_zero, Nat.mul_zero, byteTop]

private theorem byteTop_mask (b : U8) : (b &&& 127#u8).val = b.val % 128 :=
  Nat.and_two_pow_sub_one_eq_mod b.val 7

private theorem clearSign_value (bs : edwards.CompressedPoint) :
    bytesToNat (clearSign bs) = encodedY (toByteVector bs) := by
  change _ = leBytesList (toByteVector bs).toList % 2^415
  rw [wireValue_array, bytes_last, bytes_last]
  have readLow : leDigits 256 51 (fun i => (clearSign bs)[i]!.val) =
      leDigits 256 51 (fun i => bs[i]!.val) := by
    apply leDigits_congr
    intro i hi
    rw [clearSign, Array.getElem!_Nat_set_ne _ _ _ _ (by change 51 ≠ i; omega)]
  rw [readLow, show byteTop (clearSign bs) = byteTop bs &&& 127#u8 from
    read_set bs 51#usize _ 51 rfl (by decide), byteTop_mask]
  have lowBound := leDigits_lt 256 51 (fun i => bs[i]!.val) (by decide)
    (fun i _ => bs[i]!.bv.isLt)
  have highBound := Nat.mod_lt (byteTop bs).val (by decide : 0 < 128)
  have mass := Nat.mod_add_div (byteTop bs).val 128
  have eq : leDigits 256 51 (fun i => bs[i]!.val) + 256^51 * (byteTop bs).val =
      leDigits 256 51 (fun i => bs[i]!.val) + 256^51 * ((byteTop bs).val % 128) +
        2^415 * ((byteTop bs).val / 128) := by
    conv_lhs => rw [← mass]
    ring
  have bound : leDigits 256 51 (fun i => bs[i]!.val) +
      256^51 * ((byteTop bs).val % 128) < 2^415 := by omega
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

private theorem sign_from_top (bs : edwards.CompressedPoint) :
    byteTop bs >>> 7#i32 = ok (choiceOfBool (encodedSign (toByteVector bs))) := by
  rw [shr_signed _ _ (by decide) (by decide)]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (UScalar.mk (ty := .U8) ((byteTop bs).bv >>> (7 : Nat))).val = _
  rw [shifted_val]
  change (byteTop bs).val / 128 =
    (choiceOfBool (decide (2^415 ≤ leBytesList (toByteVector bs).toList))).val
  rw [wireValue_array, bytes_last]
  have lowBound := leDigits_lt 256 51 (fun i => bs[i]!.val) (by decide)
    (fun i _ => bs[i]!.bv.isLt)
  have highBound : (byteTop bs).val < 256 := (byteTop bs).bv.isLt
  by_cases h : 2^415 ≤ leDigits 256 51 (fun i => bs[i]!.val) + 256^51 * (byteTop bs).val
  · rw [decide_eq_true_eq.mpr h]
    change _ = 1
    omega
  · rw [decide_eq_false_iff_not.mpr h]
    change _ = 0
    omega

private def decodedPoint (value : subtle.CtOption Point) : Option Coords :=
  if value.flag = 1#u8 then some (toModelPoint value.value) else none

private theorem decode_accepts_condition (canonical square sign : Bool) (x : F) :
    (canonical && square && !(decide (x = 0) && sign)) = true ↔
      canonical = true ∧ square = true ∧ (sign = false ∨ x ≠ 0) := by
  cases canonical <;> cases square <;> cases sign <;> by_cases h : x = 0 <;> simp [h]

private theorem decode_accepts_root (raw limit : Nat) (root : Bool × F) (sign : Bool) (x : F)
    (hx : x = root.2) :
    (decide (raw < limit) && root.1 && !(decide (x = 0) && sign)) = true ↔
      raw < limit ∧ root.1 = true ∧ (sign = false ∨ root.2 ≠ 0) := by
  rw [hx]
  simpa only [decide_eq_true_eq] using
    decode_accepts_condition (decide (raw < limit)) root.1 sign root.2

private theorem decodedPoint_choice (P : Point) (b : Bool) :
    decodedPoint ⟨P, choiceOfBool b⟩ = if b then some (toModelPoint P) else none := by
  cases b <;> rfl

private theorem choice_range (b : Bool) : choiceOfBool b = 0#u8 ∨ choiceOfBool b = 1#u8 := by
  cases b <;> decide

theorem rust_decompress_spec (bs : edwards.CompressedPoint) :
    ∃ opt, edwards.CompressedPoint.decompress bs = ok opt ∧ OnCurveRust opt.value ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      decodedPoint opt = decompress (toByteVector bs) := by
  obtain ⟨raw, rawEq⟩ : ∃ raw, encodedY (toByteVector bs) = raw := ⟨_, rfl⟩
  obtain ⟨sign, signEq⟩ : ∃ sign, encodedSign (toByteVector bs) = sign := ⟨_, rfl⟩
  let okY := decide (raw < Solidus416Math.n)
  obtain ⟨optY, eY, hY, fY, yNat⟩ := rust_from_bytes_canonical_spec (clearSign bs)
  rw [clearSign_value, rawEq] at fY yNat
  obtain ⟨zero, eZero, hZero, lZero⟩ := rust_zero_spec
  obtain ⟨one, eOne, hOne, lOne⟩ := rust_one_spec
  let y := if okY then optY.value else zero
  have hy : ValidRust y := valid_field_ite okY hY hZero
  have eUnwrap :
      subtle.CtOption.unwrap_or FieldElement.Insts.SubtleConditionallySelectable optY zero = ok y := by
    unfold subtle.CtOption.unwrap_or
    rw [fY]
    exact rust_conditional_select_bool zero optY.value okY
  have ly : raw < Solidus416Math.n → toField y = residueN raw := by
    intro h
    have hflag : okY = true := decide_eq_true h
    have e : toNatRust optY.value = raw := yNat.trans (ite_eq_left h)
    change toField (if okY then optY.value else zero) = _
    rw [ite_eq_left hflag, toField, e]
  obtain ⟨yy, eYY, hYY, lYY⟩ := rust_square_spec y hy
  obtain ⟨u, eU, hU, lU⟩ := rust_sub_spec yy one hYY hOne
  obtain ⟨scaled, eScaled, hScaled, lScaled⟩ := rust_mul_small_spec yy hYY 12918#u32
  obtain ⟨v, eV, hV, lV⟩ := rust_sub_spec one scaled hOne hScaled
  obtain ⟨sq, xPos, eRoot, hPos, fRoot, lRoot⟩ := rust_sqrt_ratio_i_spec u v hU hV
  obtain ⟨xNeg, eNeg, hNeg, lNeg⟩ := rust_neg_spec xPos hPos
  let x := if sign then xNeg else xPos
  have hx : ValidRust x := valid_field_ite sign hNeg hPos
  let root := sqrt_ratio_i (toField u) (toField v)
  let accepts := okY && root.1 && !(decide (toField xPos = 0) && sign)
  let candidate : Affine := ⟨x, y⟩
  obtain ⟨p, eP, hP, lP⟩ := rust_affine_to_extended_spec candidate (valid_affine_pair x y hx hy)
  obtain ⟨id, eId, hId, _⟩ := rust_edwards_identity_spec
  let out := if accepts then p else id
  have vArithmetic (f : F) : 1 - f * residueN (12918#u32).val = 1 + d_L * f := by
    rw [show residueN (12918#u32).val = (12918 : F) from rfl, show d_L = -(12918 : F) from rfl]
    grobner
  have lroot (h : raw < Solidus416Math.n) : root = recoverX (residueN raw) := by
    have valueU : toField u = (residueN raw)^2 - 1 := by rw [lU, lOne, lYY, ly h]
    have valueV : toField v = 1 + d_L * (residueN raw)^2 := by
      rw [lV, lOne, lScaled, lYY, ly h]
      exact vArithmetic _
    exact congrArg₂ sqrt_ratio_i valueU valueV
  have validTest :
      accepts = true ↔ raw < Solidus416Math.n ∧ root.1 = true ∧ (sign = false ∨ root.2 ≠ 0) :=
    decode_accepts_root raw Solidus416Math.n root sign (toField xPos) lRoot
  have model : decodedPoint ⟨out, choiceOfBool accepts⟩ = decompress (toByteVector bs) := by
    rw [decodedPoint_choice]
    by_cases h : raw < Solidus416Math.n
    · unfold decompress
      rw [rawEq, signEq]
      change _ = (if raw < Solidus416Math.n ∧ (recoverX (residueN raw)).1 = true ∧
        (sign = false ∨ (recoverX (residueN raw)).2 ≠ 0) then
        some (affine (withSign (recoverX (residueN raw)).2 sign) (residueN raw)) else none)
      rw [← lroot h]
      by_cases accepted : accepts = true
      · rw [ite_eq_left accepted, ite_eq_left (validTest.mp accepted)]
        have xModel : toField x = withSign root.2 sign := by
          change toField (if sign then xNeg else xPos) = (if sign then -root.2 else root.2)
          by_cases hsign : sign = true
          · rw [ite_eq_left hsign, ite_eq_left hsign, lNeg, lRoot]
          · rw [ite_eq_right hsign, ite_eq_right hsign, lRoot]
        unfold out
        rw [ite_eq_left accepted]
        exact congrArg some (lP.trans (congrArg₂ affine xModel (ly h)))
      · rw [ite_eq_right accepted, ite_eq_right (mt validTest.mpr accepted)]
    · have bad : Solidus416Math.n ≤ encodedY (toByteVector bs) := rawEq.symm ▸ Nat.le_of_not_gt h
      rw [decompress_reject_y bad,
        ite_eq_right (fun accepted => h (validTest.mp accepted).1)]
  refine ⟨⟨out, choiceOfBool accepts⟩, ?_, ?_, ?_, model⟩
  · have lastIndex : edwards.BYTE_LEN - 1#usize = ok 51#usize := by
      rw [edwards.BYTE_LEN]
      exact sub_ok 52#usize 1#usize (by decide)
    have eSign : byteTop bs >>> 7#i32 = ok (choiceOfBool sign) :=
      (sign_from_top bs).trans (congrArg (fun b => ok (choiceOfBool b)) signEq)
    have read : Array.index_usize bs 51#usize = ok (byteTop bs) := index_ok bs _ (by decide)
    have write : Array.update bs 51#usize (byteTop bs &&& 127#u8) = ok (clearSign bs) :=
      update_ok bs _ _ (by decide)
    simp only [edwards.CompressedPoint.decompress, lastIndex, bind_ok, read,
      subtle.Choice.Insts.CoreConvertFromU8.from, lift,
      subtle.CtOption.is_some, eZero, eOne, eId, subtle.CtOption.new,
      FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub,
      FieldElement.Insts.CoreOpsArithNegFieldElement.neg]
    change (do
      let signChoice ← byteTop bs >>> 7#i32
      let cleared ← bs.update 51#usize (byteTop bs &&& 127#u8)
      let decoded ← FieldElement.from_bytes_canonical cleared
      let y' ← subtle.CtOption.unwrap_or FieldElement.Insts.SubtleConditionallySelectable decoded zero
      let ySq ← y'.square
      let u' ← ySq.sub one
      let scaled' ← ySq.mul_small 12918#u32
      let v' ← one.sub scaled'
      let (sq', xp) ← u'.sqrt_ratio_i v'
      let xn ← xp.neg
      let x' ← FieldElement.Insts.SubtleConditionallySelectable.conditional_select xp xn signChoice
      let c ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand decoded.flag sq'
      let z ← xp.is_zero
      let bad ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand z signChoice
      let good ← subtle.Choice.Insts.CoreOpsBitNotChoice.not bad
      let valid ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand c good
      let point ← edwards.AffinePoint.to_extended ⟨x', y'⟩
      let chosen ← edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select id point valid
      ok (⟨chosen, valid⟩ : subtle.CtOption Point)) = _
    simp only [eSign, write, eY, eUnwrap, eYY, eU, eScaled, eV, eRoot, bind_tc_ok]
    have selectX : FieldElement.Insts.SubtleConditionallySelectable.conditional_select xPos xNeg
        (choiceOfBool sign) = ok x :=
      rust_conditional_select_bool xPos xNeg sign
    have flagY : optY.flag = choiceOfBool okY := fY
    have flagRoot : sq = choiceOfBool root.1 := fRoot
    have selectPoint : edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select id p
        (choiceOfBool accepts) = ok out := rust_edwards_select_spec id p accepts
    change (do
      let xn ← xPos.neg
      let x' ← FieldElement.Insts.SubtleConditionallySelectable.conditional_select xPos xn (choiceOfBool sign)
      let c ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand optY.flag sq
      let z ← xPos.is_zero
      let bad ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand z (choiceOfBool sign)
      let good ← subtle.Choice.Insts.CoreOpsBitNotChoice.not bad
      let valid ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand c good
      let point ← edwards.AffinePoint.to_extended ⟨x', y⟩
      let chosen ← edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select id point valid
      ok (⟨chosen, valid⟩ : subtle.CtOption Point)) = _
    have extend : edwards.AffinePoint.to_extended ⟨x, y⟩ = ok p := eP
    have acceptEq : choiceOfBool (okY && root.1 && !(decide (toField xPos = 0) && sign)) =
        choiceOfBool accepts := rfl
    simp only [eNeg, selectX, flagY, flagRoot, choice_and_bool, choice_not_bool,
      rust_is_zero_spec xPos hPos, acceptEq, extend, selectPoint, bind_tc_ok]
  · cases accepted : accepts
    · simpa only [out, accepted, Bool.false_eq_true, ite_false] using hId
    · have model' : decompress (toByteVector bs) = some (toModelPoint p) := by
        simpa only [decodedPoint, out, accepted, choiceOfBool, ite_true] using model.symm
      simpa only [out, accepted, ite_true] using
        (show OnCurveRust p from ⟨hP, decompress_onCurve model'⟩)
  · exact choice_range accepts

private theorem identity_inSubgroup {P : Point} (hP : OnCurveRust P)
    (eq : toModelPoint P = identity) : InSubgroup P :=
  ⟨hP, by rw [eq]; exact scalarAction_identity _⟩

def decompressSubgroup (bs : Vector UInt8 52) : Option Coords :=
  (decompress bs).filter fun P => decide (ProjEq (scalarAction nL P) identity)

theorem rust_subgroup_from_bytes_spec (bs : edwards.CompressedPoint) :
    ∃ opt, edwards.SubgroupPoint.from_bytes bs = ok opt ∧ OnCurveRust opt.value ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      decodedPoint opt = decompressSubgroup (toByteVector bs) ∧
      (opt.flag = 1#u8 → InSubgroup opt.value) := by
  obtain ⟨decoded, ed, hd, bits, ld⟩ := rust_decompress_spec bs
  obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
  have boolean : ∃ b : Bool, decoded.flag = choiceOfBool b := by
    rcases bits with b | b
    · exact ⟨false, b⟩
    · exact ⟨true, b⟩
  obtain ⟨b, hb⟩ := boolean
  let p := if b then decoded.value else I
  have hp : OnCurveRust p := by unfold p; split <;> assumption
  obtain ⟨c, e, test, cbits⟩ := rust_edwards_is_torsion_free_spec p hp
  let isPrime := ProjEq (scalarAction nL (toModelPoint p)) identity
  have cf : c = choiceOfBool (decide isPrime) := by
    by_cases h : isPrime
    · rw [test.mpr h, decide_eq_true_eq.mpr h]
      rfl
    · rw [decide_eq_false_iff_not.mpr h]
      exact cbits.resolve_right (mt test.mp h)
  let accepted := b && decide isPrime
  let payload := if accepted then p else I
  have accepts (c : Bool) : choiceOfBool c = 1#u8 ↔ c = true := by cases c <;> decide
  have hPayload : OnCurveRust payload :=
    ⟨valid_point_ite (accepted = true) hp.1 hI.1,
      by
        by_cases h : accepted = true
        · simpa only [payload, ite_eq_left h] using hp.2
        · simpa only [payload, ite_eq_right h] using hI.2⟩
  refine ⟨⟨payload, choiceOfBool accepted⟩, ?_, hPayload, choice_range _, ?_, ?_⟩
  · have esel := rust_edwards_select_spec I decoded.value b
    have emask : edwards.SubgroupPoint.Insts.SubtleConditionallySelectable.conditional_select
        I p (choiceOfBool accepted) = ok payload := by
      simp only [edwards.SubgroupPoint.Insts.SubtleConditionallySelectable.conditional_select,
        rust_edwards_select_spec, bind_ok, payload]
    simp only [edwards.SubgroupPoint.from_bytes, ed, subtle.CtOption.is_some,
      edwards.SubgroupPoint.IDENTITY, eI, subtle.CtOption.unwrap_or, bind_ok, hb, esel,
      subtle.CtOption.new]
    change (do
      let prime ← p.is_torsion_free
      let valid ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand (choiceOfBool b) prime
      let selected ← edwards.SubgroupPoint.Insts.SubtleConditionallySelectable.conditional_select
        I p valid
      ok (⟨selected, valid⟩ : subtle.CtOption Point)) = _
    rw [e, bind_tc_ok, cf, choice_and_bool, bind_tc_ok]
    change (do
      let selected ← edwards.SubgroupPoint.Insts.SubtleConditionallySelectable.conditional_select
        I p (choiceOfBool accepted)
      ok (⟨selected, choiceOfBool accepted⟩ : subtle.CtOption Point)) = _
    rw [emask, bind_tc_ok]
  · have decodedModel : decodedPoint decoded = if b then some (toModelPoint decoded.value) else none := by
      calc
        _ = decodedPoint ⟨decoded.value, choiceOfBool b⟩ := by unfold decodedPoint; rw [hb]
        _ = _ := decodedPoint_choice decoded.value b
    have payloadModel : decodedPoint ⟨payload, choiceOfBool accepted⟩ =
        if accepted then some (toModelPoint p) else none := by
      rw [decodedPoint_choice]
      by_cases h : accepted = true
      · simp only [payload, ite_eq_left h]
      · simp only [ite_eq_right h]
    rw [decompressSubgroup, ← ld, decodedModel, payloadModel]
    cases b
    · rfl
    · have filterSome (q : Coords) (test : Coords → Bool) :
          (if true && test q then some q else none) = (some q).filter test := by
        simp only [Bool.true_and, Option.filter_some]
      exact filterSome (toModelPoint decoded.value) (fun P => decide (ProjEq (scalarAction nL P) identity))
  · intro h
    have both : (b && decide isPrime) = true := (accepts _).mp h
    have prime : decide isPrime = true := (Bool.and_eq_true_iff.mp both).2
    rw [show payload = p from ite_eq_left both]
    exact ⟨hp, of_decide_eq_true prime⟩

/-- The two little-endian representatives consumed by the uniform map. -/
def uniformModel (bs : edwards.CompressedPoint × edwards.CompressedPoint) : Coords :=
  mul_by_cofactor
    (add (map_to_curve_elligator2 (residueN (bytesToNat bs.1)))
      (map_to_curve_elligator2 (residueN (bytesToNat bs.2))))

/-- The scale carried through addition and two doublings of the projective maps. -/
def uniformScale (u v : F) : F :=
  (elligatorDenominator u ^ 2 * elligatorDenominator v ^ 2)^32

theorem uniformScale_ne_zero (u v : F) : uniformScale u v ≠ 0 := by
  intro h
  have e := Lean.Grind.Field.of_pow_eq_zero _ 32 h
  obtain e | e := Lean.Grind.Field.of_mul_eq_zero e
  · exact elligator_denominator_ne_zero u (Lean.Grind.Field.of_pow_eq_zero _ 2 e)
  · exact elligator_denominator_ne_zero v (Lean.Grind.Field.of_pow_eq_zero _ 2 e)

private theorem double_homogeneous (s : F) (P : Coords) :
    double (scale s P) = scale (s^4) (double P) := by
  simp only [double, scale, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner, by grobner⟩

open private add_homogeneous from Solidus416Math.Liquidus416 in
private theorem mul_by_cofactor_add_homogeneous (s t : F) (P Q : Coords) :
    mul_by_cofactor (add (scale s P) (scale t Q)) =
      scale ((s*t)^32) (mul_by_cofactor (add P Q)) := by
  rw [add_homogeneous]
  unfold mul_by_cofactor
  rw [double_homogeneous, double_homogeneous,
    ← Solidus416Math.ECPP.pow_times, ← Solidus416Math.ECPP.pow_times]

private theorem uniform_split (bs : Array U8 104#usize)
    (a b : edwards.CompressedPoint) (i : Usize) (hi : i.val ≤ 52)
    (copied : ∀ j < i.val, a[j]! = bs[j]! ∧ b[j]! = bs[j + 52]!) :
    ∃ first second,
      edwards.SubgroupPoint.from_uniform_bytes_loop bs a b i = ok (first, second) ∧
      ∀ j < 52, first[j]! = bs[j]! ∧ second[j]! = bs[j + 52]! := by
  generalize hf : 52 - i.val = fuel
  induction fuel generalizing a b i with
  | zero =>
    have ei : i.val = 52 := by omega
    refine ⟨a, b, ?_, by simpa only [ei] using copied⟩
    unfold edwards.SubgroupPoint.from_uniform_bytes_loop
    apply loop_last
    have outside : ¬ i < edwards.BYTE_LEN := by rw [edwards.BYTE_LEN]; change ¬ i.val < 52; omega
    simp only [edwards.SubgroupPoint.from_uniform_bytes_loop.body, outside, ite_false]
  | succ fuel ih =>
    have inside : i.val < 52 := by omega
    let j := Usize.ofNat (i.val + 1) (by change _ ≤ 4294967295; omega)
    let k := Usize.ofNat (i.val + 52) (by change _ ≤ 4294967295; omega)
    have jval : j.val = i.val + 1 := rfl
    have kval : k.val = i.val + 52 := rfl
    let a' := a.set i bs[i.val]!
    let b' := b.set i bs[k.val]!
    have p' : ∀ t < j.val, a'[t]! = bs[t]! ∧ b'[t]! = bs[t + 52]! := by
      intro t ht
      by_cases h : i.val = t
      · have hh : t < 52 := by omega
        dsimp only [a', b']
        rw [read_set a _ _ _ h hh, read_set b _ _ _ h hh, kval, h]
        exact ⟨rfl, rfl⟩
      · dsimp only [a', b']
        rw [Array.getElem!_Nat_set_ne _ _ _ _ h, Array.getElem!_Nat_set_ne _ _ _ _ h]
        exact copied t (by omega)
    obtain ⟨first, second, er, r⟩ := ih a' b' j (by omega) p' (by omega)
    refine ⟨first, second, ?_, r⟩
    unfold edwards.SubgroupPoint.from_uniform_bytes_loop at er ⊢
    apply loop_next (y := (a', b', j)) _ er
    have hk : k.val < 104 := by omega
    have hb : i.val < 104 := by omega
    simp only [edwards.SubgroupPoint.from_uniform_bytes_loop.body, edwards.BYTE_LEN,
      show i < 52#usize from inside, ite_true, index_ok bs i hb, index_ok bs k hk,
      bind_ok,
      show i + 52#usize = ok k from next_index _ _ _,
      show i + 1#usize = ok j from next_index _ _ _]
    change (do
      let u ← a.update i bs[i.val]!
      let v ← b.update i bs[k.val]!
      ok (cont (u, v, j))) = _
    rw [update_ok a i _ inside, bind_tc_ok, update_ok b i _ inside, bind_tc_ok]

theorem rust_from_uniform_bytes_spec (bs : Array U8 104#usize) :
    ∃ R first second, edwards.SubgroupPoint.from_uniform_bytes bs = ok R ∧ InSubgroup R ∧
      (∀ j < 52, first[j]! = bs[j]! ∧ second[j]! = bs[j + 52]!) ∧
      toModelPoint R = scale (uniformScale (residueN (bytesToNat first))
        (residueN (bytesToNat second))) (uniformModel (first, second)) := by
  obtain ⟨first, second, e, h⟩ := uniform_split bs
    (Array.repeat _ 0#u8) (Array.repeat _ 0#u8) 0#usize (by decide)
    (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  obtain ⟨u, eu, hu, nu⟩ := rust_from_bytes_mod_p_spec first
  obtain ⟨v, ev, hv, nv⟩ := rust_from_bytes_mod_p_spec second
  obtain ⟨P, eP, hP, lP⟩ := rust_elligator_spec u hu
  obtain ⟨Q, eQ, hQ, lQ⟩ := rust_elligator_spec v hv
  obtain ⟨S, eS, hS, lS⟩ := rust_edwards_add_onCurve P Q hP hQ
  obtain ⟨R, eR, hR, lR, eqR⟩ := rust_edwards_cofactor_spec S hS
  refine ⟨R, first, second, ?_, clear_cofactor_in_subgroup S R hS hR eqR, h, ?_⟩
  · simp only [edwards.SubgroupPoint.from_uniform_bytes,
      e, bind_ok]
    change (do
      let u ← FieldElement.from_bytes_mod_p first
      let v ← FieldElement.from_bytes_mod_p second
      let P ← edwards.ExtendedPoint.map_to_curve_elligator2 u
      let Q ← edwards.ExtendedPoint.map_to_curve_elligator2 v
      let S ← P.add Q
      S.mul_by_cofactor) = _
    simp only [eu, ev, eP, eQ, eS, eR, bind_tc_ok]
  · have hu' : toField u = residueN (bytesToNat first) :=
      Fin.ext ((toField_val_of_valid u hu).trans nu)
    have hv' : toField v = residueN (bytesToNat second) :=
      Fin.ext ((toField_val_of_valid v hv).trans nv)
    simp only [uniformModel, uniformScale, lR, lS, lP, lQ, hu', hv',
      mul_by_cofactor_add_homogeneous]

theorem rust_hash_to_curve_spec (msg dst : Slice U8) :
    ∃ (R : edwards.SubgroupPoint) (bs : Array U8 104#usize) (first second : edwards.CompressedPoint),
      edwards.SubgroupPoint.hash_to_curve msg dst = ok R ∧ InSubgroup R ∧
      Solidus416Math.Shake256.expandMessageXof
        (msg.val.map Shake256Proofs.toByte) (dst.val.map Shake256Proofs.toByte) 104 =
        some (bs.val.map Shake256Proofs.toByte) ∧
      (∀ j < 52, first[j]! = bs[j]! ∧ second[j]! = bs[j + 52]!) ∧
      toModelPoint R = scale (uniformScale (residueN (bytesToNat first))
        (residueN (bytesToNat second))) (uniformModel (first, second)) := by
  obtain ⟨bs, eb, model⟩ := Shake256Proofs.expand_message_xof_spec msg dst
    (Array.repeat 104#usize 0#u8) (by decide)
  obtain ⟨R, first, second, eR, hR, hBytes, lR⟩ := rust_from_uniform_bytes_spec bs
  refine ⟨R, bs, first, second, ?_, hR, model, hBytes, lR⟩
  simp only [edwards.SubgroupPoint.hash_to_curve]
  change Std.bind (shake256.expand_message_xof msg dst (Array.repeat 104#usize 0#u8))
    edwards.SubgroupPoint.from_uniform_bytes = _
  rw [eb, bind_ok]
  exact eR



open EdwardsCombCertificate

instance : Inhabited Affine := ⟨⟨default, default⟩⟩

private abbrev baseClass : EdwardsGroup := pointClass G_E_L G_E_L_onCurve

private theorem niels_linear (Q : Niels) :
    nielsY Q + nielsX Q = toField Q.y_plus_x ∧ nielsY Q - nielsX Q = toField Q.y_minus_x := by
  have h := half_mul_two
  constructor <;> unfold nielsY nielsX <;> grobner

private theorem rust_niels_identity_spec :
    ∃ I, edwards.AffineNiels.IDENTITY = ok I ∧ ValidNiels I ∧ nielsModel I = identity := by
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨z, ez, hz, lz⟩ := rust_zero_spec
  let I : Niels := ⟨o,o,z⟩
  have hx : nielsX I = 0 := by simp only [nielsX, I, Lean.Grind.AddCommGroup.sub_self,
    Lean.Grind.Semiring.mul_zero]
  have hy : nielsY I = 1 := by
    simp only [nielsY, I, lo, value_double, Lean.Grind.Semiring.mul_one, half_mul_two]
  exact ⟨I, by simp only [edwards.AffineNiels.IDENTITY, eo, ez, bind_ok, I],
    ⟨ho, ho, hz, by simp only [I, lz, hx, hy, Lean.Grind.Semiring.zero_mul,
      Lean.Grind.Semiring.mul_zero]⟩,
    by simp only [nielsModel, identity, hx, hy]⟩

private theorem rust_niels_neg (Q : Niels) (hq : ValidNiels Q) :
    ∃ R, edwards.AffineNiels.neg Q = ok R ∧ ValidNiels R ∧
      nielsModel R = neg (nielsModel Q) := by
  obtain ⟨k, ek, hk, lk⟩ := rust_neg_spec Q.two_k_xy hq.2.2.1
  let R : Niels := ⟨Q.y_minus_x, Q.y_plus_x, k⟩
  have hx : nielsX R = -nielsX Q := by unfold nielsX R; grobner
  have hy : nielsY R = nielsY Q := by unfold nielsY R; grobner
  refine ⟨R, by simp only [edwards.AffineNiels.neg,
    FieldElement.Insts.CoreOpsArithNegFieldElement.neg, ek, bind_ok, R],
    ⟨hq.2.1,hq.1,hk,?_⟩, ?_⟩
  · change toField k = (25836 : F) * (nielsX R * nielsY R)
    rw [lk, hq.2.2.2, hx, hy]
    grobner
  · simp only [nielsModel, neg, affine, hx, hy, Lean.Grind.Ring.neg_mul]

private theorem rust_edwards_add_niels (P : Point) (Q : Niels) (hp : OnCurveRust P)
    (hq : ValidNiels Q) (hc : OnCurve (nielsModel Q)) :
    ∃ R, edwards.ExtendedPoint.add_niels P Q = ok R ∧
      edwards.ExtendedPoint.add_niels_to_projective P Q = ok (project R) ∧
      ∃ hR : OnCurveRust R,
        rustClass R hR = rustClass P hp + pointClass (nielsModel Q) hc := by
  obtain ⟨pm, epm, hpm, lpm⟩ := rust_sub_spec P.y P.x hp.1.2.1 hp.1.1
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec pm Q.y_minus_x hpm hq.2.1
  obtain ⟨pp, epp, hpp, lpp⟩ := rust_add_spec P.y P.x hp.1.2.1 hp.1.1
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec pp Q.y_plus_x hpp hq.1
  obtain ⟨c, ec, hc', lc⟩ := rust_mul_spec P.t Q.two_k_xy hp.1.2.2.2 hq.2.2.1
  obtain ⟨d, ed, hd, ld⟩ := rust_add_spec P.z P.z hp.1.2.2.1 hp.1.2.2.1
  obtain ⟨C, R, eC, eR, eP, vR, lR⟩ := finish_add_outputs a b c d ha hb hc' hd
  have factors : edwards.ExtendedPoint.add_niels_factors P Q = ok C := by
    simp only [edwards.ExtendedPoint.add_niels_factors,
      FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub,
      FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul,
      FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add,
      epm, ea, epp, eb, ec, ed, FieldElement.double, eC, bind_ok]
  have nc : -toField c = 2 * d_L * toField P.t * (nielsX Q * nielsY Q) := by
    rw [lc, hq.2.2.2]
    have coeff : -(25836 : F) = 2*d_L := by decide +kernel
    rw [← coeff]
    grobner
  have nd : toField d = 2 * toField P.z := ld.trans (value_double _)
  have eq : toModelPoint R = add (toModelPoint P) (nielsModel Q) := by
    rw [lR, la, lpm, lb, lpp, nc, nd, ← (niels_linear Q).1, ← (niels_linear Q).2]
    simpa only [toModelPoint, nielsModel, add_affine, finishValue, finishAdd] using
      (add_affine_eq_add (toModelPoint P) (nielsX Q) (nielsY Q))
  have hR : OnCurveRust R := ⟨vR, eq ▸ add_complete hp.2 hc⟩
  refine ⟨R, by simp only [edwards.ExtendedPoint.add_niels, factors, eR, bind_ok],
    by simp only [edwards.ExtendedPoint.add_niels_to_projective, factors, eP, bind_ok], hR, ?_⟩
  exact (pointClass_eq_of_eq eq hR.2 _).trans (pointClass_add hp.2 hc)

theorem rust_niels_conditional_select (P Q : Niels) (hp : ValidNiels P) (hq : ValidNiels Q)
    (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    ∃ R, edwards.AffineNiels.Insts.SubtleConditionallySelectable.conditional_select P Q c = ok R ∧
      ValidNiels R ∧ (c = 0#u8 → R = P) ∧ (c = 1#u8 → R = Q) := by
  obtain ⟨x, ex, _, x0, x1⟩ := rust_conditional_select_spec P.y_plus_x Q.y_plus_x c hp.1 hq.1 hc
  obtain ⟨y, ey, _, y0, y1⟩ := rust_conditional_select_spec P.y_minus_x Q.y_minus_x c hp.2.1 hq.2.1 hc
  obtain ⟨k, ek, _, k0, k1⟩ := rust_conditional_select_spec P.two_k_xy Q.two_k_xy c hp.2.2.1 hq.2.2.1 hc
  let R : Niels := ⟨x,y,k⟩
  have h0 (h : c = 0#u8) : R = P := by cases P; simp only [R, x0 h, y0 h, k0 h]
  have h1 (h : c = 1#u8) : R = Q := by cases Q; simp only [R, x1 h, y1 h, k1 h]
  exact ⟨R, by simp only [edwards.AffineNiels.Insts.SubtleConditionallySelectable.conditional_select,
    ex, ey, ek, bind_ok, R], hc.elim (fun h => h0 h ▸ hp) (fun h => h1 h ▸ hq), h0, h1⟩

theorem rust_niels_select_spec (table : Array Niels 32#usize) (digit : U8)
    (hd : digit.val < 32) (hv : ∀ i < 32, ValidNiels table[i]!) :
    edwards.AffineNiels.select table digit = ok table[digit.val]! := by
  have run (P : Niels) (hp : ValidNiels P) (i : Usize) (hi : i.val ≤ 32)
      (selected : digit.val < i.val → P = table[digit.val]!) :
      edwards.AffineNiels.select_loop table digit P i = ok table[digit.val]! := by
    generalize fuelEq : 32-i.val = fuel
    induction fuel generalizing i P with
    | zero =>
      rw [← selected (by omega)]
      unfold edwards.AffineNiels.select_loop
      apply loop_last
      simp only [edwards.AffineNiels.select_loop.body, show ¬ i < 32#usize by
        change ¬ i.val < 32; omega, ite_false]
    | succ fuel ih =>
      have h : i.val < 32 := by omega
      let byte := UScalar.cast .U8 i
      have nb : byte.val = i.val := by
        rw [show byte = UScalar.cast .U8 i from rfl, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by change i.val < 256; omega)
      let bit := if digit = byte then 1#u8 else 0#u8
      obtain ⟨R, eR, hR, z, o⟩ := rust_niels_conditional_select P table[i.val]! hp (hv _ h)
        bit (by unfold bit; split <;> simp)
      let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
      have nj : j.val = i.val+1 := rfl
      have ej : i + 1#usize = ok j := next_index _ _ _
      have selected' : digit.val < j.val → R = table[digit.val]! := by
        intro hj
        by_cases eq : digit = byte
        · rw [o (ite_eq_left eq), show digit.val = i.val from (congrArg UScalar.val eq).trans nb]
        · have ne : digit.val ≠ i.val := fun v => eq (UScalar.eq_of_val_eq (v.trans nb.symm))
          rw [z (ite_eq_right eq), selected (by omega)]
      have tail := ih R hR j (by omega) selected' (by omega)
      unfold edwards.AffineNiels.select_loop at tail ⊢
      apply loop_next (y := (R,j)) _ tail
      simp only [edwards.AffineNiels.select_loop.body, show i < 32#usize from h, ite_true,
        lift, bind_ok, U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq, index_ok table i h, ej,
        subtle.ConditionallySelectable.conditional_assign.default, bit, byte, eR]
  obtain ⟨I, ei, hi, _⟩ := rust_niels_identity_spec
  rw [edwards.AffineNiels.select, ei, bind_ok]
  exact run I hi 0#usize (by decide) (fun h => (Nat.not_lt_zero _ h).elim)

private theorem doubleN_class (n : Nat) (P : Solidus416Math.Liquidus416.Coords) (hp : OnCurve P) :
    ∃ hc : OnCurve (doubleN Solidus416Math.Liquidus416.double n P),
      pointClass (doubleN Solidus416Math.Liquidus416.double n P) hc = (2^n : Nat) • pointClass P hp := by
  induction n with
  | zero => exact ⟨hp, by simp [doubleN]⟩
  | succ n ih =>
    obtain ⟨h, g⟩ := ih
    refine ⟨Solidus416Math.Liquidus416.double_complete h, ?_⟩
    simp only [doubleN, pointClass_double h, g, smul_smul, pow_succ']

def signValue (b : Bool) : Int := 2 * b.toNat - 1

def combWeight (c m : Nat) : Int :=
  2^(84*c+70) + ∑ t ∈ Finset.range 5, signValue (m.testBit t) * 2^(84*c+14*t)

attribute [local irreducible] doubleN

def CombSpec (table : CombTable) : Prop :=
  ∀ c < 5, ∀ m < 32, ValidNiels (table[c]!)[m]! ∧
    ∃ h : OnCurve (combEntry table c m),
      pointClass (combEntry table c m) h =
        combWeight c m • pointClass Solidus416Math.Liquidus416.G_E_L Solidus416Math.Liquidus416.G_E_L_onCurve

theorem basepoint_comb_spec :
    ∃ table, edwards.basepoint_tables.BASEPOINT_COMB = ok table ∧ CombSpec table := by
  obtain ⟨table, et, certificate⟩ := comb_certificate
  obtain ⟨curve, first, step⟩ := comb_tooth_certificate
  let B := pointClass Solidus416Math.Liquidus416.G_E_L Solidus416Math.Liquidus416.G_E_L_onCurve
  have ht (i : Nat) (hi : i < 30) : OnCurve (combTooth i) :=
    curve ⟨i, hi⟩
  have toothClass (i : Nat) (hi : i < 30) :
      pointClass (combTooth i) (ht i hi) = (2^ (14*i) : Nat) • B := by
    induction i with
    | zero => simpa only [Nat.mul_zero, pow_zero, one_nsmul] using
        (pointClass_eq (hp := ht 0 hi) (hq := Solidus416Math.Liquidus416.G_E_L_onCurve)).mpr first
    | succ i ih =>
      obtain ⟨h, e⟩ := doubleN_class 14 _ (ht i (by omega))
      rw [(pointClass_eq (hq := h)).mpr (step ⟨i, by omega⟩), e, ih (by omega),
        smul_smul, Nat.mul_succ, pow_add, Nat.mul_comm (2^14)]
  have referenceClass (c m t : Nat) (hc : c < 5) (htop : t ≤ 5) :
      ∃ h : OnCurve (combReference c m t),
        pointClass (combReference c m t) h =
          ((2 : Int)^(84*c+70) + ∑ j ∈ Finset.range t, signValue (m.testBit j) * 2^(84*c+14*j)) • B := by
    induction t with
    | zero =>
      refine ⟨ht (6*c+5) (by omega), ?_⟩
      change pointClass (combTooth (6*c+5)) _ = _
      rw [toothClass _ (by omega), ← natCast_zsmul, Finset.sum_range_zero, add_zero,
        Nat.cast_pow, Nat.cast_ofNat, show 14*(6*c+5) = 84*c+70 by omega]
    | succ t ih =>
      obtain ⟨h, e⟩ := ih (by omega)
      let P := combTooth (6*c+t)
      have hP := ht (6*c+t) (by omega)
      have eP : pointClass P hP = (2 : Int)^(84*c+14*t) • B := by
        rw [toothClass _ (by omega), ← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat,
          show 14*(6*c+t) = 84*c+14*t by omega]
      let S := if m.testBit t then P else Solidus416Math.Liquidus416.neg P
      have hS : OnCurve S := by
        unfold S
        split
        · exact hP
        · exact Solidus416Math.Liquidus416.neg_onCurve hP
      have eS : pointClass S hS = (signValue (m.testBit t) * 2^(84*c+14*t)) • B := by
        rw [mul_zsmul]
        cases bit : m.testBit t
        · have eq : S = Solidus416Math.Liquidus416.neg P := by simp [S, bit]
          rw [pointClass_eq_of_eq eq hS (Solidus416Math.Liquidus416.neg_onCurve hP), pointClass_neg hP, eP]
          change _ = (-1 : Int) • _
          rw [neg_one_zsmul]
        · have eq : S = P := by simp [S, bit]
          rw [pointClass_eq_of_eq eq hS hP, eP]
          change _ = (1 : Int) • _
          rw [one_zsmul]
      refine ⟨Solidus416Math.Liquidus416.add_complete h hS, ?_⟩
      change pointClass (Solidus416Math.Liquidus416.add _ _) (Solidus416Math.Liquidus416.add_complete h hS) = _
      rw [pointClass_add h hS, e, eS, ← add_zsmul, Finset.sum_range_succ, _root_.add_assoc]
  refine ⟨table, et, ?_⟩
  intro c hc m hm
  obtain ⟨valid, onCurve, eq⟩ := certificate ⟨c, hc⟩ ⟨m, hm⟩
  have h : OnCurve (combEntry table c m) := onCurve
  obtain ⟨hr, er⟩ := referenceClass c m 5 hc (by decide)
  exact ⟨valid, h, ((pointClass_eq (hp := h) (hq := hr)).mpr eq).trans er⟩

theorem basepoint_odd_spec :
    ∃ table, edwards.basepoint_tables.BASEPOINT_ODD = ok table ∧
      ∀ i < 64, ValidNiels table[i]! ∧ OnCurve (nielsModel table[i]!) ∧
        ProjEq (nielsModel table[i]!) (scalarAction (2*i+1) Solidus416Math.Liquidus416.G_E_L) := by
  obtain ⟨table, et, curve, first, step⟩ := odd_certificate
  have ht (i : Nat) (hi : i < 64) : OnCurve (nielsModel table[i]!) := by
    exact (curve ⟨i, hi⟩).2
  have hb := Solidus416Math.Liquidus416.G_E_L_onCurve
  have hd := Solidus416Math.Liquidus416.double_complete hb
  let B := pointClass Solidus416Math.Liquidus416.G_E_L hb
  refine ⟨table, et, fun i hi => ⟨(curve ⟨i, hi⟩).1, ht i hi, ?_⟩⟩
  rw [← pointClass_eq (hp := ht i hi) (hq := scalarAction_onCurve _ hb), pointClass_scalarAction]
  change pointClass (nielsModel table[i]!) (ht i hi) = (2*i+1) • B
  induction i with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add, one_nsmul] using
      (pointClass_eq (hp := ht 0 hi) (hq := hb)).mpr first
  | succ i ih =>
    have h := ht i (by omega)
    have step' : ProjEq (nielsModel table[i+1]!)
        (Solidus416Math.Liquidus416.add (nielsModel table[i]!) (Solidus416Math.Liquidus416.double Solidus416Math.Liquidus416.G_E_L)) := by
      exact step ⟨i, by omega⟩
    rw [(pointClass_eq (hp := ht (i+1) hi) (hq := Solidus416Math.Liquidus416.add_complete h hd)).mpr step',
      pointClass_add h hd, ih (by omega), pointClass_double hb, ← add_nsmul]
    congr 1

private theorem signed_basepoint_spec (d : I8) (parity : d.val.natAbs % 2 = 1)
    (bound : d.val.natAbs < 128)
    (table : Array Niels 64#usize) (et : edwards.basepoint_tables.BASEPOINT_ODD = ok table)
    (ht : ∀ i < 64, ValidNiels table[i]! ∧ OnCurve (nielsModel table[i]!) ∧
      ProjEq (nielsModel table[i]!) (scalarAction (2*i+1) G_E_L)) :
    ∃ Q, edwards.signed_basepoint d = ok Q ∧ ValidNiels Q ∧
      ∃ hQ : OnCurve (nielsModel Q), pointClass (nielsModel Q) hQ = d.val • baseClass := by
  obtain ⟨idx, ei, ni⟩ := odd_index_spec d bound
  have hi : idx.val < 64 := by omega
  obtain ⟨v, h, model⟩ := ht idx.val hi
  have abs := (pointClass_eq (hp := h) (hq := scalarAction_onCurve _ G_E_L_onCurve)).mpr model |>.trans
    (pointClass_scalarAction (2*idx.val+1) G_E_L_onCurve)
  rw [show 2*idx.val+1 = d.val.natAbs by omega, ← natCast_zsmul] at abs
  by_cases sign : d < 0#i8
  · obtain ⟨Q, eq, vQ, lQ⟩ := rust_niels_neg table[idx.val]! v
    have hQ : OnCurve (nielsModel Q) := lQ ▸ neg_onCurve h
    refine ⟨Q, by simp only [edwards.signed_basepoint, ei, et, index_ok table idx hi,
      bind_ok, sign, ite_true, eq], vQ, hQ, ?_⟩
    change d.val < 0 at sign
    rw [pointClass_eq_of_eq lQ hQ (neg_onCurve h), pointClass_neg h, abs, ← neg_zsmul,
      show -(d.val.natAbs : Int) = d.val by omega]
  · refine ⟨_, by simp only [edwards.signed_basepoint, ei, et, index_ok table idx hi,
      bind_ok, sign, ite_false], v, h, ?_⟩
    change ¬ d.val < 0 at sign
    rwa [show (d.val.natAbs : Int) = d.val by omega] at abs

private theorem wireEncode_decode (b : Vector UInt8 len) :
    toLEBytes len (leBytesList b.toList) = b :=
  toLEBytes_leBytes b

private theorem affine_compress_formula (P : Affine) :
    compress (toModelAffine P) =
      toLEBytes 52 ((toField P.y).val + if isNeg (toField P.x) then 2^415 else 0) := by
  change toLEBytes 52 (((toField P.y) / 1).val +
    if isNeg (toField P.x / 1) then 2^415 else 0) = _
  have one (a : Solidus416Math.Liquidus416.F) : a / 1 = a := by
    change a * (1 : Solidus416Math.Liquidus416.F)⁻¹ = a
    rw [Lean.Grind.Field.inv_one, Lean.Grind.Semiring.mul_one]
  rw [one, one]

private theorem shift_choice (b : Bool) (k : I32) (bound : k.toNat < 8)
    (hk : 0 ≤ k.val) :
    choiceOfBool b <<< k = ok (UScalar.mk (ty := .U8) ((choiceOfBool b).bv <<< k.toNat)) := by
  change UScalar.shiftLeft_IScalar _ _ = _
  simp only [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, hk, show k.toNat < UScalarTy.U8.numBits from bound,
    ite_true]
  rfl
private theorem signMask_value (b : Bool) :
    (UScalar.mk (ty := .U8) ((choiceOfBool b).bv <<< (7 : Nat))) =
      (if b then 128#u8 else 0#u8) := by
  cases b <;> rfl

private theorem or_sign_mask (b : U8) (flag : Bool) (hb : b.val < 128) :
    (b ||| (if flag then 128#u8 else 0#u8)).val =
      b.val + if flag then 128 else 0 := by
  cases flag
  · exact (Nat.or_zero b.val).trans (Nat.add_zero b.val).symm
  · exact Nat.or_two_pow_eq_add_of_lt (show b.val < 2^7 from hb)

theorem rust_affine_compress_spec (P : Affine) (hp : ValidAffine P) :
    ∃ bs, edwards.AffinePoint.compress P = ok bs ∧ toByteVector bs = compress (toModelAffine P) := by
  obtain ⟨y, ey, ny⟩ := rust_to_bytes_spec P.y hp.2
  let c := isNeg (toField P.x)
  let signBit : U8 := if c then 128#u8 else 0#u8
  let out := y.set 51#usize (byteTop y ||| signBit)
  have shift : choiceOfBool c <<< 7#i32 = ok signBit :=
    (shift_choice c 7#i32 (by decide) (by decide)).trans (congrArg Result.ok (signMask_value c))
  have page : edwards.BYTE_LEN - 1#usize = ok 51#usize := by
    rw [edwards.BYTE_LEN]
    exact sub_ok 52#usize 1#usize (by decide)
  refine ⟨out, ?_, ?_⟩
  · simp only [edwards.AffinePoint.compress, ey, rust_is_negative_spec P.x hp.1,
      subtle.Choice.unwrap_u8, bind_ok, page, index_ok y 51#usize (by decide), lift,
      update_ok y 51#usize _ (by decide)]
    change Std.bind (choiceOfBool c <<< 7#i32) (fun i => ok (y.set 51#usize (byteTop y ||| i))) = _
    rw [shift, bind_ok]
  have low : leDigits 256 51 (fun i => out[i]!.val) = leDigits 256 51 (fun i => y[i]!.val) := by
    apply leDigits_congr
    intro i hi
    unfold out
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (by change 51 ≠ i; omega)]
  have high : (byteTop y).val < 128 := by
    have h : bytesToNat y < 2^414 := ny ▸ hp.2.trans (by decide : Solidus416Math.n < 2^414)
    rw [bytes_last] at h
    omega
  have top : (byteTop out).val = (byteTop y).val + if c then 128 else 0 := by
    have read : byteTop out = byteTop y ||| signBit :=
      read_set y 51#usize _ 51 rfl (by decide)
    exact (congrArg UScalar.val read).trans (or_sign_mask (byteTop y) c high)
  have addMask (high low : Nat) (flag : Bool) :
      low + 256^51 * (high + if flag then 128 else 0) =
        low + 256^51 * high + (if flag then 2^415 else 0) := by
    cases flag <;> simp [Nat.mul_add, Nat.add_assoc]
  have bytes : bytesToNat out = (toField P.y).val + if c then 2^415 else 0 := by
    rw [bytes_last out, low, top, addMask, ← bytes_last y, ny, toField_val_of_valid P.y hp.2]
  have enc : compress (toModelAffine P) = toLEBytes 52 (bytesToNat out) :=
    (affine_compress_formula P).trans (congrArg (toLEBytes 52) bytes.symm)
  exact (wireEncode_decode (toByteVector out)).symm.trans
    ((congrArg (toLEBytes 52) (wireValue_array out)).trans enc.symm)

theorem rust_edwards_compress_spec (P : Point) (hp : OnCurveRust P) :
    ∃ bs, edwards.ExtendedPoint.compress P = ok bs ∧ toByteVector bs = compress (toModelPoint P) := by
  obtain ⟨a, ea, ha, lx, ly⟩ := rust_edwards_to_affine_spec P hp
  obtain ⟨bs, eb, lb⟩ := rust_affine_compress_spec a ha
  refine ⟨bs, by simp only [edwards.ExtendedPoint.compress, ea,
    eb, bind_ok], ?_⟩
  rw [lb, affine_compress_formula, lx, ly]
  rfl

theorem rust_subgroup_compress_spec (P : edwards.SubgroupPoint) (hp : InSubgroup P) :
    ∃ bs, edwards.SubgroupPoint.compress P = ok bs ∧ toByteVector bs = compress (toModelPoint P) :=
  rust_edwards_compress_spec P hp.1

theorem rust_subgroup_to_bytes_spec (P : edwards.SubgroupPoint) (hp : InSubgroup P) :
    ∃ bs, edwards.SubgroupPoint.to_bytes P = ok bs ∧ toByteVector bs = compress (toModelPoint P) := by
  obtain ⟨bs, e, h⟩ := rust_subgroup_compress_spec P hp
  exact ⟨bs, by simp only [edwards.SubgroupPoint.to_bytes, e, edwards.CompressedPoint.to_bytes, bind_ok], h⟩

theorem rust_subgroup_mul_scalar_spec (P : edwards.SubgroupPoint) (s : scalar.Scalar)
    (hp : InSubgroup P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.SubgroupPoint.mul_scalar P s = ok R ∧ InSubgroup R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨R, e, hR, model⟩ := rust_edwards_mul_scalar_spec P s hp.1 hs
  refine ⟨R, by simp only [edwards.SubgroupPoint.mul_scalar, e, bind_ok], (inSubgroup_iff R hR).mpr ?_, model⟩
  have eq := (pointClass_eq (hp := hR.2)
    (hq := scalarAction_onCurve (ScalarProofs.toNatRust s) hp.1.2)).mpr model
  have classEq := eq.trans (pointClass_scalarAction (ScalarProofs.toNatRust s) hp.1.2)
  exact (congrArg (fun V : EdwardsGroup => nL • V) classEq).trans
    (annihilated_smul nL _ _ ((inSubgroup_iff P hp.1).mp hp))

private theorem usize_choice_bit (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) (i : Usize) :
    scalar.Scalar.bit s i = ok (choiceOfBool ((ScalarProofs.toNatRust s).testBit i.val)) := by
  simpa only [choiceOfBool, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] using
    ScalarProofs.rust_scalar_bit_spec s hs i

private theorem unsigned_window_loop_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s)
    (bit width : Usize) (cap : width.val ≤ 8) (bound : bit.val + width.val ≤ 4294967295)
    (out : U8) (i : Usize) (hi : i.val ≤ width.val)
    (hv : out.val = ScalarProofs.toNatRust s / 2^bit.val % 2^i.val) :
    ∃ r, edwards.unsigned_window_loop s bit width out i = ok r ∧
      r.val = ScalarProofs.toNatRust s / 2^bit.val % 2^width.val := by
  by_cases h : i.val < width.val
  · let atBit := Usize.ofNat (bit.val+i.val) (by change _ ≤ 4294967295; omega)
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have atVal : atBit.val = bit.val + i.val := rfl
    have jval : j.val = i.val + 1 := rfl
    let n := ScalarProofs.toNatRust s
    let flag := n.testBit atBit.val
    have eFlag := usize_choice_bit s hs atBit
    obtain ⟨shifted, eShift, lShift, _⟩ := spec_exists
      (U8.ShiftLeft_spec (choiceOfBool flag) i (by omega))
    have shiftedVal : shifted.val = flag.toNat * 2^i.val := by
      rw [lShift, Nat.shiftLeft_eq]
      have limit := Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val ≤ 7 by omega)
      cases flag <;> simp only [choiceOfBool, Bool.false_eq_true, ite_false, ite_true,
        Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul]
      · simp only [show (0#u8 : U8).val = 0 from rfl, Nat.zero_mul, Nat.zero_mod]
      · simp only [show (1#u8 : U8).val = 1 from rfl, Nat.one_mul]
        apply Nat.mod_eq_of_lt
        have bits : U8.size = 256 := by
          rw [U8.size, U8.numBits, UScalarTy.U8_numBits_eq]
          decide
        rw [bits]
        exact limit.trans_lt (by decide)
    have lower : out.val < 2^i.val := hv ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    have merged : (out ||| shifted).val = out.val + flag.toNat * 2^i.val := by
      change out.val ||| shifted.val = _
      rw [shiftedVal]
      cases flag
      · simp only [Bool.toNat_false, Nat.zero_mul, Nat.or_zero, Nat.add_zero]
      · simpa only [Bool.toNat_true, Nat.one_mul] using Nat.or_two_pow_eq_add_of_lt lower
    have digit : flag.toNat = (n / 2^bit.val) / 2^i.val % 2 := by
      unfold flag
      rw [Nat.testBit_eq_decide_div_mod_eq, atVal, pow_add, ← Nat.div_div_eq_div_mul]
      let d := n / 2^bit.val / 2^i.val % 2
      change (decide (d = 1)).toNat = d
      have bound : d < 2 := Nat.mod_lt _ (by decide)
      by_cases e : d = 1
      · simp only [e, decide_true, Bool.toNat_true]
      · have hz : d = 0 := by omega
        rw [hz]
        rfl
    have recur : (out ||| shifted).val = n / 2^bit.val % 2^j.val := by
      rw [merged, hv, digit, jval, pow_succ]
      have e := Nat.mod_add_div ((n / 2^bit.val) % (2^i.val * 2)) (2^i.val)
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at e
      exact (by simpa only [Nat.mul_comm (2^i.val)] using e)
    obtain ⟨r, er, vr⟩ := unsigned_window_loop_spec s hs bit width cap bound (out ||| shifted) j
      (by omega) recur
    refine ⟨r, ?_, vr⟩
    unfold edwards.unsigned_window_loop at er ⊢
    apply loop_next (y := (out ||| shifted, j)) _ er
    simp only [edwards.unsigned_window_loop.body, show i < width from h, ite_true,
      show bit+i = ok atBit from next_index _ _ _, eFlag, bind_ok, subtle.Choice.unwrap_u8,
      ← show flag = (ScalarProofs.toNatRust s).testBit atBit.val from rfl, eShift, lift,
      show i+1#usize = ok j from next_index _ _ _]
  · have e : i.val = width.val := by omega
    refine ⟨out, ?_, e ▸ hv⟩
    unfold edwards.unsigned_window_loop
    apply loop_last
    simp only [edwards.unsigned_window_loop.body, show ¬i < width from h, ite_false]
termination_by width.val-i.val
decreasing_by change width.val-(i.val+1) < width.val-i.val; omega

private theorem unsigned_window_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s)
    (bit width : Usize) (hbit : bit.val < 413) (_hw : 4 ≤ width.val) (hcap : width.val ≤ 8) :
    ∃ r, edwards.unsigned_window s bit width = ok r ∧
      r.val = ScalarProofs.toNatRust s / 2^bit.val % 2^width.val := by
  exact unsigned_window_loop_spec s hs bit width hcap (by omega) 0#u8 0#usize
    (by change 0 ≤ width.val; omega) (by simp [Nat.mod_one])

def digitValue (digits : Array I8 413#usize) : Int :=
  ∑ i ∈ Finset.range 413, digits[i]!.val * (2 : Int)^i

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
  obtain ⟨carry, ec, nc, _⟩ := spec_exists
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
  obtain ⟨shifted, es, ns, _⟩ := spec_exists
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
  obtain ⟨d, ed, nd⟩ := spec_exists (IScalar.sub_spec lo hi)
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

private theorem digits_write (digits : Array I8 413#usize) (bit : Usize) (d : I8)
    (hb : bit.val < 413) (hz : digits[bit.val]!.val = 0) :
    digitValue (digits.set bit d) = digitValue digits + d.val * (2 : Int)^bit.val := by
  unfold digitValue
  have member : bit.val ∈ Finset.range 413 := Finset.mem_range.mpr hb
  have weight :
      (∑ i ∈ Finset.range 413, if bit.val = i then d.val * (2 : Int)^i else 0) =
        d.val * (2 : Int)^bit.val := by simp only [Finset.sum_ite_eq, member, ite_true]
  rw [← weight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases eq : bit.val = i
  · subst i
    rw [FieldProofs.read_set _ _ _ _ rfl hb, hz, ite_eq_left rfl, zero_mul, zero_add]
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq, ite_eq_right eq, add_zero]

private theorem wnaf_loop_spec (s : scalar.Scalar) (valid : ScalarProofs.ValidRust s)
    (hs : ScalarProofs.toNatRust s < 2^412)
    (width : Usize) (hw : 4 ≤ width.val) (hcap : width.val ≤ 8)
    (digits : Array I8 413#usize) (len : Usize) (carry : U16) (bit : Usize)
    (hbits : len.val ≤ bit.val ∧ len.val ≤ 413)
    (hc : carry.val ≤ 1) (hStop : 413 ≤ bit.val → carry.val = 0)
    (hzero : ∀ i, len.val ≤ i → i < 413 → digits[i]!.val = 0)
    (hvalid : ∀ i < 413, digitBound width.val digits[i]!)
    (leading : carry.val = 0 → 0 < len.val → 0 < digits[len.val-1]!.val)
    (value : digitValue digits + 2^bit.val * pending (ScalarProofs.toNatRust s) bit.val carry.val =
      ScalarProofs.toNatRust s) :
    ∃ out outLen, edwards.wnaf_loop s width digits len carry bit = Result.ok (out,outLen) ∧
      outLen.val ≤ 413 ∧ digitValue out = ScalarProofs.toNatRust s ∧
      (∀ i < 413, digitBound width.val out[i]!) ∧
      (∀ i, outLen.val ≤ i → i < 413 → out[i]!.val = 0) ∧
      (0 < outLen.val → 0 < out[outLen.val-1]!.val) := by
  have wnafSize : edwards.WNAF_BITS = Result.ok 413#usize := by
    rw [edwards.WNAF_BITS.eq_def, edwards.SCALAR_BITS.eq_def]
    exact next_index 412#usize 1#usize (by decide)
  let n := ScalarProofs.toNatRust s
  change digitValue digits + 2^bit.val * pending n bit.val carry.val = n at value
  by_cases h : bit.val < 413
  · obtain ⟨u, eu, nu⟩ := unsigned_window_spec s valid bit width (by omega) (by omega) hcap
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
      have stop : 413 ≤ b.val → carry.val = 0 := by
        intro hh
        have last : bit.val = 412 := by omega
        have top : u.val = 0 := by rw [nu, last, Nat.div_eq_of_lt hs, Nat.zero_mod]
        rw [nwin, top, Nat.zero_add, Nat.mod_eq_of_lt (by omega : carry.val < 2)] at even'
        exact even'
      have state : digitValue digits + 2^b.val * pending n b.val carry.val = n := by
        rw [nb, pow_succ]
        rw [next] at value
        simpa only [nb, mul_assoc] using value
      obtain ⟨o,l,e,hl,ev,hv,hz,hl'⟩ := wnaf_loop_spec s valid hs width hw hcap digits len carry b
        ⟨by omega, hbits.2⟩ hc stop hzero hvalid leading state
      refine ⟨o,l,?_,hl,ev,hv,hz,hl'⟩
      unfold edwards.wnaf_loop at e ⊢
      apply FieldProofs.loop_next (y := (digits,len,carry,b)) _ e
      simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show bit < 413#usize from h, ite_true,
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
      have stop : 413 ≤ j.val → carry'.val = 0 := by
        intro hj
        have top : 412 ≤ bit.val+(width.val-1) := by omega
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
      have ze (i : Nat) (hi : b.val ≤ i) (hh : i < 413) : out[i]!.val = 0 := by
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        exact hzero i (by omega) hh
      have val' (i : Nat) (hi : i < 413) : digitBound width.val out[i]! := by
        by_cases same : bit.val = i
        · rw [FieldProofs.read_set digits bit d i same hi]
          exact Or.inr ⟨dOdd,dBound⟩
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
          exact hvalid i hi
      have lead' (zero : carry'.val = 0) (_ : 0 < b.val) : 0 < out[b.val-1]!.val := by
        have inRange : b.val-1 < (413#usize).val := by change b.val-1 < 413; omega
        rw [FieldProofs.read_set digits bit d (b.val-1) (by omega) inRange,
          nd, zero, Nat.cast_zero, mul_zero, sub_zero]
        omega
      obtain ⟨o,l,e,hl,ev,v,z,hl'⟩ := wnaf_loop_spec s valid hs width hw hcap out b carry' j
        ⟨by omega, by omega⟩ cBound stop ze val' lead' state
      refine ⟨o,l,?_,hl,ev,v,z,hl'⟩
      unfold edwards.wnaf_loop at e ⊢
      apply FieldProofs.loop_next (y := (out,b,carry',j)) _ e
      simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show bit < 413#usize from h, ite_true,
        eu, ← show widened = core.convert.num.FromU16U8.from u from rfl, ewin, lift, even, ite_false, eh, ec, es, ed, cast, FieldProofs.update_ok digits bit d h, eb, ej, out]
  · have stop := hStop (by omega)
    have zeroTail : n / 2^bit.val = 0 :=
      Nat.div_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have equal : digitValue digits = n := by simpa only [pending, stop, zeroTail, Nat.zero_add,
      Nat.cast_zero, mul_zero, add_zero] using value
    refine ⟨digits,len,?_,hbits.2,equal,hvalid,hzero,leading stop⟩
    unfold edwards.wnaf_loop
    apply FieldProofs.loop_last
    simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show ¬ bit < 413#usize from h, ite_false]
termination_by 413-bit.val
decreasing_by
  · change 413-(bit.val+1) < 413-bit.val
    omega
  · change 413-(bit.val+width.val) < 413-bit.val
    omega

theorem wnaf_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s)
    (width : Usize) (hw : 4 ≤ width.val) (hcap : width.val ≤ 8) :
    ∃ digits len, edwards.wnaf s width = Result.ok (digits,len) ∧
      len.val ≤ 413 ∧ digitValue digits = ScalarProofs.toNatRust s ∧
      (∀ i < 413, digitBound width.val digits[i]!) ∧
      (∀ i, len.val ≤ i → i < 413 → digits[i]!.val = 0) ∧
      (0 < len.val → 0 < digits[len.val-1]!.val) := by
  let digits := Array.repeat 413#usize 0#i8
  have hz (i : Nat) (hi : i < 413) : digits[i]!.val = 0 := by
    rw [FieldProofs.read_repeat _ _ hi]
    rfl
  have all_zero : digitValue digits = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hz i (Finset.mem_range.mp hi), zero_mul]
  have bound := Nat.lt_trans hs (by decide : Solidus416Math.nL < 2^412)
  simpa only [edwards.wnaf, digits] using
    wnaf_loop_spec s hs bound width hw hcap digits 0#usize 0#u16 0#usize (by decide)
      (by decide) (fun _ => rfl) (fun i _ hi => hz i hi) (fun i hi => Or.inl (hz i hi))
      (fun _ h => (Nat.not_lt_zero _ h).elim)
      (by rw [all_zero]; simp [pending])


theorem signed_or_zero (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Cached N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hbound : digit.val = 0 ∨ digit.val.natAbs % 2 = 1 ∧ digit.val.natAbs < 2*N.val)
    (hn : N.val ≤ 16) :
    ∃ R, (if digit != 0#i8 then edwards.ExtendedPoint.add_signed A odd.to_slice digit else ok A) = ok R ∧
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

def suffixValue (digits : Array I8 413#usize) (bit : Nat) : Int :=
  ∑ i ∈ (Finset.range 413).filter (bit ≤ ·), digits[i]!.val * (2 : Int)^(i-bit)

theorem suffix_zero (digits : Array I8 413#usize) (bit len : Nat) (hb : len ≤ bit)
    (hz : ∀ i, len ≤ i → i < 413 → digits[i]!.val = 0) :
    suffixValue digits bit = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  rw [hz i (hb.trans hi.2) hi.1, zero_mul]

theorem suffix_step (digits : Array I8 413#usize) (bit : Nat) (hb : bit < 413) :
    suffixValue digits bit = 2*suffixValue digits (bit+1) + digits[bit]!.val := by
  have parts : (Finset.range 413).filter (bit ≤ ·) =
      insert bit ((Finset.range 413).filter (bit+1 ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : bit ∉ (Finset.range 413).filter (bit+1 ≤ ·) := by simp
  simp only [suffixValue, parts, Finset.sum_insert fresh, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  rw [_root_.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [show i-bit = i-(bit+1)+1 by omega, pow_succ]
  ac_rfl

theorem suffix_at_zero (digits : Array I8 413#usize) :
    suffixValue digits 0 = digitValue digits := by
  simp [suffixValue, digitValue]

private theorem single_scalar_loop (P : Point) (hp : OnCurveRust P) (digits : Array I8 413#usize)
    (valid : ∀ i < 413, digitBound 5 digits[i]!) (odd : Array Cached 8#usize)
    (hOdd : OddTable P hp odd 8) (acc : Projective) (ha : OnCurveProjective acc)
    (bit : Usize) (hb : 1 ≤ bit.val ∧ bit.val < 413)
    (hAcc : projectiveClass acc ha = suffixValue digits bit.val • rustClass P hp) :
    ∃ R, edwards.ExtendedPoint.vartime_mul_scalar_loop digits bit odd acc = ok R ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = suffixValue digits 1 • rustClass P hp := by
  by_cases more : 1 < bit.val
  · let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 413 := by omega
    have jb₁ : j.val+1 = bit.val := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ hb.1
    let d := digits[j.val]!
    have next : ∃ S, (if d = 0#i8 then edwards.ProjectivePoint.double acc else do
        let D ← edwards.ProjectivePoint.double_to_extended acc
        let Q ← edwards.ExtendedPoint.signed_multiple odd.to_slice d
        edwards.ExtendedPoint.add_to_projective D Q) = ok S ∧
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
    unfold edwards.ExtendedPoint.vartime_mul_scalar_loop at eR ⊢
    apply loop_next (y := (j,S)) _ eR
    simp only [edwards.ExtendedPoint.vartime_mul_scalar_loop.body, show 1#usize < bit from more,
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
    · unfold edwards.ExtendedPoint.vartime_mul_scalar_loop
      apply loop_last
      simp only [edwards.ExtendedPoint.vartime_mul_scalar_loop.body, show ¬ 1#usize < bit from more, ite_false]
    · rwa [show bit.val = 1 by omega] at hAcc
termination_by bit.val
decreasing_by change bit.val-1 < bit.val; omega

private theorem vartime_mul_scalar_class (P : Point) (s : scalar.Scalar)
    (hp : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.ExtendedPoint.vartime_mul_scalar P s = ok R ∧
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
    simp +zetaHave only [edwards.ExtendedPoint.vartime_mul_scalar, eW, bind_ok]
    exact eI
  · have nonzero : 0 < bit.val := by
      have nn : bit.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      omega
    let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 413 := by omega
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
    obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
    obtain ⟨top,eTop,hTop,lTop⟩ := add_cached_class I odd[idx.val]! hI (ho idx.val hi)
    have coeff : (2*idx.val+1 : Nat) = d.val.natAbs := by omega
    have asInt : (d.val.natAbs : Int) = d.val := by omega
    have identityClass : rustClass I hI = 0 :=
      (pointClass_eq_of_eq lI hI.2 identity_onCurve).trans pointClass_identity
    have init : rustClass top hTop = suffixValue digits j.val • rustClass P hp := by
      rw [suffix_step digits j.val jb, jb₁, suffix_zero _ _ _ le_rfl tail, mul_zero, zero_add,
        lTop, identityClass, zero_add, coeff, ← natCast_zsmul, asInt]
    have beginCall :
        edwards.ExtendedPoint.vartime_mul_scalar P s = (do
          if j = 0#usize then ok top else
            let A ← edwards.ExtendedPoint.vartime_mul_scalar_loop digits j odd (project top)
            let D ← edwards.ProjectivePoint.double_to_extended A
            let d ← Array.index_usize digits 0#usize
            if d = 0#i8 then ok D else edwards.ExtendedPoint.add_signed D odd.to_slice d) := by
      simp only [edwards.ExtendedPoint.vartime_mul_scalar, eW, bind_ok]
      change (if bit = 0#usize then _ else _) = _
      simp only [zero, ite_false, eo, ej, index_ok digits j jb, ← show d = digits[j.val]! from rfl,
        ei, index_ok odd idx hi, eI, eTop, rust_edwards_projective, lift, bind_ok]
    by_cases zj : j = 0#usize
    · refine ⟨top, by rw [beginCall, ite_eq_left zj], hTop, ?_⟩
      rw [zj, show (0#usize).val = 0 from rfl, suffix_at_zero, nW, natCast_zsmul] at init
      exact init
    · have jpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => zj (UScalar.eq_of_val_eq e))
      have hProject := project_onCurve top hTop
      have projectInit : projectiveClass (project top) hProject =
          suffixValue digits j.val • rustClass P hp :=
        (projectiveClass_project _ hTop _).trans init
      obtain ⟨A, eA, ha, la⟩ := single_scalar_loop P hp digits valid odd ho
        (project top) hProject j ⟨jpos, jb⟩ projectInit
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
      · rw [lr, ld, la, smul_smul, ← add_zsmul, ← suffix_step digits 0 (by decide : 0 < 413),
          suffix_at_zero, nW, natCast_zsmul]


theorem rust_edwards_vartime_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hp : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.ExtendedPoint.vartime_mul_scalar P s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨R, e, h, c⟩ := vartime_mul_scalar_class P s hp hs
  exact ⟨R, e, h, pointClass_eq.mp (c.trans (pointClass_scalarAction _ hp.2).symm)⟩

private theorem niels_add_or_zero (A : Point) (ha : OnCurveRust A) (d : I8)
    (hd : digitBound 8 d) (table : Array Niels 64#usize)
    (et : edwards.basepoint_tables.BASEPOINT_ODD = ok table)
    (ht : ∀ i < 64, ValidNiels table[i]! ∧ OnCurve (nielsModel table[i]!) ∧
      ProjEq (nielsModel table[i]!) (scalarAction (2*i+1) G_E_L)) :
    ∃ R, (if d != 0#i8 then do
        let Q ← edwards.signed_basepoint d
        edwards.ExtendedPoint.add_niels A Q
      else ok A) = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha + d.val • baseClass := by
  by_cases zero : d = 0#i8
  · subst d
    exact ⟨A, rfl, ha, by rw [show (0#i8).val = 0 from rfl, zero_zsmul, add_zero]⟩
  · have nz : d.val ≠ 0 := fun e => zero (IScalar.eq_of_val_eq e)
    obtain ⟨parity, bound⟩ := hd.resolve_left nz
    obtain ⟨Q, eQ, vQ, hQ, lQ⟩ := signed_basepoint_spec d parity bound table et ht
    obtain ⟨R, eR, _, hR, lR⟩ := rust_edwards_add_niels A Q ha vQ hQ
    exact ⟨R, by simp only [ite_eq_left (bne_iff_ne.mpr zero), eQ, eR, bind_ok],
      hR, lR.trans (by rw [lQ])⟩

private theorem double_scalar_loop (P : Point) (hp : OnCurveRust P)
    (aDigits bDigits : Array I8 413#usize)
    (aBound : ∀ i < 413, digitBound 5 aDigits[i]!)
    (bBound : ∀ i < 413, digitBound 8 bDigits[i]!)
    (aOdd : Array Cached 8#usize) (aSpec : OddTable P hp aOdd 8)
    (bOdd : Array Niels 64#usize) (ebOdd : edwards.basepoint_tables.BASEPOINT_ODD = ok bOdd)
    (bSpec : ∀ i < 64, ValidNiels bOdd[i]! ∧ OnCurve (nielsModel bOdd[i]!) ∧
      ProjEq (nielsModel bOdd[i]!) (scalarAction (2*i+1) G_E_L))
    (len : Usize) (hLen : len.val ≤ 413)
    (zA : suffixValue aDigits len.val = 0) (zB : suffixValue bDigits len.val = 0)
    (acc : Projective) (hAcc : OnCurveProjective acc) (bit : Usize)
    (hBit : 1 ≤ bit.val ∧ bit.val ≤ len.val)
    (hSum : projectiveClass acc hAcc = suffixValue aDigits bit.val • rustClass P hp +
      suffixValue bDigits bit.val • baseClass) :
    ∃ R, edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop aDigits bDigits aOdd len acc bit =
      ok R ∧ ∃ hR : OnCurveProjective R, projectiveClass R hR =
        suffixValue aDigits 1 • rustClass P hp + suffixValue bDigits 1 • baseClass := by
  by_cases h : 1 < bit.val
  · let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 413 := by omega
    have jb₁ : j.val+1 = bit.val := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ hBit.1
    let last := Usize.ofNatCore (len.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) len.bv.isLt)
    have nlast : last.val = len.val-1 := rfl
    have elast : len - 1#usize = ok last := sub_ok _ _ (by change 1 ≤ len.val; omega)
    let a := aDigits[j.val]!
    let b := bDigits[j.val]!
    obtain ⟨D, eD, hD, lD⟩ : ∃ D,
        (if j = last then edwards.ExtendedPoint.IDENTITY
          else edwards.ProjectivePoint.double_to_extended acc) = ok D ∧
        ∃ hD : OnCurveRust D, rustClass D hD = (2 : Int) • projectiveClass acc hAcc := by
      by_cases first : j = last
      · obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
        have top : bit.val = len.val := by
          have eq := congrArg UScalar.val first
          omega
        exact ⟨I, by rw [ite_eq_left first]; exact eI, hI,
          by simp only [rustClass, lI, pointClass_identity, hSum, top, zA, zB, zero_zsmul,
            add_zero, smul_zero]⟩
      · obtain ⟨D, eD, hD, lD⟩ := projective_double_to_extended_class acc hAcc
        exact ⟨D, by rw [ite_eq_right first]; exact eD, hD, lD⟩
    have advance (S : Projective) (hS : OnCurveProjective S)
        (lS : projectiveClass S hS =
          (2 : Int) • projectiveClass acc hAcc + a.val • rustClass P hp + b.val • baseClass) :
        projectiveClass S hS =
          suffixValue aDigits j.val • rustClass P hp + suffixValue bDigits j.val • baseClass := by
      rw [lS, hSum, smul_add, smul_smul, smul_smul,
        suffix_step aDigits j.val jb, suffix_step bDigits j.val jb, jb₁, add_zsmul, add_zsmul]
      ac_rfl
    have next (S : Projective) (hS : OnCurveProjective S)
        (lS : projectiveClass S hS =
          (2 : Int) • projectiveClass acc hAcc + a.val • rustClass P hp + b.val • baseClass)
        (step : edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop.body
            aDigits bDigits aOdd len acc bit = ok (cont (S,j))) :
        ∃ R, edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop aDigits bDigits aOdd len acc bit =
          ok R ∧ ∃ hR : OnCurveProjective R, projectiveClass R hR =
            suffixValue aDigits 1 • rustClass P hp + suffixValue bDigits 1 • baseClass := by
      obtain ⟨R,eR,hR,lR⟩ := double_scalar_loop P hp aDigits bDigits aBound bBound aOdd aSpec
        bOdd ebOdd bSpec len hLen zA zB S hS j (by omega) (advance S hS lS)
      exact ⟨R, loop_next step eR, hR, lR⟩
    by_cases bz : b = 0#i8
    · have bv : b.val = 0 := congrArg IScalar.val bz
      by_cases az : a = 0#i8
      · have av : a.val = 0 := congrArg IScalar.val az
        obtain ⟨S, eS, hS, lS⟩ := projective_double_class acc hAcc
        apply next S hS (by simpa only [av, bv, zero_zsmul, add_zero] using lS)
        simp only [edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop.body,
          show 1#usize < bit from h, ite_true, ej, index_ok aDigits j jb, index_ok bDigits j jb,
          ← show a = aDigits[j.val]! from rfl, ← show b = bDigits[j.val]! from rfl, az, bz,
          eS, bind_ok]
      · obtain ⟨parity, bound⟩ := (aBound _ jb).resolve_left (fun e => az (IScalar.eq_of_val_eq e))
        change a.val.natAbs < 16 at bound
        obtain ⟨Q, eQ, hQ⟩ := signed_multiple_spec P hp aOdd aSpec a
          (by omega) (by change a.val.natAbs / 2 < 8; omega) parity
        obtain ⟨S, eS, hS, lS⟩ := add_to_projective_class D Q hD hQ
        apply next S hS (by rw [lS, lD, bv, zero_zsmul, add_zero])
        simp only [edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop.body,
          show 1#usize < bit from h, ite_true, ej, index_ok aDigits j jb, index_ok bDigits j jb,
          ← show a = aDigits[j.val]! from rfl, ← show b = bDigits[j.val]! from rfl, az, bz,
          ite_false, elast, eD, eQ, eS, lift, bind_ok]
    · obtain ⟨parity, bound⟩ := (bBound _ jb).resolve_left (fun e => bz (IScalar.eq_of_val_eq e))
      obtain ⟨T, eT, hT, lT⟩ := signed_or_zero D P hD hp aOdd aSpec a (aBound _ jb) (by decide)
      obtain ⟨Q, eQ, vQ, hQ, lQ⟩ := signed_basepoint_spec b parity bound bOdd ebOdd bSpec
      obtain ⟨S, _, eS, hS, lS⟩ := rust_edwards_add_niels T Q hT vQ hQ
      apply next (project S) (project_onCurve S hS)
      · rw [projectiveClass_project S hS, lS, lT, lD, lQ]
      · by_cases az : a = 0#i8
        · have picked : (if (0#i8 != 0#i8) = true then do
              let slice ← lift aOdd.to_slice
              edwards.ExtendedPoint.add_signed D slice 0#i8
            else ok D) = ok T := by simpa only [az, lift, bind_ok] using eT
          simp only [edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop.body,
            show 1#usize < bit from h, ite_true, ej, index_ok aDigits j jb, index_ok bDigits j jb,
            ← show a = aDigits[j.val]! from rfl, ← show b = bDigits[j.val]! from rfl, az, bz,
            ite_false, elast, eD, picked, eQ, eS, bind_ok]
        · simp only [edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop.body,
            show 1#usize < bit from h, ite_true, ej, index_ok aDigits j jb, index_ok bDigits j jb,
            ← show a = aDigits[j.val]! from rfl, ← show b = bDigits[j.val]! from rfl, az, bz,
            ite_false, elast, eD, eT, eQ, eS, lift, bind_ok]
  · refine ⟨acc, ?_, hAcc, ?_⟩
    · unfold edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop
      apply loop_last
      simp only [edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop.body,
        show ¬ 1#usize < bit from h, ite_false]
    · simpa only [show bit.val = 1 by omega] using hSum
termination_by bit.val
decreasing_by change bit.val-1 < bit.val; omega

theorem rust_edwards_vartime_double_scalar_mul_basepoint_spec
    (a : scalar.Scalar) (P : Point) (b : scalar.Scalar) (hp : OnCurveRust P)
    (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R)
        (Solidus416Math.Liquidus416.add (scalarAction (ScalarProofs.toNatRust a) (toModelPoint P))
          (scalarAction (ScalarProofs.toNatRust b) G_E_L)) := by
  obtain ⟨ad,al,ea,hal,na,va,za,_⟩ := wnaf_spec a ha 5#usize (by decide) (by decide)
  obtain ⟨bd,bl,eb,hbl,nb,vb,zb,_⟩ := wnaf_spec b hb 8#usize (by decide) (by decide)
  obtain ⟨ao,eo,ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
  obtain ⟨bo,ebo,hbo⟩ := basepoint_odd_spec
  obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
  obtain ⟨J,eJ,eP⟩ := rust_projective_identity
  have eqIJ : I = J := Result.ok_injective (eI.symm.trans eJ)
  subst J
  let len := core.cmp.impls.OrdUsize.max al bl
  have nlen : len.val = max al.val bl.val := core.cmp.impls.OrdUsize.max_val ..
  have hlen : len.val ≤ 413 := by rw [nlen]; exact max_le hal hbl
  have zea := suffix_zero ad len.val al.val (nlen ▸ Nat.le_max_left al.val bl.val) za
  have zeb := suffix_zero bd len.val bl.val (nlen ▸ Nat.le_max_right al.val bl.val) zb
  suffices out : ∃ R, edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = digitValue ad • rustClass P hp + digitValue bd • baseClass by
    obtain ⟨R,eR,hR,lR⟩ := out
    refine ⟨R,eR,hR,?_⟩
    apply (pointClass_eq (hp := hR.2) (hq := Solidus416Math.Liquidus416.add_complete
      (scalarAction_onCurve _ hp.2) (scalarAction_onCurve _ G_E_L_onCurve))).mp
    rw [pointClass_add (scalarAction_onCurve _ hp.2) (scalarAction_onCurve _ G_E_L_onCurve),
      pointClass_scalarAction _ hp.2, pointClass_scalarAction _ G_E_L_onCurve,
      ← natCast_zsmul, ← natCast_zsmul, ← na, ← nb]
    exact lR
  have start : rustClass I hI = 0 :=
    (pointClass_eq_of_eq lI hI.2 _).trans pointClass_identity
  by_cases zero : len = 0#usize
  · have eq : len.val = 0 := congrArg UScalar.val zero
    rw [eq, suffix_at_zero] at zea zeb
    refine ⟨I, ?_, hI, by rw [start, zea, zeb, zero_zsmul, zero_zsmul, add_zero]⟩
    simp +zetaHave only [edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint, ea, eb, eo,
      lift, bind_ok]
    change (if len = 0#usize then edwards.ExtendedPoint.IDENTITY else _) = _
    rw [ite_eq_left zero, eI]
  · have pos : 1 ≤ len.val := Nat.pos_of_ne_zero (fun e => zero (UScalar.eq_of_val_eq e))
    obtain ⟨R,eR,hR,lR⟩ := double_scalar_loop P hp ad bd va vb ao ho bo ebo hbo len hlen zea zeb
      (project I) (project_onCurve _ hI) len ⟨pos, le_rfl⟩
      (by rw [projectiveClass_project I hI, start, zea, zeb, zero_zsmul, zero_zsmul, add_zero])
    obtain ⟨D,eD,hD,lD⟩ : ∃ D,
        (if len = 1#usize then edwards.ExtendedPoint.IDENTITY
          else edwards.ProjectivePoint.double_to_extended R) = ok D ∧
        ∃ hD : OnCurveRust D, rustClass D hD = (2 : Int) • projectiveClass R hR := by
      by_cases first : len = 1#usize
      · have eq : len.val = 1 := congrArg UScalar.val first
        rw [eq] at zea zeb
        exact ⟨I, by rw [ite_eq_left first]; exact eI, hI,
          by rw [start, lR, zea, zeb, zero_zsmul, zero_zsmul, add_zero, smul_zero]⟩
      · obtain ⟨D, eD, hD, lD⟩ := projective_double_to_extended_class R hR
        exact ⟨D, by rw [ite_eq_right first]; exact eD, hD, lD⟩
    obtain ⟨T,eT,hT,lT⟩ := signed_or_zero D P hD hp ao ho ad[0]! (va 0 (by decide)) (by decide)
    obtain ⟨S,eS,hS,lS⟩ := niels_add_or_zero T hT bd[0]! (vb 0 (by decide)) bo ebo hbo
    refine ⟨S, ?_, hS, ?_⟩
    · simp +zetaHave only [edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint, ea, eb, eo,
        lift, bind_ok]
      change (if len = 0#usize then edwards.ExtendedPoint.IDENTITY else _) = _
      simp only [zero, ite_false, eP, bind_ok,
        index_ok ad 0#usize (by decide), index_ok bd 0#usize (by decide),
        show (0#usize).val = 0 from rfl]
      change Aeneas.Std.bind
        (edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint_loop ad bd ao len (project I) len)
        (fun Q => Aeneas.Std.bind
          (if len = 1#usize then edwards.ExtendedPoint.IDENTITY
            else edwards.ProjectivePoint.double_to_extended Q)
          (fun A => Aeneas.Std.bind
            (if ad[0]! != 0#i8 then edwards.ExtendedPoint.add_signed A ao.to_slice ad[0]! else ok A)
            (fun T => if bd[0]! != 0#i8 then
                Aeneas.Std.bind (edwards.signed_basepoint bd[0]!) (edwards.ExtendedPoint.add_niels T)
              else ok T))) = _
      rw [eR, bind_ok, eD, bind_ok, eT, bind_ok]
      exact eS
    · rw [lS, lT, lD, lR, smul_add, smul_smul, smul_smul, ← suffix_at_zero, ← suffix_at_zero,
        suffix_step ad 0 (by decide), suffix_step bd 0 (by decide), add_zsmul, add_zsmul]
      ac_rfl


def combBit (bytes : Array U8 52#usize) (i : Nat) : Bool :=
  if i+1 < 416 then byteBit bytes (i+1) else decide (i+1 = 420)

def combTop (bytes : Array U8 52#usize) (c r : Nat) : Bool :=
  combBit bytes (r+84*c+70)

def relativeBit (bytes : Array U8 52#usize) (c r t : Nat) : Bool :=
  Bool.xor (combBit bytes (r+84*c+14*t)) (!combTop bytes c r)

def toothPrefix (bytes : Array U8 52#usize) (c r j : Nat) : Nat :=
  ∑ t ∈ Finset.range j, (relativeBit bytes c r t).toNat * 2^t

theorem toothPrefix_bound (bytes : Array U8 52#usize) (c r j : Nat) :
    toothPrefix bytes c r j < 2^j := by
  induction j with
  | zero => simp [toothPrefix]
  | succ j ih =>
    rw [toothPrefix, Finset.sum_range_succ, ← toothPrefix, pow_succ]
    cases relativeBit bytes c r j <;> simp_all <;> omega

def combColumn (bytes : Array U8 52#usize) (c r : Nat) : Int :=
  signValue (combTop bytes c r) * combWeight c (toothPrefix bytes c r 5)

theorem comb_column_value (bytes : Array U8 52#usize) (c r : Nat) :
    combColumn bytes c r =
      ∑ t ∈ Finset.range 6, signValue (combBit bytes (r+84*c+14*t)) * 2^(84*c+14*t) := by
  let a := combBit bytes (r+84*c+14*0)
  let b := combBit bytes (r+84*c+14*1)
  let d := combBit bytes (r+84*c+14*2)
  let e := combBit bytes (r+84*c+14*3)
  let f := combBit bytes (r+84*c+14*4)
  let top := combTop bytes c r
  have packed : ∀ a b d e f top : Bool,
      let m := (Bool.xor a (!top)).toNat + 2*(Bool.xor b (!top)).toNat +
        4*(Bool.xor d (!top)).toNat + 8*(Bool.xor e (!top)).toNat +
        16*(Bool.xor f (!top)).toNat
      signValue top * signValue (m.testBit 0) = signValue a ∧
      signValue top * signValue (m.testBit 1) = signValue b ∧
      signValue top * signValue (m.testBit 2) = signValue d ∧
      signValue top * signValue (m.testBit 3) = signValue e ∧
      signValue top * signValue (m.testBit 4) = signValue f := by
    decide +kernel
  have digit : toothPrefix bytes c r 5 =
      (Bool.xor a (!top)).toNat + 2*(Bool.xor b (!top)).toNat +
        4*(Bool.xor d (!top)).toNat + 8*(Bool.xor e (!top)).toNat +
        16*(Bool.xor f (!top)).toNat := by
    simp only [toothPrefix, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reducePow,
      mul_one, mul_comm _ 2, mul_comm _ 4, mul_comm _ 8, mul_comm _ 16, relativeBit, a, b, d, e, f, top]
  obtain ⟨h0,h1,h2,h3,h4⟩ := packed a b d e f top
  rw [← digit] at h0 h1 h2 h3 h4
  have weight :
      combWeight c (toothPrefix bytes c r 5) =
        (2 : Int)^(84*c+70) +
          ∑ t ∈ Finset.range 5, signValue ((toothPrefix bytes c r 5).testBit t) * 2^(84*c+14*t) := rfl
  change signValue top * combWeight c (toothPrefix bytes c r 5) = _
  rw [weight, mul_add, Finset.mul_sum,
    Finset.sum_range_succ (fun t : Nat => signValue (combBit bytes (r+84*c+14*t)) * (2 : Int)^(84*c+14*t)) 5,
    _root_.add_comm (signValue top * (2 : Int)^(84*c+70))]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← mul_assoc,
    h0, h1, h2, h3, h4, a, b, d, e, f]

def combRow (bytes : Array U8 52#usize) (r : Nat) : Int :=
  ∑ c ∈ Finset.range 5, combColumn bytes c r

theorem comb_row_value (bytes : Array U8 52#usize) :
    (∑ r ∈ Finset.range 14, combRow bytes r * 2^r) =
      (readDigits 256 (fun i => bytes.val[i]!.val) 52 : Int) + 1 - (byteBit bytes 0).toNat := by
  have regroup :
      (∑ r ∈ Finset.range 14, combRow bytes r * 2^r) =
        ∑ i ∈ Finset.range 420, signValue (combBit bytes i) * 2^i := by
    change _ = ∑ i ∈ Finset.range (14*30), _
    rw [block_sum _ 14 30, block_sum _ 6 5]
    simp only [combRow, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range 14) (t := Finset.range 5)]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [comb_column_value, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro r hr
    rw [show 14*(6*c+t)+r = 84*c+14*t+r by omega,
      show r+84*c+14*t = 84*c+14*t+r by omega]
    simp only [pow_add, mul_assoc]
  have geom (n : Nat) : (∑ i ∈ Finset.range n, (2 : Int)^i) = 2^n-1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have upper :
      (∑ i ∈ Finset.range 420, ((combBit bytes i).toNat : Int) * 2^i) =
        (∑ i ∈ Finset.range 415, ((byteBit bytes (i+1)).toNat : Int) * 2^i) + 2^419 := by
    have low : (∑ i ∈ Finset.range 415, ((combBit bytes i).toNat : Int) * 2^i) =
        ∑ i ∈ Finset.range 415, ((byteBit bytes (i+1)).toNat : Int) * 2^i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [combBit, ite_eq_left (by have := Finset.mem_range.mp hi; omega)]
    change (∑ i ∈ Finset.range (415+1+1+1+1+1), _) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, low]
    simp [combBit]
  have digits := congrArg (fun n : Nat => (n : Int)) (byte_bits_value bytes)
  push_cast at digits
  rw [Finset.sum_range_succ'] at digits
  simp only [pow_succ, pow_zero, mul_one, ← mul_assoc] at digits
  rw [← Finset.sum_mul] at digits
  rw [regroup]
  simp only [signValue, sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, upper, geom]
  rw [pow_succ (2 : Int) 419]
  linarith only [digits]

theorem comb_teeth (bytes : Array U8 52#usize) (row comb tooth : Usize)
    (hr : row.val < 14) (hc : comb.val < 5) (ht : tooth.val ≤ 5)
    (offset : Usize) (hoff : offset.val = row.val+84*comb.val+1)
    (digit : U8) (hd : digit.val = toothPrefix bytes comb.val row.val tooth.val) :
    ∃ out, edwards.ExtendedPoint.mul_base_loop0_loop0_loop0 5#usize ⟨bytes⟩ offset
      (bitByte (!combTop bytes comb.val row.val)) digit tooth = ok out ∧
      out.val = toothPrefix bytes comb.val row.val 5 := by
  by_cases h : tooth.val < 5
  · let delta := Usize.ofNat (14*tooth.val) (by change _ ≤ 4294967295; omega)
    let bit := Usize.ofNat (row.val+84*comb.val+14*tooth.val+1) (by change _ ≤ 4294967295; omega)
    have eDelta : 14#usize * tooth = ok delta := mul_index _ _ _
    have eBit : offset + delta = ok bit := by
      rw [next_index offset delta (by change offset.val + 14*tooth.val ≤ 4294967295; omega)]
      exact congrArg ok (UScalar.eq_of_val_eq (by
        change offset.val + 14*tooth.val = row.val+84*comb.val+14*tooth.val+1
        omega))
    have nBit : bit.val = row.val+84*comb.val+14*tooth.val+1 := rfl
    have bi : bit.val < 416 := by omega
    have input := read_byte_bit bytes bit bi
    let b := relativeBit bytes comb.val row.val tooth.val
    have same : bitByte (byteBit bytes bit.val) ^^^ bitByte (!combTop bytes comb.val row.val) =
        bitByte b := by
      change _ = bitByte (relativeBit bytes comb.val row.val tooth.val)
      rw [bitByte_xor, nBit, relativeBit, combBit, ite_eq_left (nBit ▸ bi)]
    obtain ⟨packed, ePacked, lPacked, _⟩ := spec_exists
      (U8.ShiftLeft_spec (bitByte b) tooth (by omega))
    have powBound : 2^tooth.val ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : tooth.val ≤ 5)
    have lPacked' : packed.val = b.toNat * 2^tooth.val := by
      rw [lPacked, Nat.shiftLeft_eq, bitByte, UScalar.cast_fromBool_val_eq]
      apply Nat.mod_eq_of_lt
      rw [U8.size, U8.numBits, UScalarTy.U8_numBits_eq]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul]
      · decide
      · exact powBound.trans_lt (by decide)
    let next := Usize.ofNat (tooth.val+1) (by change _ ≤ 4294967295; omega)
    have nn : next.val = tooth.val+1 := rfl
    have en : tooth + 1#usize = ok next := next_index _ _ _
    have nextDigit : (digit ||| packed).val = toothPrefix bytes comb.val row.val next.val := by
      change digit.val ||| packed.val = _
      rw [lPacked', nn, toothPrefix, Finset.sum_range_succ, ← toothPrefix, ← hd]
      change digit.val ||| (b.toNat * 2^tooth.val) = digit.val + b.toNat*2^tooth.val
      have small : digit.val < 2^tooth.val := hd ▸ toothPrefix_bound bytes comb.val row.val tooth.val
      cases b
      · simp
      · simpa only [Bool.toNat_true, Nat.one_mul] using Nat.or_two_pow_eq_add_of_lt small
    obtain ⟨out, tail, model⟩ := comb_teeth bytes row comb next hr hc (by omega) offset hoff (digit ||| packed) nextDigit
    refine ⟨out, ?_, model⟩
    unfold edwards.ExtendedPoint.mul_base_loop0_loop0_loop0 at tail ⊢
    apply loop_next (y := (digit ||| packed, next)) _ tail
    simp only [edwards.ExtendedPoint.mul_base_loop0_loop0_loop0.body, show tooth < 5#usize from h,
      ite_true, edwards.COMB_ROWS.eq_def, eDelta, eBit, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      bind_ok, lift]
    have step : (do
        let v ← (do let index ← bit >>> 3#i32
                    let a ← Array.index_usize bytes index
                    let x ← a >>> (bit &&& 7#usize)
                    ok (x &&& 1#u8))
        let top ← (v ^^^ bitByte (!combTop bytes comb.val row.val)) <<< tooth
        let k ← tooth + 1#usize
        ok (cont (digit ||| top, k) : ControlFlow (U8 × Usize) U8)) =
          ok (cont (digit ||| packed, next)) := by
      simp [input, Aeneas.Std.bind_ok, same, ePacked, en]
    simpa only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok] using step
  · have eq : tooth.val = 5 := by omega
    refine ⟨digit, ?_, by rw [hd, eq]⟩
    unfold edwards.ExtendedPoint.mul_base_loop0_loop0_loop0
    apply loop_last
    simp only [edwards.ExtendedPoint.mul_base_loop0_loop0_loop0.body, show ¬ tooth < 5#usize from h,
      ite_false]
termination_by 5 - tooth.val
decreasing_by change 5-(tooth.val+1) < 5-tooth.val; omega

private theorem comb_call_step (bytes : Array U8 52#usize) (r : Usize) (hr : r.val < 14)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = ok table) (ht : CombSpec table)
    (A : Point) (ha : OnCurveRust A) (c : Usize) (hc : c.val < 5) :
    ∃ R j, j.val = c.val+1 ∧ edwards.ExtendedPoint.mul_base_loop0_loop0.body ⟨bytes⟩ r ⟨A⟩ c =
        ok (cont (zeroize.Zeroizing.mk R,j)) ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        (if c = 4#usize ∧ r ≠ 0#usize then (2 : Int) else 1) •
          (rustClass A ha + combColumn bytes c.val r.val • baseClass) := by
  let base := Usize.ofNat (84*c.val) (by change _ ≤ 4294967295; omega)
  let rowBase := Usize.ofNat (r.val+84*c.val) (by change _ ≤ 4294967295; omega)
  let top := Usize.ofNat (r.val+84*c.val+71) (by change _ ≤ 4294967295; omega)
  have eBase : 84#usize * c = ok base := mul_index _ _ _
  have eRow : r + base = ok rowBase := next_index _ _ _
  let offset := Usize.ofNat (r.val+84*c.val+1) (by change _ ≤ 4294967295; omega)
  have eOffset : rowBase + 1#usize = ok offset := next_index _ _ _
  have eTop : offset + 70#usize = ok top := next_index _ _ _
  have nTop : top.val = r.val+84*c.val+71 := rfl
  let b := combTop bytes c.val r.val
  let sign := bitByte (!b)
  have eChoice := choice_from_bit sign (bitByte_binary _)
  have readTop :
      (if top < 416#usize then (do
        let index ← top >>> 3#i32
        let a ← Array.index_usize bytes index
        let x ← a >>> (top &&& 7#usize)
        ok (x &&& 1#u8))
      else ok (UScalar.cast_fromBool .U8 (top = 420#usize))) = ok (bitByte b) := by
    have bit : r.val+84*c.val+70+1 = top.val := rfl
    unfold b combTop combBit
    rw [bit]
    by_cases h : top.val < 416
    · rw [ite_eq_left (show top < 416#usize from h), ite_eq_left h]
      exact read_byte_bit bytes top h
    · rw [ite_eq_right (show ¬ top < 416#usize from h), ite_eq_right h]
      have eq : (top = 420#usize) ↔ top.val = 420 :=
        ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
      simp only [eq, bitByte]
  obtain ⟨digit, ed, nd⟩ := comb_teeth bytes r c 0#usize hr hc (by decide) offset rfl 0#u8 (by simp [toothPrefix])
  have bd : digit.val < 32 := nd ▸ toothPrefix_bound _ _ _ _
  let Q := (table[c.val]!)[digit.val]!
  obtain ⟨vQ, hQ, lQ⟩ := ht c.val hc digit.val bd
  change ValidNiels Q at vQ
  change OnCurve (nielsModel Q) at hQ
  change pointClass (nielsModel Q) hQ = _ at lQ
  have select := rust_niels_select_spec table[c.val]! digit bd (fun i h => (ht c.val hc i h).1)
  obtain ⟨N, eN, vN, lN⟩ := rust_niels_neg Q vQ
  obtain ⟨T, eT, vT, zT, oT⟩ := rust_niels_conditional_select Q N vQ vN sign (bitByte_binary _)
  have lT : nielsModel T = if b then nielsModel Q else neg (nielsModel Q) := by
    cases eb : b
    · rw [ite_eq_right Bool.false_ne_true, oT (congrArg (fun b => bitByte (!b)) eb), lN]
    · rw [ite_eq_left rfl, zT (congrArg (fun b => bitByte (!b)) eb)]
  have hT : OnCurve (nielsModel T) := by
    rw [lT]
    split
    · exact hQ
    · exact Solidus416Math.Liquidus416.neg_onCurve hQ
  obtain ⟨S, eS, eP, hS, lS⟩ := rust_edwards_add_niels A T ha vT hT
  obtain ⟨R, eR, hR, lR⟩ : ∃ R,
      (if r != 0#usize then
        if c = 4#usize then
          (do let P ← edwards.ExtendedPoint.add_niels_to_projective A T
              edwards.ProjectivePoint.double_to_extended P)
        else edwards.ExtendedPoint.add_niels A T
      else edwards.ExtendedPoint.add_niels A T) = ok R ∧
      ∃ hR : OnCurveRust R,
        rustClass R hR = (if c = 4#usize ∧ r ≠ 0#usize then (2 : Int) else 1) • rustClass S hS := by
    by_cases h : c = 4#usize ∧ r ≠ 0#usize
    · obtain ⟨D, eD, hD, lD⟩ := projective_double_to_extended_class (project S) (project_onCurve S hS)
      exact ⟨D, by simp only [h.1, ite_true, ite_eq_left (bne_iff_ne.mpr h.2), eP, bind_ok, eD],
        hD, by rw [ite_eq_left h]; simpa only [projectiveClass_project S hS] using lD⟩
    · refine ⟨S, ?_, hS, by rw [ite_eq_right h, one_zsmul]⟩
      by_cases zero : r = 0#usize
      · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ite_false, eS]
      · have ne : c ≠ 4#usize := fun eq => h ⟨eq,zero⟩
        simp only [ite_eq_left (bne_iff_ne.mpr zero), ne, ite_false, eS]
  let j := Usize.ofNat (c.val+1) (by change _ ≤ 4294967295; omega)
  have ej : c + 1#usize = ok j := next_index _ _ _
  have five : 6#usize - 1#usize = ok 5#usize := sub_ok _ _ (by decide)
  have seventy : 5#usize * 14#usize = ok 70#usize := mul_index _ _ (by decide)
  have stride : 6#usize * 14#usize = ok 84#usize := mul_index _ _ (by decide)
  have endBit : 84#usize * 5#usize = ok 420#usize := mul_index _ _ (by decide)
  have byteBits : 52#usize * 8#usize = ok 416#usize := mul_index _ _ (by decide)
  have lastComb : 5#usize - 1#usize = ok 4#usize := sub_ok _ _ (by decide)
  refine ⟨R, j, rfl, ?_, hR, ?_⟩
  · simp only [edwards.ExtendedPoint.mul_base_loop0_loop0.body, edwards.COMB_COUNT.eq_def,
      edwards.COMB_ROWS.eq_def, edwards.COMB_TEETH.eq_def, edwards.COMB_STRIDE.eq_def,
      edwards.BYTE_LEN.eq_def,
      show c < 5#usize from hc, ite_true,
      five, seventy, stride, endBit, byteBits,
      eBase, eRow, eOffset, eTop, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_ok]
    let read : Result U8 := if top < 416#usize then
      (do let index ← top >>> 3#i32
          let a ← Array.index_usize bytes index
          let x ← a >>> (top &&& 7#usize)
          ok (x &&& 1#u8))
      else ok (UScalar.cast_fromBool .U8 (top = 420#usize))
    have eRead : read = ok (bitByte b) := readTop
    change Aeneas.Std.bind read _ = _
    rw [eRead, bind_ok, bitByte_not]
    change Aeneas.Std.bind
      (edwards.ExtendedPoint.mul_base_loop0_loop0_loop0 5#usize ⟨bytes⟩ offset sign 0#u8 0#usize) _ = _
    rw [show edwards.ExtendedPoint.mul_base_loop0_loop0_loop0 5#usize ⟨bytes⟩ offset sign 0#u8 0#usize =
      ok digit from ed, bind_ok]
    simp +zetaHave only [et, index_ok table c hc, bind_ok, select,
      subtle.ConditionallySelectable.conditional_assign.default,
      lastComb, ej]
    let update (term : Niels) : Result (zeroize.Zeroizing Point) :=
      if r != 0#usize then
        if c = 4#usize then do
          let P ← edwards.ExtendedPoint.add_niels_to_projective A term
          let R ← edwards.ProjectivePoint.double_to_extended P
          ok (zeroize.Zeroizing.mk R)
        else do
          let R ← edwards.ExtendedPoint.add_niels A term
          ok (zeroize.Zeroizing.mk R)
      else do
        let R ← edwards.ExtendedPoint.add_niels A term
        ok (zeroize.Zeroizing.mk R)
    have wrapped : update T = ok (zeroize.Zeroizing.mk R) := by
      unfold update
      have e := congrArg (fun out : Result Point => out >>= fun S => ok (zeroize.Zeroizing.mk S)) eR
      by_cases zero : r = 0#usize
      · simpa only [zero, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_tc_eq,
          Aeneas.Std.bind_assoc, bind_ok] using e
      · by_cases last : c = 4#usize
        · simpa only [ite_eq_left (bne_iff_ne.mpr zero), last, ite_true, bind_tc_eq,
            Aeneas.Std.bind_assoc, bind_ok] using e
        · simpa only [ite_eq_left (bne_iff_ne.mpr zero), last, ite_false, bind_tc_eq,
            Aeneas.Std.bind_assoc, bind_ok] using e
    change (do
      let N ← edwards.AffineNiels.neg Q
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from sign
      let T ← edwards.AffineNiels.Insts.SubtleConditionallySelectable.conditional_select Q N choice
      let W ← update T
      ok (cont (W,j))) = _
    simp only [eN, eChoice, eT, wrapped, bind_tc_ok]
  · rw [lR, lS]
    have term : pointClass (nielsModel T) hT =
        signValue b • (combWeight c.val digit.val •
          pointClass Solidus416Math.Liquidus416.G_E_L Solidus416Math.Liquidus416.G_E_L_onCurve) := by
      cases eb : b
      · have eq : nielsModel T = Solidus416Math.Liquidus416.neg (nielsModel Q) := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT (Solidus416Math.Liquidus416.neg_onCurve hQ), pointClass_neg hQ, lQ]
        change _ = (-1 : Int) • _
        rw [neg_one_zsmul]
      · have eq : nielsModel T = nielsModel Q := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT hQ, lQ]
        change _ = (1 : Int) • _
        rw [one_zsmul]
    rw [term, combColumn, mul_zsmul, ← nd]

private theorem comb_columns (bytes : Array U8 52#usize)
    (r : Usize) (hr : r.val < 14)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = ok table)
    (ht : CombSpec table) (A : Point) (ha : OnCurveRust A) (c : Usize) (hc : c.val < 5) :
    ∃ R, edwards.ExtendedPoint.mul_base_loop0_loop0 ⟨bytes⟩ ⟨A⟩ r c = ok ⟨R⟩ ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (if r = 0#usize then (1 : Int) else 2) •
        (rustClass A ha + (∑ j ∈ (Finset.range 5).filter (c.val ≤ ·), combColumn bytes j r.val) • baseClass) := by
  obtain ⟨S, j, nj, eS, hS, lS⟩ := comb_call_step bytes r hr table et ht A ha c hc
  have parts : (Finset.range 5).filter (c.val ≤ ·) =
      insert c.val ((Finset.range 5).filter (j.val ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : c.val ∉ (Finset.range 5).filter (j.val ≤ ·) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  by_cases done : c = 4#usize
  · have jv : j.val = 5 := by rw [nj, done]; rfl
    have outside : ¬ j < 5#usize := by change ¬ j.val < 5; omega
    refine ⟨S, ?_, hS, ?_⟩
    · unfold edwards.ExtendedPoint.mul_base_loop0_loop0
      apply loop_next (y := (zeroize.Zeroizing.mk S,j)) eS
      apply loop_last
      simp only [edwards.ExtendedPoint.mul_base_loop0_loop0.body, edwards.COMB_COUNT.eq_def, outside, ite_false]
    · have empty : (Finset.range 5).filter (j.val ≤ ·) = ∅ := by
        rw [jv]
        exact Finset.filter_eq_empty_iff.mpr (fun _ hi => Nat.not_le_of_gt (Finset.mem_range.mp hi))
      rw [lS, parts, Finset.sum_insert fresh, empty, Finset.sum_empty, add_zero]
      by_cases zero : r = 0#usize <;> simp [done, zero]
  · have jlt : j.val < 5 := by
      have ne : c.val ≠ 4 := fun e => done (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨R, eR, hR, lR⟩ := comb_columns bytes r hr table et ht S hS j jlt
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.ExtendedPoint.mul_base_loop0_loop0 at eR ⊢
      exact loop_next (x := (zeroize.Zeroizing.mk A,c)) (y := (zeroize.Zeroizing.mk S,j)) eS eR
    · rw [lR, lS, ite_eq_right (fun h : c = 4#usize ∧ r ≠ 0#usize => done h.1), one_zsmul,
        parts, Finset.sum_insert fresh, add_zsmul, _root_.add_assoc]
termination_by 5-c.val
decreasing_by rw [nj]; omega

def combPrefix (bytes : Array U8 52#usize) (row : Nat) : Int :=
  ∑ r ∈ (Finset.range 14).filter (row ≤ ·), combRow bytes r * 2^(r-row)

theorem comb_prefix_step (bytes : Array U8 52#usize) (r : Nat) (hr : r < 14) :
    combPrefix bytes r = 2*combPrefix bytes (r+1) + combRow bytes r := by
  have parts : (Finset.range 14).filter (r ≤ ·) =
      insert r ((Finset.range 14).filter (r+1 ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : r ∉ (Finset.range 14).filter (r+1 ≤ ·) := by simp
  simp only [combPrefix, parts, Finset.sum_insert fresh, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  rw [_root_.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [show i-r = i-(r+1)+1 by omega, pow_succ]
  ac_rfl

private theorem comb_rows (bytes : Array U8 52#usize)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = ok table)
    (ht : CombSpec table) (A : Point) (ha : OnCurveRust A) (row : Usize) (hr : row.val ≤ 14)
    (hA : rustClass A ha = (if row = 0#usize then (1 : Int) else 2) •
      (combPrefix bytes row.val • baseClass)) :
    ∃ R, edwards.ExtendedPoint.mul_base_loop0 ⟨bytes⟩ ⟨A⟩ row = ok ⟨R⟩ ∧
      ∃ hR : OnCurveRust R, rustClass R hR = combPrefix bytes 0 • baseClass := by
  by_cases h : row = 0#usize
  · subst row
    refine ⟨A, ?_, ha, by simpa only [ite_true, one_zsmul, show (0#usize).val = 0 from rfl] using hA⟩
    unfold edwards.ExtendedPoint.mul_base_loop0
    apply loop_last
    rfl
  · have nonzero : row.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    let r := Usize.ofNatCore (row.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) row.bv.isLt)
    have nr : r.val = row.val-1 := rfl
    have rrow : r.val+1 = row.val := by omega
    have rb : r.val < 14 := by omega
    have er : row - 1#usize = ok r := sub_ok _ _ (by change 1 ≤ row.val; omega)
    obtain ⟨C, eC, hC, lC⟩ := comb_columns bytes r rb table et ht A ha 0#usize (by decide)
    have classC : rustClass C hC = (if r = 0#usize then (1 : Int) else 2) •
        (combPrefix bytes r.val • baseClass) := by
      rw [lC, hA, ite_eq_right h, smul_smul, comb_prefix_step bytes r.val rb, rrow, add_zsmul]
      rw [show (Finset.range 5).filter ((0#usize).val ≤ ·) = Finset.range 5 by simp]
      rfl
    obtain ⟨R, eR, hR, lR⟩ := comb_rows bytes table et ht C hC r (by omega) classC
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.ExtendedPoint.mul_base_loop0 at eR ⊢
    apply loop_next (y := (zeroize.Zeroizing.mk C,r)) _ eR
    simp only [edwards.ExtendedPoint.mul_base_loop0.body, ite_eq_left (bne_iff_ne.mpr h), er, eC, bind_ok]
termination_by row.val
decreasing_by change row.val-1 < row.val; omega

theorem rust_edwards_mul_base_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.ExtendedPoint.mul_base s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) Solidus416Math.Liquidus416.G_E_L) := by
  obtain ⟨bytes, ebytes, nbytes⟩ := ScalarProofs.rust_scalar_to_bytes_spec s hs
  obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
  obtain ⟨table, et, ht⟩ := basepoint_comb_spec
  let B := pointClass Solidus416Math.Liquidus416.G_E_L Solidus416Math.Liquidus416.G_E_L_onCurve
  have hStart : rustClass I hI = (if (14#usize : Usize) = 0#usize then (1 : Int) else 2) • (combPrefix bytes 14 • B) := by
    have empty : (Finset.range 14).filter (14 ≤ ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun _ hi => Nat.not_le_of_gt (Finset.mem_range.mp hi))
    rw [show rustClass I hI = 0 from
      (pointClass_eq_of_eq lI hI.2 Solidus416Math.Liquidus416.identity_onCurve).trans pointClass_identity,
      combPrefix, empty, Finset.sum_empty, zero_zsmul, smul_zero]
  obtain ⟨A, eA, hA, lA⟩ := comb_rows bytes table et ht I hI 14#usize (by decide) hStart
  obtain ⟨odd, eOdd, hOdd⟩ := basepoint_odd_spec
  let G := odd[0]!
  obtain ⟨hG, cG, lG⟩ := hOdd 0 (by decide)
  have eG : Array.index_usize odd 0#usize = ok G := index_ok odd _ (by decide)
  have classG : pointClass (nielsModel G) cG = B := by
    exact ((pointClass_eq (hq := scalarAction_onCurve _ G_E_L_onCurve)).mpr lG).trans
      (by rw [pointClass_scalarAction]; exact one_nsmul _)
  obtain ⟨J, eJ, hJ, lJ⟩ := rust_niels_identity_spec
  obtain ⟨N, eN, hN, lN⟩ := rust_niels_neg G hG
  let b := byteBit bytes 0
  let c := bitByte (!b)
  have low : bytes[0]! &&& 1#u8 = bitByte b := by
    unfold b byteBit
    simp only [Nat.zero_div, Nat.zero_mod, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one,
      Array.getElem!_Nat_eq]
    exact bitByte_and _ _ (Nat.and_one_is_mod _)
  obtain ⟨T, eT, vT, zT, oT⟩ := rust_niels_conditional_select J N hJ hN c (bitByte_binary _)
  have lT : nielsModel T = if b then identity else neg (nielsModel G) := by
    cases eb : b
    · have ce : c = 1#u8 := congrArg (fun b => bitByte (!b)) eb
      rw [ite_eq_right Bool.false_ne_true, oT ce, lN]
    · have ce : c = 0#u8 := congrArg (fun b => bitByte (!b)) eb
      rw [ite_eq_left rfl, zT ce, lJ]
  have hT : OnCurve (nielsModel T) := by
    rw [lT]
    split
    · exact Solidus416Math.Liquidus416.identity_onCurve
    · exact Solidus416Math.Liquidus416.neg_onCurve cG
  obtain ⟨R, eR, _, hR, lR⟩ := rust_edwards_add_niels A T hA vT hT
  refine ⟨R, ?_, hR, ?_⟩
  · have choice : subtle.Choice.Insts.CoreConvertFromU8.from c = ok c :=
      choice_from_bit c (bitByte_binary _)
    have parity : (bytes[(0#usize).val]! &&& 1#u8) ^^^ 1#u8 = c := by
      change (bytes[0]! &&& 1#u8) ^^^ 1#u8 = c
      rw [low, bitByte_not]
    simp only [edwards.ExtendedPoint.mul_base, ebytes, zeroize.Zeroizing.new,
      eI, eA, edwards.COMB_ROWS.eq_def, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, index_ok bytes 0#usize (by decide),
      eJ, eOdd, eG, eN, bind_ok, lift, parity, choice, eT, eR]
  · apply (pointClass_eq (hp := hR.2) (hq := scalarAction_onCurve _ Solidus416Math.Liquidus416.G_E_L_onCurve)).mp
    rw [pointClass_scalarAction]
    change rustClass R hR = (ScalarProofs.toNatRust s) • B
    have classT : pointClass (nielsModel T) hT = ((b.toNat : Int)-1) • B := by
      cases eb : b
      · have eq : nielsModel T = Solidus416Math.Liquidus416.neg (nielsModel G) := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT (Solidus416Math.Liquidus416.neg_onCurve cG),
          pointClass_neg cG, classG]
        change -B = (-1 : Int) • B
        rw [neg_one_zsmul]
      · have eq : nielsModel T = Solidus416Math.Liquidus416.identity := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT Solidus416Math.Liquidus416.identity_onCurve, pointClass_identity]
        change 0 = (0 : Int) • B
        rw [zero_zsmul]
    rw [lR, classT, lA, combPrefix, show (Finset.range 14).filter (0 ≤ ·) = Finset.range 14 by simp]
    simp only [Nat.sub_zero]
    rw [comb_row_value, byte_bits_nat, nbytes]
    change ((ScalarProofs.toNatRust s : Int) + 1 - (b.toNat : Int)) • B + _ = _
    rw [← add_zsmul, ← natCast_zsmul]
    exact congrArg (fun k : Int => k • B) (by ring)

private theorem generator_period_class : nL • pointClass G_E_L G_E_L_onCurve = 0 := by
  rw [← pointClass_scalarAction nL G_E_L_onCurve, ← pointClass_identity]
  exact pointClass_eq.mpr G_E_L_period

theorem rust_subgroup_mul_base_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.SubgroupPoint.mul_base s = ok R ∧ InSubgroup R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) G_E_L) := by
  obtain ⟨R, e, hR, model⟩ := rust_edwards_mul_base_spec s hs
  refine ⟨R, by simp only [edwards.SubgroupPoint.mul_base, e, bind_ok], (inSubgroup_iff R hR).mpr ?_, model⟩
  have eq := (pointClass_eq (hp := hR.2)
    (hq := scalarAction_onCurve (ScalarProofs.toNatRust s) G_E_L_onCurve)).mpr model
  have classEq := eq.trans (pointClass_scalarAction (ScalarProofs.toNatRust s) G_E_L_onCurve)
  exact (congrArg (fun V : EdwardsGroup => nL • V) classEq).trans
    (annihilated_smul nL _ _ generator_period_class)

theorem rust_subgroup_vartime_double_scalar_mul_basepoint_spec
    (a : scalar.Scalar) (P : edwards.SubgroupPoint) (b : scalar.Scalar) (hp : InSubgroup P)
    (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, edwards.SubgroupPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ InSubgroup R ∧
      ProjEq (toModelPoint R)
        (add (scalarAction (ScalarProofs.toNatRust a) (toModelPoint P))
          (scalarAction (ScalarProofs.toNatRust b) G_E_L)) := by
  obtain ⟨R, e, hR, model⟩ := rust_edwards_vartime_double_scalar_mul_basepoint_spec a P b hp.1 ha hb
  refine ⟨R, by simp only [edwards.SubgroupPoint.vartime_double_scalar_mul_basepoint, e, bind_ok],
    (inSubgroup_iff R hR).mpr ?_, model⟩
  have left := scalarAction_onCurve (ScalarProofs.toNatRust a) hp.1.2
  have right := scalarAction_onCurve (ScalarProofs.toNatRust b) G_E_L_onCurve
  have eq := (pointClass_eq (hp := hR.2) (hq := add_complete left right)).mpr model
  have classEq := (eq.trans (pointClass_add left right)).trans (congrArg₂ (· + ·)
    (pointClass_scalarAction (ScalarProofs.toNatRust a) hp.1.2)
    (pointClass_scalarAction (ScalarProofs.toNatRust b) G_E_L_onCurve))
  exact (congrArg (fun V : EdwardsGroup => nL • V) classEq).trans
    (annihilated_add nL _ _
      (annihilated_smul nL _ _ ((inSubgroup_iff P hp.1).mp hp))
      (annihilated_smul nL _ _ generator_period_class))

/-! ### Multiscalar multiplication -/

def multiScalarPrefix (scalars : Slice scalar.Scalar) (points : Nat → Point) : Nat → Solidus416Math.Liquidus416.Coords
  | 0 => Solidus416Math.Liquidus416.identity
  | i+1 => Solidus416Math.Liquidus416.add (multiScalarPrefix scalars points i)
      (scalarAction (ScalarProofs.toNatRust scalars.val[i]!) (toModelPoint (points i)))

def multiScalarSum (scalars : Slice scalar.Scalar) (points : Slice Point) : Solidus416Math.Liquidus416.Coords :=
  multiScalarPrefix scalars (fun i => points.val[i]!) scalars.val.length

private def Classes (points : Nat → Point) (n : Nat)
    (onCurve : ∀ i < n, OnCurveRust (points i)) (i : Nat) : EdwardsGroup :=
  if h : i < n then rustClass (points i) (onCurve i h) else 0

theorem multiScalarPrefix_onCurve (scalars : Slice scalar.Scalar) (points : Nat → Point)
    (n : Nat) (hc : ∀ i < n, OnCurveRust (points i)) :
    OnCurve (multiScalarPrefix scalars points n) := by
  induction n with
  | zero => exact Solidus416Math.Liquidus416.identity_onCurve
  | succ n ih =>
    exact Solidus416Math.Liquidus416.add_complete
      (ih (fun i h => hc i (Nat.lt_succ_of_lt h))) (scalarAction_onCurve _ (hc n (Nat.lt_succ_self _)).2)

private theorem multiScalarPrefix_class (scalars : Slice scalar.Scalar) (points : Nat → Point)
    (n : Nat) (hc : ∀ i < n, OnCurveRust (points i)) :
    pointClass (multiScalarPrefix scalars points n) (multiScalarPrefix_onCurve scalars points n hc) =
      ∑ i ∈ Finset.range n, ScalarProofs.toNatRust scalars.val[i]! • Classes points n hc i := by
  induction n with
  | zero => simp [multiScalarPrefix, pointClass_identity]
  | succ n ih =>
    have hpref (i : Nat) (hi : i < n) := hc i (Nat.lt_succ_of_lt hi)
    have hterm := (hc n (Nat.lt_succ_self n)).2
    change pointClass (Solidus416Math.Liquidus416.add (multiScalarPrefix scalars points n)
      (scalarAction (ScalarProofs.toNatRust scalars.val[n]!) (toModelPoint (points n))))
      (Solidus416Math.Liquidus416.add_complete (multiScalarPrefix_onCurve scalars points n hpref)
        (scalarAction_onCurve _ hterm)) = _
    rw [pointClass_add (multiScalarPrefix_onCurve scalars points n hpref) (scalarAction_onCurve _ hterm),
      pointClass_scalarAction _ hterm, ih hpref, Finset.sum_range_succ]
    apply congrArg₂ (fun a b : EdwardsGroup => a + b)
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      simp only [Classes, dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h)]
    · simp only [Classes, dite_eq_left (Nat.lt_succ_self n), rustClass]

private theorem slice_index_value {T : Type} (points : Slice T) (i : Usize)
    (h : i.val < points.val.length) : Slice.index_usize points i = ok points.val[i.val] := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

private abbrev StrausOdd := Array (Array Cached 4#usize) 16#usize
private abbrev StrausDigits := Array (Array I8 413#usize) 16#usize

private def StrausEntry (P : Point) (hp : OnCurveRust P) (s : scalar.Scalar)
    (odd : Array Cached 4#usize) (digits : Array I8 413#usize) (len : Nat) : Prop :=
  digitValue digits = ScalarProofs.toNatRust s ∧
  (∀ j, len ≤ j → j < 413 → digits[j]!.val = 0) ∧
  ∀ j < 413, digitBound 4 digits[j]! ∧
    (digits[j]!.val ≠ 0 → OddTable P hp odd 4)

private theorem straus_prepare {T : Type} (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T)
    (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length) (hn : points.val.length ≤ 16)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (odd : StrausOdd) (digits : StrausDigits) (len i : Usize) (hi : i.val ≤ points.val.length)
    (hLen : len.val ≤ 413)
    (zero : ∀ k, i.val ≤ k → k < 16 → digits[k]! = Array.repeat 413#usize 0#i8)
    (prepared : ∀ k (hk : k < i.val), StrausEntry (ps k) (hc k (by omega))
      scalars.val[k]! odd[k]! digits[k]! len.val) :
    ∃ o d l, edwards.straus_loop0 inst scalars points odd digits len i = ok (o,d,l) ∧
      l.val ≤ 413 ∧ ∀ k (hk : k < points.val.length),
        StrausEntry (ps k) (hc k hk) scalars.val[k]! o[k]! d[k]! l.val := by
  by_cases loopMore : i.val < points.val.length
  · have hi' : i.val < (16#usize).val := by change i.val < 16; omega
    have inScalar : i.val < scalars.val.length := by omega
    let s := scalars.val[i.val]!
    obtain ⟨ds,ls,ew,hl',nw,valid,tail,_⟩ := wnaf_spec s (hs _ inScalar) 4#usize (by decide) (by decide)
    let j := Usize.ofNatCore (i.val+1)
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt loopMore : i.val+1 ≤ (Slice.len points).val)
        (Slice.len points).bv.isLt)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    let step := (if ls != 0#usize then
      (do
        let t ← Slice.index_usize points i
        let P ← inst.as_edwards t
        let o ← edwards.ExtendedPoint.odd_multiples 4#usize P
        let o' ← Array.update odd i o
        let d' ← Array.update digits i ds
        let l ← lift (core.cmp.impls.OrdUsize.max len ls)
        ok (o',d',l))
      else ok (odd,digits,len))
    obtain ⟨o,d,l,est,vl,zero',prep'⟩ :
        ∃ o d l, step = ok (o,d,l) ∧ l.val ≤ 413 ∧
          (∀ k, j.val ≤ k → k < 16 → d[k]! = Array.repeat 413#usize 0#i8) ∧
          ∀ k (hk : k < j.val), StrausEntry (ps k) (hc k (by omega))
            scalars.val[k]! o[k]! d[k]! l.val := by
      by_cases empty : ls = 0#usize
      · subst ls
        refine ⟨odd,digits,len,by simp [step],hLen,fun k hk hc => zero k (by omega) hc,?_⟩
        intro k hk
        by_cases same : i.val = k
        · subst k
          have valZero (k : Nat) (hk : k < 413) : (digits[i.val]!)[k]!.val = 0 := by
            rw [zero i.val le_rfl hi', read_repeat _ _ hk]
            rfl
          have noValue : digitValue ds = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            rw [tail k (Nat.zero_le _) (Finset.mem_range.mp hk), zero_mul]
          refine ⟨?_, fun k _ hk => valZero k hk, fun k hk => ⟨Or.inl (valZero k hk),
            fun contra => False.elim (contra (valZero k hk))⟩⟩
          rw [← nw, noValue]
          apply Finset.sum_eq_zero
          intro k hk
          rw [valZero k (Finset.mem_range.mp hk), zero_mul]
        · exact prepared k (by omega)
      · obtain ⟨od,eo,ho⟩ := odd_multiples_spec (ps i.val) (hc i.val loopMore) 4#usize (by decide)
        let l := core.cmp.impls.OrdUsize.max len ls
        have nl : l.val = max len.val ls.val := core.cmp.impls.OrdUsize.max_val ..
        have h₁ : len.val ≤ l.val := nl ▸ Nat.le_max_left ..
        have h₂ : ls.val ≤ l.val := nl ▸ Nat.le_max_right ..
        refine ⟨odd.set i od,digits.set i ds,l,?_,by rw [nl]; exact max_le hLen hl',?_,?_⟩
        · simp only [step, ite_eq_left (bne_iff_ne.mpr empty), slice_index_value points i loopMore,
            rep i.val loopMore, eo, update_ok odd i od hi', update_ok digits i ds hi', lift, bind_ok, l]
        · intro k hk hK
          rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
          exact zero k (by omega) hK
        · intro k hk
          by_cases same : i.val = k
          · subst k
            rw [read_set _ _ _ _ rfl hi', read_set _ _ _ _ rfl hi']
            exact ⟨nw, fun k hk hk' => tail k (h₂.trans hk) hk',
              fun k hk => ⟨valid k hk, fun _ => ho⟩⟩
          · rw [Array.getElem!_Nat_set_ne _ _ _ _ same, Array.getElem!_Nat_set_ne _ _ _ _ same]
            obtain ⟨v,z,p⟩ := prepared k (by omega)
            exact ⟨v, fun k hk hk' => z k (h₁.trans hk) hk', p⟩
    obtain ⟨o',d',l',er,vr,hr⟩ := straus_prepare inst scalars points ps hl hn hs rep hc o d l j
      (by omega) vl zero' prep'
    refine ⟨o',d',l',?_,vr,hr⟩
    unfold edwards.straus_loop0 at er ⊢
    apply loop_next (y := (o,d,l,j)) _ er
    have inside : i < Slice.len points := by change i.val < (Slice.len points).val; simpa using loopMore
    have eW : edwards.wnaf scalars.val[i.val]! 4#usize = ok (ds,ls) := ew
    simp only [edwards.straus_loop0.body, ite_eq_left inside,
      slice_index_value scalars i inScalar, bind_ok, ← getElem!_pos scalars.val i.val inScalar, eW]
    change (do
      let v ← step
      let k ← i + 1#usize
      ok (cont (v.1,v.2.1,v.2.2,k))) = _
    simp only [est, ej, bind_tc_ok]
  · have outside : ¬ i < Slice.len points := by
      change ¬ i.val < (Slice.len points).val
      simpa using loopMore
    refine ⟨odd,digits,len,?_,hLen,fun k hk => prepared k (by omega)⟩
    unfold edwards.straus_loop0
    apply loop_last
    simp only [edwards.straus_loop0.body, outside, ite_false]
termination_by points.val.length - i.val
decreasing_by change points.val.length - (i.val+1) < points.val.length - i.val; omega

private theorem straus_add_digits {T : Type} (points : Slice T) (scalars : Slice scalar.Scalar)
    (ps : Nat → Point) (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (hn : points.val.length ≤ 16) (odd : StrausOdd) (digits : StrausDigits) (len : Nat)
    (prepared : ∀ k (hk : k < points.val.length),
      StrausEntry (ps k) (hc k hk) scalars.val[k]! odd[k]! digits[k]! len)
    (bit : Usize) (hb : bit.val < 413) (A : Point) (hA : OnCurveRust A)
    (i : Usize) (hi : i.val ≤ points.val.length) :
    ∃ R, edwards.straus_loop1_loop0 points odd digits A bit i = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A hA +
        ∑ k ∈ (Finset.range points.val.length).filter (i.val ≤ ·),
          (digits[k]!)[bit.val]!.val • Classes ps points.val.length hc k := by
  by_cases h : i.val < points.val.length
  · have iBound : i.val < 16 := by omega
    let digit := (digits[i.val]!)[bit.val]!
    have spec := (prepared i.val h).2.2 bit.val hb
    obtain ⟨D,eD,hD,lD⟩ :
      ∃ D, (if digit != 0#i8 then edwards.ExtendedPoint.add_signed A odd[i.val]!.to_slice digit
        else ok A) = ok D ∧
        ∃ hD : OnCurveRust D, rustClass D hD = rustClass A hA +
          digit.val • Classes ps points.val.length hc i.val := by
      by_cases nz : digit.val = 0
      · have eq : digit = 0#i8 := IScalar.eq_of_val_eq nz
        exact ⟨A, by simp [eq], hA, by rw [nz, zero_zsmul, add_zero]⟩
      · have ho := spec.2 nz
        simpa only [Classes, dite_eq_left h] using signed_or_zero A (ps i.val) hA (hc i.val h)
          odd[i.val]! ho digit spec.1 (by decide)
    let j := Usize.ofNatCore (i.val+1)
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h : i.val+1 ≤ (Slice.len points).val)
        (Slice.len points).bv.isLt)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    obtain ⟨R,eR,hR,lR⟩ := straus_add_digits points scalars ps hc hn odd digits len prepared
      bit hb D hD j (by omega)
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.straus_loop1_loop0 at eR ⊢
      apply loop_next (y := (D,j)) _ eR
      have inside : i < Slice.len points := by change i.val < (Slice.len points).val; simpa using h
      simp only [edwards.straus_loop1_loop0.body, inside, ite_true, index_ok digits i iBound,
        index_ok digits[i.val]! bit hb, bind_ok, ej]
      let branch : Result Point := if digit != 0#i8 then (do
        let o ← Array.index_usize odd i
        let tab ← lift (Array.to_slice o)
        A.add_signed tab digit) else ok A
      have select : branch = ok D := by
        unfold branch
        by_cases hDigit : (digit != 0#i8) = true
        · rw [ite_eq_left hDigit]
          rw [index_ok odd i iBound, bind_ok, lift, bind_ok]
          exact (ite_eq_left hDigit).symm.trans eD
        · exact (ite_eq_right hDigit).trans ((ite_eq_right hDigit).symm.trans eD)
      change Std.bind branch (fun R => ok (cont (R, j))) = _
      rw [select, bind_ok]
    · have split : (Finset.range points.val.length).filter (i.val ≤ ·) =
          insert i.val ((Finset.range points.val.length).filter (j.val ≤ ·)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        omega
      have fresh : i.val ∉ (Finset.range points.val.length).filter (j.val ≤ ·) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [lR, lD, split, Finset.sum_insert fresh, add_assoc]
  · have empty : (Finset.range points.val.length).filter (i.val ≤ ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k hk => by
        have := Finset.mem_range.mp hk
        omega
    refine ⟨A, ?_, hA, by rw [empty, Finset.sum_empty, add_zero]⟩
    unfold edwards.straus_loop1_loop0
    apply loop_last
    have outside : ¬ i < Slice.len points := by change ¬ i.val < (Slice.len points).val; simpa using h
    simp only [edwards.straus_loop1_loop0.body, outside, ite_false]
termination_by points.val.length - i.val
decreasing_by change points.val.length - (i.val+1) < points.val.length - i.val; omega

private theorem straus_bits {T : Type} (points : Slice T) (scalars : Slice scalar.Scalar)
    (ps : Nat → Point) (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (hn : points.val.length ≤ 16) (odd : StrausOdd) (digits : StrausDigits) (len : Usize)
    (prepared : ∀ k (hk : k < points.val.length),
      StrausEntry (ps k) (hc k hk) scalars.val[k]! odd[k]! digits[k]! len.val)
    (hl : len.val ≤ 413) (bit : Usize) (hb : bit.val ≤ len.val) (A : Point) (hA : OnCurveRust A)
    (start : rustClass A hA = ∑ k ∈ Finset.range points.val.length,
      suffixValue digits[k]! bit.val • Classes ps points.val.length hc k) :
    ∃ R, edwards.straus_loop1 points odd digits len A bit = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        ∑ k ∈ Finset.range points.val.length,
          ScalarProofs.toNatRust scalars.val[k]! • Classes ps points.val.length hc k := by
  let n := points.val.length
  by_cases h : bit = 0#usize
  · subst bit
    refine ⟨A, ?_, hA, ?_⟩
    · unfold edwards.straus_loop1
      exact loop_last rfl
    · rw [start]
      apply Finset.sum_congr rfl
      intro k hk
      rw [show (0#usize).val = 0 from rfl, suffix_at_zero,
        (prepared _ (Finset.mem_range.mp hk)).1, natCast_zsmul]
  · have nz : bit.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
    let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jBit : j.val < 413 := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    obtain ⟨D,eD,hD,lD⟩ : ∃ D,
        (if bit != len then edwards.ExtendedPoint.double A else ok A) = ok D ∧
        ∃ hD : OnCurveRust D, rustClass D hD = (2 : Int) • rustClass A hA := by
      by_cases first : bit = len
      · subst bit
        have hz : rustClass A hA = 0 := by
          rw [start]
          apply Finset.sum_eq_zero
          intro k hk
          rw [suffix_zero _ _ _ le_rfl (prepared _ (Finset.mem_range.mp hk)).2.1, zero_zsmul]
        exact ⟨A, by simp, hA, by simp [hz]⟩
      · obtain ⟨D,eD,hD,lD⟩ := rust_edwards_double_onCurve A hA
        exact ⟨D, by simp [first,eD], hD, pointClass_rust_double _ _ hA hD lD⟩
    obtain ⟨S,eS,hS,lS⟩ := straus_add_digits points scalars ps hc hn odd digits len.val
      prepared j jBit D hD 0#usize (Nat.zero_le _)
    have hs : rustClass S hS = ∑ k ∈ Finset.range n,
        suffixValue digits[k]! j.val • Classes ps n hc k := by
      rw [lS, lD, start, Finset.smul_sum]
      rw [show (Finset.range n).filter ((0#usize).val ≤ ·) = Finset.range n by simp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [suffix_step _ _ jBit, show j.val+1 = bit.val by omega, smul_smul, add_zsmul]
    obtain ⟨R,eR,hR,lR⟩ := straus_bits points scalars ps hc hn odd digits len prepared hl
      j (by omega) S hS hs
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.straus_loop1 at eR ⊢
    apply loop_next (y := (S,j)) _ eR
    simp only [edwards.straus_loop1.body, ite_eq_left (bne_iff_ne.mpr h)]
    change (do let D ← (if bit != len then edwards.ExtendedPoint.double A else ok A)
               let j ← bit - 1#usize
               let R ← edwards.straus_loop1_loop0 points odd digits D j 0#usize
               ok (cont (R,j))) = _
    simp only [eD, ej, eS, bind_tc_ok]
termination_by bit.val
decreasing_by change bit.val-1 < bit.val; omega

private theorem straus_spec {T : Type} (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length) (hn : points.val.length ≤ 16)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i)) :
    ∃ R, edwards.straus inst scalars points = ok R ∧ ∃ hR : OnCurveRust R,
      rustClass R hR = ∑ k ∈ Finset.range points.val.length,
        ScalarProofs.toNatRust scalars.val[k]! • Classes ps points.val.length hc k := by
  obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
  obtain ⟨cachedIdentity,eCachedIdentity,_⟩ := cached_identity_spec
  obtain ⟨o,d,l,e,hL,prep⟩ := straus_prepare inst scalars points ps hl hn hs rep hc
    (Array.repeat 16#usize (Array.repeat 4#usize cachedIdentity))
    (Array.repeat 16#usize (Array.repeat 413#usize 0#i8)) 0#usize 0#usize
    (Nat.zero_le _) (by decide) (fun k _ hk => read_repeat _ _ hk)
    (fun k hk => False.elim (Nat.not_lt_zero _ hk))
  have init : rustClass I hI = ∑ k ∈ Finset.range points.val.length,
      suffixValue d[k]! l.val • Classes ps points.val.length hc k := by
    rw [show rustClass I hI = 0 from
      (pointClass_eq_of_eq lI hI.2 Solidus416Math.Liquidus416.identity_onCurve).trans pointClass_identity]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [suffix_zero _ _ _ le_rfl (prep _ (Finset.mem_range.mp hk)).2.1, zero_zsmul]
  obtain ⟨R,eR,hR,lR⟩ := straus_bits points scalars ps hc hn o d l prep hL l le_rfl I hI init
  refine ⟨R, ?_, hR, lR⟩
  simp only [edwards.straus, eCachedIdentity, eI, e, bind_ok]
  exact eR


/-- The signed digit uses the preceding window's sign as its carry-in. -/
private def signedDigit (u carry : Nat → Nat) (base w : Nat) : Int :=
  (u w : Int) + (carry w : Int) - (base : Int) * (carry (w+1) : Int)

private theorem signedDigit_sum (n base W : Nat) (hb : 0 < base) (carry : Nat → Nat)
    (hstart : carry 0 = 0) (hstop : carry W = 0) (hn : n < base ^ W) :
    ∑ w ∈ Finset.range W,
        signedDigit (unsignedDigit n base) carry base w * (base : Int) ^ w = (n : Int) := by
  have prefixSum (k : Nat) :
      ∑ w ∈ Finset.range k, signedDigit (unsignedDigit n base) carry base w * (base : Int) ^ w =
        (∑ w ∈ Finset.range k, (unsignedDigit n base w : Int) * (base : Int)^w) -
          (carry k : Int) * (base : Int)^k := by
    induction k with
    | zero => simp [hstart]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, signedDigit, pow_succ]
      ring
  rw [prefixSum, unsignedDigit_sum n base W hb, hstop, Nat.mod_eq_of_lt hn]
  simp

/-- The three supported window widths leave the highest sign bit above all scalar bits. -/
private theorem last_window_sign_zero (n c W : Nat) (hn : n < 2^412)
    (hparams : (c = 4 ∧ W = 104) ∨ (c = 5 ∧ W = 83) ∨ (c = 6 ∧ W = 69)) :
    unsignedDigit n (2^c) (W-1) / 2^(c-1) = 0 := by
  have highest : 412 ≤ c * (W-1) + (c-1) := by
    rcases hparams with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hpow : n < (2^c)^(W-1) * 2^(c-1) := by
    rw [← pow_mul, ← pow_add]
    exact hn.trans_le (Nat.pow_le_pow_right (by decide) highest)
  apply Nat.div_eq_of_lt
  exact (Nat.mod_le ..).trans_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by simpa only [Nat.mul_comm] using hpow))

/-- Successive suffix sums give each bucket its one-based weight. -/
private theorem triangle_bucket_sum {G : Type*} [AddCommMonoid G] (B : Nat) (bucket : Nat → G) :
    (∑ j ∈ Finset.range B, ∑ k ∈ (Finset.range B).filter (j ≤ ·), bucket k) =
      ∑ k ∈ Finset.range B, (k+1) • bucket k := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  have indices : (Finset.range B).filter (· ≤ k) = Finset.range (k+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  rw [indices, Finset.sum_const, Finset.card_range]



private def windowCarry (n bit : Nat) : Nat :=
  if bit = 0 then 0 else n / 2^(bit-1) % 2

private def pippengerDigit (n width bit : Nat) : Int :=
  let u := n / 2^bit % 2^width
  (u : Int) + (windowCarry n bit : Int) -
    (2 : Int)^width * (u / 2^(width-1) : Nat)

private theorem carry_after (n c w : Nat) (hc : 0 < c) :
    windowCarry n (c*(w+1)) = unsignedDigit n (2^c) w / 2^(c-1) := by
  have hpow : 2^c = 2^(c-1)*2 := by
    conv_lhs => rw [show c = c-1+1 by omega, pow_succ]
  have hpos : c*(w+1) ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hc) (by omega)
  unfold windowCarry unsignedDigit
  rw [ite_eq_right hpos, ← pow_mul, hpow, Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ,
    show c*w+c-1 = c*w+(c-1) by omega]

private theorem pippengerDigit_sum (n c W : Nat) (hn : n < 2^412)
    (params : (c = 4 ∧ W = 104) ∨ (c = 5 ∧ W = 83) ∨ (c = 6 ∧ W = 69)) :
    (∑ w ∈ Finset.range W, pippengerDigit n c (c*w) * (2 : Int)^(c*w)) = (n : Int) := by
  have hc : 0 < c := by rcases params with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hW : 0 < W := by rcases params with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have enough : 412 ≤ c*W := by rcases params with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have small : n < (2^c)^W := by
    rw [← pow_mul]
    exact hn.trans_le (Nat.pow_le_pow_right (by decide) enough)
  have hstop : windowCarry n (c*W) = 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel hW, carry_after _ _ _ hc]
    exact last_window_sign_zero n c W hn params
  let carry := fun w => windowCarry n (c*w)
  have sum := signedDigit_sum n (2^c) W (Nat.two_pow_pos c) carry
    (by simp [carry, windowCarry]) hstop small
  rw [← sum]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [pippengerDigit, signedDigit, carry, carry_after _ _ _ hc, unsignedDigit,
    ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem window_carry_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) (bit : Usize) :
    ∃ prev, (if bit = 0#usize then ok 0#u8 else (do
      let k ← bit - 1#usize
      let c ← scalar.Scalar.bit s k
      subtle.Choice.unwrap_u8 c)) = ok prev ∧
      prev.val = windowCarry (ScalarProofs.toNatRust s) bit.val ∧ prev.val ≤ 1 := by
  by_cases h : bit = 0#usize
  · subst bit
    exact ⟨0#u8, by rw [ite_eq_left rfl], rfl, by decide⟩
  · have hn : bit.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    let k := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nk : k.val = bit.val-1 := rfl
    have ek : bit - 1#usize = ok k := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    let n := ScalarProofs.toNatRust s
    let prev := choiceOfBool (n.testBit k.val)
    have ebit : scalar.Scalar.bit s k = ok prev := usize_choice_bit s hs k
    have value : prev.val = n / 2^k.val % 2 := by
      have parity := read_bit_value n k.val
      have boolValue (b : Bool) : (choiceOfBool b).val = b.toNat := by cases b <;> rfl
      rw [show prev.val = (n.testBit k.val).toNat from boolValue _]
      exact parity
    refine ⟨prev, by simp only [ite_eq_right h, ek, bind_ok, ebit, subtle.Choice.unwrap_u8], ?_, ?_⟩
    · rw [value, windowCarry, ite_eq_right hn, nk]
    · have bound := Nat.mod_lt (n / 2^k.val) (by decide : 0 < 2)
      omega

private theorem pippenger_digit_mir (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) (bit width : Usize)
    (hb : bit.val < 413) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6) :
    ∃ (unsigned previous : U8) (half : Usize) (sign sum : U8) (shifted digit : I8),
      edwards.unsigned_window s bit width = ok unsigned ∧
      (if bit = 0#usize then ok 0#u8 else (do
        let k ← bit - 1#usize
        let c ← scalar.Scalar.bit s k
        subtle.Choice.unwrap_u8 c)) = ok previous ∧
      width - 1#usize = ok half ∧ unsigned >>> half = ok sign ∧
      unsigned + previous = ok sum ∧ (UScalar.hcast .I8 sign) <<< width = ok shifted ∧
      UScalar.hcast .I8 sum - shifted = ok digit ∧
      digit.val = pippengerDigit (ScalarProofs.toNatRust s) width.val bit.val ∧
      digit.val.natAbs ≤ 2^(width.val-1) := by
  obtain ⟨u, eu, nu⟩ := unsigned_window_spec s hs bit width hb (by omega) (by omega)
  obtain ⟨p, ep, np, vp⟩ := window_carry_spec s hs bit
  have uv : u.val < 2^width.val := by rw [nu]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  let half := Usize.ofNatCore (width.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) width.bv.isLt)
  have nh : half.val = width.val-1 := rfl
  have eh : width - 1#usize = ok half := sub_ok _ _ (by change 1 ≤ width.val; omega)
  obtain ⟨sign, es, ns, _⟩ := spec_exists (U8.ShiftRight_spec u half (by omega))
  rw [Nat.shiftRight_eq_div_pow, nh] at ns
  have sn : sign.val ≤ 1 := by
    rcases cw with c|c|c <;> simp only [c, Nat.reducePow, Nat.reduceSub] at uv ns <;> omega
  have ub : 2^width.val ≤ 64 := Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) (by omega : width.val ≤ 6)
  let sum := UScalar.ofNatCore (ty := .U8) (u.val+p.val) (by change _ < 256; omega)
  have nsum : sum.val = u.val+p.val := rfl
  have esum : u + p = ok sum := FieldProofs.add_ok u p sum.bv.isLt
  have castSum : (UScalar.hcast .I8 sum).val = (sum.val : Int) := by
    have h : (sum.val : Int) ≤ IScalar.max .I8 := by rw [IScalar.max_IScalarTy_I8_eq, I8.max_eq]; omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I8 sum h
  have castSign : (UScalar.hcast .I8 sign).val = (sign.val : Int) := by
    have h : (sign.val : Int) ≤ IScalar.max .I8 := by rw [IScalar.max_IScalarTy_I8_eq, I8.max_eq]; omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I8 sign h
  obtain ⟨shifted, eShifted, nShifted, _⟩ :=
    spec_exists (I8.ShiftLeft_spec (UScalar.hcast .I8 sign) width (by omega))
  have shiftedVal : shifted.val = (2 : Int)^width.val * sign.val := by
    rw [nShifted, castSign, Int.shiftLeft_eq]
    have small : sign.val = 0 ∨ sign.val = 1 := by omega
    rcases small with cv|cv <;> rcases cw with c|c|c <;> simp only [cv,c, show I8.size = 256 by simp [I8.size,I8.numBits]] <;> decide
  have lo : IScalar.min .I8 ≤ (UScalar.hcast .I8 sum).val - shifted.val := by
    rw [castSum, shiftedVal, IScalar.min_IScalarTy_I8_eq, I8.min_eq]
    rcases cw with c|c|c <;> simp only [c, Int.reducePow] <;> omega
  have hi : (UScalar.hcast .I8 sum).val - shifted.val ≤ IScalar.max .I8 := by
    rw [castSum, shiftedVal, IScalar.max_IScalarTy_I8_eq, I8.max_eq]
    rcases cw with c|c|c <;> simp only [c, Int.reducePow] <;> omega
  obtain ⟨d, ed, nd⟩ := spec_exists (IScalar.sub_spec lo hi)
  rw [castSum, nsum, shiftedVal] at nd
  have bound : d.val.natAbs ≤ 2^(width.val-1) := by
    rcases cw with c|c|c <;>
      simp only [c, Nat.reduceSub, Nat.reducePow, Int.reducePow] at nd ns uv ⊢ <;> omega
  refine ⟨u,p,half,sign,sum,shifted,d,eu,ep,eh,es,esum,eShifted,ed,?_,bound⟩
  rw [nd, ns, nu, np, pippengerDigit]
  push_cast
  rfl

private def bucketTerm (digit : Int) (P : EdwardsGroup) (j : Nat) : EdwardsGroup :=
  if digit ≠ 0 ∧ digit.natAbs-1 = j then if digit < 0 then -P else P else 0

private theorem weighted_bucket_term (B : Nat) (d : Int) (P : EdwardsGroup) (hd : d.natAbs ≤ B) :
    (∑ j ∈ Finset.range B, (j+1) • bucketTerm d P j) = d • P := by
  by_cases zero : d = 0
  · simp [zero,bucketTerm]
  · have pos : 0 < d.natAbs := by omega
    have mem : d.natAbs-1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (d.natAbs-1)]
    · rw [bucketTerm, ite_eq_left (And.intro zero (rfl : d.natAbs-1 = d.natAbs-1))]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d.natAbs), ← natCast_zsmul]
      by_cases h : d < 0
      · rw [ite_eq_left h, smul_neg, ← neg_zsmul, show -(d.natAbs : Int) = d by omega]
      · rw [ite_eq_right h, show (d.natAbs : Int) = d by omega]
    · intro j hj off
      simp [bucketTerm, Ne.symm off]
    · intro no
      exact False.elim (no mem)

private theorem magnitude_spec (d : I8) (hd : d.val.natAbs ≤ 32) :
    ∃ x : I8, (if d < 0#i8 then -. d else ok d) = ok x ∧
      (core.convert.num.FromUsizeU8.from (IScalar.hcast .U8 x)).val = d.val.natAbs := by
  obtain ⟨x, e, v⟩ : ∃ x : I8, (if d < 0#i8 then -. d else ok d) = ok x ∧
      x.val = (d.val.natAbs : Int) := by
    by_cases h : d < 0#i8
    · have hn : d ≠ IScalar.min .I8 := fun e => by
        rw [IScalar.min_IScalarTy_I8_eq, I8.min_eq] at e
        omega
      obtain ⟨x, ex, nx⟩ := spec_exists (IScalar.neg_step d hn)
      change d.val < 0 at h
      exact ⟨x, by simpa only [show d < 0#i8 from h, ite_true, HNeg.hNeg] using ex, by omega⟩
    · refine ⟨d, by simp only [h, ite_false], ?_⟩
      change ¬ d.val < 0 at h
      omega
  have bv : 0 ≤ x.val ∧ x.val ≤ UScalar.max .U8 := by
    rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
    omega
  have ecast := IScalar.hcast_inBounds_spec .U8 x bv
  have castVal : ((IScalar.hcast .U8 x).val : Int) = x.val := by
    simpa only [WP.spec_ok, lift] using ecast
  exact ⟨x,e,by rw [core.convert.num.FromUsizeU8.from_val_eq]; omega⟩

private theorem signed_bucket_add (A P : Point) (hA : OnCurveRust A) (hP : OnCurveRust P)
    (d : I8) :
    ∃ R, (if d < 0#i8 then edwards.ExtendedPoint.sub A P else edwards.ExtendedPoint.add A P) = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A hA +
        if d.val < 0 then -rustClass P hP else rustClass P hP := by
  by_cases h : d < 0#i8
  · obtain ⟨R,eR,vR,lR⟩ := rust_edwards_sub_spec A P hA.1 hP.1
    have hR : OnCurveRust R :=
      ⟨vR, lR ▸ Solidus416Math.Liquidus416.add_complete hA.2 (Solidus416Math.Liquidus416.neg_onCurve hP.2)⟩
    refine ⟨R, by simp only [h, ite_true, eR], hR, ?_⟩
    rw [ite_eq_left (show d.val < 0 from h)]
    exact (pointClass_eq_of_eq lR hR.2 _).trans
      ((pointClass_add hA.2 (Solidus416Math.Liquidus416.neg_onCurve hP.2)).trans (by rw [pointClass_neg hP.2]))
  · obtain ⟨R,eR,hR,lR⟩ := rust_edwards_add_onCurve A P hA hP
    refine ⟨R, by simp only [h, ite_false, eR], hR, ?_⟩
    rw [ite_eq_right (show ¬ d.val < 0 from h)]
    exact (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_add hA.2 hP.2)

private def BucketsMatch {B : Usize} (buckets : Array Point B)
    (digit : Nat → Int) (P : Nat → EdwardsGroup) (i : Nat) : Prop :=
  ∀ j < B.val, ∃ hj : OnCurveRust buckets[j]!,
    rustClass buckets[j]! hj = ∑ k ∈ Finset.range i, bucketTerm (digit k) (P k) j

private theorem pippenger_fill {T : Type} {B : Usize}
    (inst : edwards.EdwardsRepresentative T) (scalars : Slice scalar.Scalar) (points : Slice T)
    (ps : Nat → Point) (hl : scalars.val.length = points.val.length)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (width bit : Usize) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6)
    (cb : B.val = 2^(width.val-1)) (hb : bit.val < 413)
    (buckets : Array Point B) (i : Usize) (hi : i.val ≤ scalars.val.length)
    (matchBuckets : BucketsMatch buckets
      (fun i => pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val)
      (Classes ps points.val.length hc) i.val) :
    ∃ out, edwards.pippenger_signed_loop0_loop1 width inst scalars points bit buckets i = ok out ∧
      BucketsMatch out
        (fun i => pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val)
        (Classes ps points.val.length hc) scalars.val.length := by
  let digit := fun (k : Nat) => pippengerDigit (ScalarProofs.toNatRust scalars.val[k]!) width.val bit.val
  let C := Classes ps points.val.length hc
  by_cases h : i.val < scalars.val.length
  · have ip : i.val < points.val.length := by omega
    let s := scalars.val[i.val]!
    obtain ⟨u,p,half,sign,sum,shifted,d,eu,ep,eh,es,esum,eShifted,ed,nd,bd⟩ :=
      pippenger_digit_mir s (hs i.val h) bit width hb cw
    have dv : d.val = digit i.val := nd
    have bound : d.val.natAbs ≤ B.val := cb ▸ bd
    have cap : B.val ≤ 32 := by
      rcases cw with w|w|w <;> rw [cb,w] <;> decide
    let j := Usize.ofNatCore (i.val+1)
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h : i.val+1 ≤ (Slice.len scalars).val)
        (Slice.len scalars).bv.isLt)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    let update (d : I8) : Result (Array Point B) := if d != 0#i8 then (do
      let abs ← if d < 0#i8 then -. d else ok d
      let i7 ← lift (IScalar.hcast .U8 abs)
      let i8 ← lift (core.convert.num.FromUsizeU8.from i7)
      let i9 ← i8 - 1#usize
      let (bucket, back) ← Array.index_mut_usize buckets i9
      let t ← Slice.index_usize points i
      let point ← inst.as_edwards t
      let R ← if d < 0#i8 then edwards.ExtendedPoint.sub bucket point
        else edwards.ExtendedPoint.add bucket point
      ok (back R)) else ok buckets
    obtain ⟨b',eUpdate,hUpdate⟩ : ∃ b', update d = ok b' ∧ BucketsMatch b' digit C j.val := by
      by_cases z : d.val = 0
      · have dz : d = 0#i8 := IScalar.eq_of_val_eq z
        refine ⟨buckets, by simp [update,dz], ?_⟩
        intro k hk
        obtain ⟨hK,lK⟩ := matchBuckets k hk
        refine ⟨hK, ?_⟩
        rw [nj, Finset.sum_range_succ, ← dv, z]
        simpa only [bucketTerm, ne_eq, not_true_eq_false, false_and, ite_false, add_zero] using lK
      · have nz : d ≠ 0#i8 := fun e => z (congrArg IScalar.val e)
        obtain ⟨m,em,nm⟩ := magnitude_spec d (bound.trans cap)
        let mU := core.convert.num.FromUsizeU8.from (IScalar.hcast .U8 m)
        let k := Usize.ofNatCore (mU.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) mU.bv.isLt)
        have nk : k.val = d.val.natAbs-1 := by change mU.val-1 = _; rw [nm]
        have kb : k.val < B.val := by omega
        have ek : mU - 1#usize = ok k := sub_ok _ _ (by change 1 ≤ mU.val; rw [nm]; omega)
        obtain ⟨hK,lK⟩ := matchBuckets k.val kb
        obtain ⟨Q,eQ,hQ,lQ⟩ := signed_bucket_add buckets[k.val]! (ps i.val) hK (hc i.val ip) d
        refine ⟨buckets.set k Q, ?_, ?_⟩
        · have eIndex : core.convert.num.FromUsizeU8.from (IScalar.hcast .U8 m) - 1#usize = ok k := ek
          have read : Array.index_mut_usize buckets k = ok (buckets[k.val]!, buckets.set k) := by
            simp only [Array.index_mut_usize, index_ok buckets k kb, bind_tc_ok]
          simp only [update, ite_eq_left (bne_iff_ne.mpr nz), em, lift, eIndex, read, bind_ok]
          change (do
            let t ← Slice.index_usize points i
            let point ← inst.as_edwards t
            let R ← if d < 0#i8 then buckets[k.val]!.sub point else buckets[k.val]!.add point
            ok (buckets.set k R) : Result (Array Point B)) = _
          simp only [slice_index_value points i ip, rep i.val ip, eQ, bind_ok]
        · intro t ht
          by_cases same : k.val = t
          · subst t
            rw [read_set _ _ _ _ rfl kb]
            refine ⟨hQ, ?_⟩
            rw [nj, Finset.sum_range_succ, lQ, lK]
            simp only [bucketTerm, ← dv, z, ne_eq, not_false_eq_true, nk, and_true, ite_true,
              C, digit, Classes, dite_eq_left ip]
          · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
            obtain ⟨hT,lT⟩ := matchBuckets t ht
            refine ⟨hT, ?_⟩
            rw [nj, Finset.sum_range_succ, ← dv]
            simp only [bucketTerm, ← nk, same, and_false, ite_false, add_zero]
            exact lT
    obtain ⟨R, eR, hR⟩ := pippenger_fill inst scalars points ps hl rep hc hs width bit cw cb hb b' j
      (by omega) hUpdate
    refine ⟨R, ?_, hR⟩
    unfold edwards.pippenger_signed_loop0_loop1 at eR ⊢
    apply loop_next (y := (b',j)) _ eR
    have inside : i < Slice.len scalars := by change i.val < (Slice.len scalars).val; simpa using h
    simp only [s] at eu ep
    change (if d != 0#i8 then _ else ok buckets) = ok b' at eUpdate
    simp only [edwards.pippenger_signed_loop0_loop1.body, inside, ite_true,
      slice_index_value scalars i h, ← getElem!_pos scalars.val i.val h, lift,
      eu, ep, eh, es, esum, eShifted, ed, ej, bind_ok]
    have eUpdate' := eUpdate
    simp only [lift, bind_ok] at eUpdate'
    change Std.bind _ (fun bs => ok (cont (bs, j))) = _
    rw [eUpdate', bind_ok]
  · have equal : i.val = scalars.val.length := by omega
    have outside : ¬ i < Slice.len scalars := by change ¬ i.val < (Slice.len scalars).val; simpa using h
    refine ⟨buckets, ?_, equal ▸ matchBuckets⟩
    unfold edwards.pippenger_signed_loop0_loop1
    apply loop_last
    simp only [edwards.pippenger_signed_loop0_loop1.body, outside, ite_false]
termination_by scalars.val.length - i.val
decreasing_by change scalars.val.length - (i.val+1) < scalars.val.length - i.val; omega

private def bucketSuffix (b : Nat → EdwardsGroup) (B j : Nat) : EdwardsGroup :=
  ∑ k ∈ (Finset.range B).filter (j ≤ ·), b k

private theorem bucket_suffix_step (b : Nat → EdwardsGroup) (B j : Nat) (hj : j < B) :
    bucketSuffix b B j = bucketSuffix b B (j+1) + b j := by
  have parts : (Finset.range B).filter (j ≤ ·) =
      insert j ((Finset.range B).filter (j+1 ≤ ·)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : j ∉ (Finset.range B).filter (j+1 ≤ ·) := by simp
  rw [bucketSuffix, parts, Finset.sum_insert fresh, add_comm]
  rfl

private theorem pippenger_triangle {B : Usize} (buckets : Array Point B)
    (hc : ∀ i < B.val, OnCurveRust buckets[i]!)
    (A running : Point) (hA : OnCurveRust A) (hRun : OnCurveRust running)
    (j : Usize) (hj : j.val < B.val)
    (runValue : rustClass running hRun = bucketSuffix (Classes (fun i => buckets[i]!) B.val hc) B.val j.val) :
    ∃ R, edwards.pippenger_signed_loop0_loop2 A buckets running j = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A hA +
        (∑ k ∈ Finset.range j.val, bucketSuffix (Classes (fun i => buckets[i]!) B.val hc) B.val k) := by
  let C := Classes (fun i => buckets[i]!) B.val hc
  by_cases z : j = 0#usize
  · subst j
    refine ⟨A, ?_, hA, by simp⟩
    unfold edwards.pippenger_signed_loop0_loop2
    exact loop_last rfl
  · have nz : j.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
    let k := Usize.ofNatCore (j.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) j.bv.isLt)
    have nk : k.val = j.val-1 := rfl
    have kb : k.val < B.val := by omega
    have nk' : k.val+1 = j.val := by omega
    have ek : j - 1#usize = ok k := sub_ok _ _ (by change 1 ≤ j.val; omega)
    obtain ⟨S,eS,hS,lS⟩ := rust_edwards_add_onCurve running buckets[k.val]! hRun (hc _ kb)
    have ns : rustClass S hS = bucketSuffix C B.val k.val := by
      rw [bucket_suffix_step _ _ _ kb, nk', ← runValue]
      simpa only [rustClass,lS,Classes,C,dite_eq_left kb] using pointClass_add hRun.2 (hc _ kb).2
    obtain ⟨D,eD,hD,lD⟩ := rust_edwards_add_onCurve A S hA hS
    have nd : rustClass D hD = rustClass A hA + bucketSuffix C B.val k.val := by
      rw [← ns]
      exact (pointClass_eq_of_eq lD hD.2 _).trans (pointClass_add hA.2 hS.2)
    obtain ⟨R,eR,hR,lR⟩ := pippenger_triangle buckets hc D S hD hS k kb ns
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.pippenger_signed_loop0_loop2 at eR ⊢
      apply loop_next (y := (D,S,k)) _ eR
      simp only [edwards.pippenger_signed_loop0_loop2.body, ite_eq_left (bne_iff_ne.mpr z),
        ek, index_ok buckets k kb,
        eS, eD, bind_ok]
    · rw [lR, nd, ← nk', Finset.sum_range_succ]
      ac_rfl
termination_by j.val
decreasing_by change j.val-1 < j.val; omega

private theorem pippenger_scale (width i : Usize) (hw : width.val ≤ 6) (hi : i.val ≤ width.val)
    (A : Point) (ha : OnCurveRust A) :
    ∃ R, edwards.pippenger_signed_loop0_loop0 width A i = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (2 : Int)^(width.val-i.val) • rustClass A ha := by
  by_cases h : i.val < width.val
  · let j := Usize.ofNatCore (i.val+1)
      (Nat.lt_of_le_of_lt (by omega : i.val+1 ≤ width.val) width.bv.isLt)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    obtain ⟨D,eD,hD,lD⟩ := rust_edwards_double_onCurve A ha
    obtain ⟨R,eR,hR,lR⟩ := pippenger_scale width j hw (by omega) D hD
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.pippenger_signed_loop0_loop0 at eR ⊢
      apply loop_next (y := (D,j)) _ eR
      simp only [edwards.pippenger_signed_loop0_loop0.body, show i < width from h, ite_true,
        eD, ej, bind_ok]
    · rw [lR, pointClass_rust_double _ _ ha hD lD, smul_smul, ← pow_succ,
        show width.val-j.val+1 = width.val-i.val by omega]
  · have equal : width.val-i.val = 0 := by omega
    refine ⟨A, ?_, ha, by rw [equal, pow_zero, one_zsmul]⟩
    unfold edwards.pippenger_signed_loop0_loop0
    apply loop_last
    simp only [edwards.pippenger_signed_loop0_loop0.body, show ¬ i < width from h, ite_false]
termination_by width.val-i.val
decreasing_by change width.val-(i.val+1) < width.val-i.val; omega

private theorem pippenger_bucket_sum {B : Usize} (buckets : Array Point B)
    (digit : Nat → Int) (C : Nat → EdwardsGroup) (n : Nat)
    (spec : BucketsMatch buckets digit C n) (bound : ∀ i < n, (digit i).natAbs ≤ B.val) :
    ∑ j ∈ Finset.range B.val, (j+1) •
        Classes (fun i => buckets[i]!) B.val (fun j h => (spec j h).choose) j =
      ∑ i ∈ Finset.range n, digit i • C i := by
  calc
    _ = ∑ j ∈ Finset.range B.val, (j+1) •
        ∑ i ∈ Finset.range n, bucketTerm (digit i) (C i) j := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [Classes, dite_eq_left h, (spec j h).choose_spec]
    _ = _ := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact weighted_bucket_term B.val _ _ (bound i (Finset.mem_range.mp hi))


private def windowSuffix (windows : Nat → EdwardsGroup) (c W w : Nat) : EdwardsGroup :=
  ∑ t ∈ (Finset.range W).filter (w ≤ ·), (2 : Int)^(c*(t-w)) • windows t

private theorem window_suffix_step (windows : Nat → EdwardsGroup)
    (c W w : Nat) (hw : w < W) :
    windowSuffix windows c W w = (2 : Int)^c • windowSuffix windows c W (w+1) + windows w := by
  have parts : (Finset.range W).filter (w ≤ ·) =
      insert w ((Finset.range W).filter (w+1 ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : w ∉ (Finset.range W).filter (w+1 ≤ ·) := by simp
  simp only [windowSuffix, parts, Finset.sum_insert fresh, Nat.sub_self, Nat.mul_zero,
    pow_zero, one_zsmul, Finset.smul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [show i-w = 1+(i-(w+1)) by omega, Nat.mul_add, Nat.mul_one, pow_add]
  simp only [smul_smul]

private theorem window_suffix_end (windows : Nat → EdwardsGroup)
    (c W : Nat) : windowSuffix windows c W W = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨less,le⟩
  exact False.elim ((Nat.not_lt_of_ge le) (Finset.mem_range.mp less))

private def chunkWindows (scalars : Slice scalar.Scalar) (C : Nat → EdwardsGroup)
    (width w : Nat) : EdwardsGroup :=
  ∑ i ∈ Finset.range scalars.val.length,
    pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width (width*w) • C i

private theorem wnaf_bits : edwards.WNAF_BITS = ok 413#usize := by
  rw [edwards.WNAF_BITS.eq_def, edwards.SCALAR_BITS.eq_def]
  exact next_index 412#usize 1#usize (by decide)

private theorem chunk_windows_value (scalars : Slice scalar.Scalar) (C : Nat → EdwardsGroup)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (c W : Nat) (params : (c = 4 ∧ W = 104) ∨ (c = 5 ∧ W = 83) ∨ (c = 6 ∧ W = 69)) :
    windowSuffix (chunkWindows scalars C c) c W 0 =
      ∑ i ∈ Finset.range scalars.val.length, ScalarProofs.toNatRust scalars.val[i]! • C i := by
  simp only [windowSuffix, chunkWindows, Nat.zero_le, Finset.filter_true, Nat.sub_zero, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have subOrder := Nat.lt_trans (hs i (Finset.mem_range.mp hi)) (by decide : Solidus416Math.nL < 2^412)
  simp only [smul_smul, mul_comm ((2 : Int) ^ _), ← Finset.sum_smul,
    pippengerDigit_sum _ _ _ subOrder params, natCast_zsmul]

private theorem pippenger_window {T : Type} {B : Usize}
    (inst : edwards.EdwardsRepresentative T) (scalars : Slice scalar.Scalar) (points : Slice T)
    (ps : Nat → Point) (hl : scalars.val.length = points.val.length)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (width bit : Usize) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6)
    (cb : B.val = 2^(width.val-1)) (hb : bit.val < 413)
    (I A : Point) (hI : OnCurveRust I) (zero : rustClass I hI = 0) (hA : OnCurveRust A) :
    ∃ buckets last running D R,
      edwards.pippenger_signed_loop0_loop1 width inst scalars points bit (Array.repeat B I) 0#usize = ok buckets ∧
      B - 1#usize = ok last ∧ Array.index_usize buckets last = ok running ∧
      edwards.ExtendedPoint.add A running = ok D ∧
      edwards.pippenger_signed_loop0_loop2 D buckets running last = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A hA +
        ∑ i ∈ Finset.range scalars.val.length,
          pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val •
            Classes ps points.val.length hc i := by
  have bPos : 0 < B.val := by rw [cb]; positivity
  let last := Usize.ofNatCore (B.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) B.bv.isLt)
  have nlast : last.val+1 = B.val := by change B.val-1+1 = B.val; omega
  have el : B - 1#usize = ok last := sub_ok B 1#usize (by change 1 ≤ B.val; omega)
  let digit (i : Nat) := pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val
  let C := Classes ps points.val.length hc
  obtain ⟨buckets,eB,hB⟩ := pippenger_fill inst scalars points ps hl rep hc hs width bit
    cw cb hb (Array.repeat B I) 0#usize (Nat.zero_le _) (by
      intro j hj
      rw [read_repeat _ _ hj]
      exact ⟨hI, by simp [zero]⟩)
  let onCurve : ∀ j < B.val, OnCurveRust buckets[j]! := fun j hj => (hB j hj).choose
  let bucket := Classes (fun j => buckets[j]!) B.val onCurve
  have inside : last.val < B.val := by omega
  let run := buckets[last.val]!
  have hRun := onCurve last.val inside
  have eq : (Finset.range B.val).filter (last.val ≤ ·) = {last.val} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have nRun : rustClass run hRun = bucketSuffix bucket B.val last.val := by
    rw [bucketSuffix, eq, Finset.sum_singleton]
    change _ = Classes (fun j => buckets[j]!) B.val onCurve last.val
    rw [Classes, dite_eq_left inside]
  obtain ⟨D, eD, hD, lD⟩ := rust_edwards_add_onCurve A run hA hRun
  obtain ⟨R,eR,hR,lR⟩ := pippenger_triangle buckets onCurve D run hD hRun last inside nRun
  refine ⟨buckets, last, run, D, R, eB, el, index_ok buckets last inside, eD, eR, hR, ?_⟩
  have nD : rustClass D hD = rustClass A hA + rustClass run hRun :=
    (pointClass_eq_of_eq lD hD.2 _).trans (pointClass_add hA.2 hRun.2)
  have nR : rustClass R hR = rustClass A hA + ∑ j ∈ Finset.range B.val, bucketSuffix bucket B.val j := by
    have parts := (congrArg (fun n => ∑ j ∈ Finset.range n, bucketSuffix bucket B.val j)
      nlast.symm).trans (Finset.sum_range_succ _ _)
    rw [lR, nD, nRun, parts]
    ac_rfl
  rw [nR, show (∑ j ∈ Finset.range B.val, bucketSuffix bucket B.val j) =
      ∑ j ∈ Finset.range B.val, (j+1) • bucket j from triangle_bucket_sum B.val bucket]
  unfold bucket onCurve
  have bounds (i : Nat) (hi : i < scalars.val.length) : (digit i).natAbs ≤ B.val := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,v⟩ :=
      pippenger_digit_mir scalars.val[i]! (hs i hi) bit width hb cw
    change (pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val).natAbs ≤ B.val
    rw [← e,cb]
    exact v
  rw [pippenger_bucket_sum buckets digit C scalars.val.length hB bounds]

private theorem pippenger_horner {T : Type} (B : Usize) (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (width W : Usize) (params : (width.val = 4 ∧ W.val = 104) ∨
      (width.val = 5 ∧ W.val = 83) ∨ (width.val = 6 ∧ W.val = 69))
    (cb : B.val = 2^(width.val-1)) (I : Point) (hI : OnCurveRust I) (zeroI : rustClass I hI = 0)
    (A : Point) (hA : OnCurveRust A) (w : Usize) (hw : w.val ≤ W.val)
    (init : rustClass A hA = windowSuffix
      (chunkWindows scalars (Classes ps points.val.length hc) width.val) width.val W.val w.val) :
    ∃ R, edwards.pippenger_signed_loop0 width B inst I scalars points W A w = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = windowSuffix
        (chunkWindows scalars (Classes ps points.val.length hc) width.val) width.val W.val 0 := by
  let C := Classes ps points.val.length hc
  let values := chunkWindows scalars C width.val
  by_cases zero : w = 0#usize
  · subst w
    unfold edwards.pippenger_signed_loop0
    exact ⟨A, loop_last rfl, hA, init⟩
  · have nz : w.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    let j := Usize.ofNatCore (w.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.bv.isLt)
    have nj : j.val = w.val-1 := rfl
    have ej : w - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ w.val; omega)
    have jb : j.val < W.val := by omega
    have jp : j.val+1 = w.val := by omega
    have cw := params.imp And.left (Or.imp And.left And.left)
    have bBound : j.val * width.val < 413 := by
      rcases params with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] <;> rw [b] at jb <;> omega
    let bit := Usize.ofNat (j.val * width.val) (by change _ ≤ 4294967295; omega)
    have nbit : bit.val = j.val * width.val := rfl
    have eb : j * width = ok bit := mul_index _ _ _
    obtain ⟨S, eS, hS, lS⟩ : ∃ S,
        (if w != W then edwards.pippenger_signed_loop0_loop0 width A 0#usize else ok A) = ok S ∧
        ∃ hS : OnCurveRust S, rustClass S hS = (2 : Int)^width.val • rustClass A hA := by
      by_cases first : w = W
      · subst w
        have z : rustClass A hA = 0 := init.trans (window_suffix_end values width.val W.val)
        exact ⟨A, by simp, hA, by simp only [z, smul_zero]⟩
      · obtain ⟨D, eD, hD, lD⟩ := pippenger_scale width 0#usize (by omega) (Nat.zero_le _) A hA
        refine ⟨D, ?_, hD, ?_⟩
        · rw [ite_eq_left (bne_iff_ne.mpr first)]
          exact eD
        · simpa only [show (0#usize).val = 0 from rfl, Nat.sub_zero] using lD
    obtain ⟨buckets, last, run, D, P, eB, eL, eRead, eD, eP, hP, lP⟩ :=
      pippenger_window inst scalars points ps hl hs rep hc width bit cw cb bBound I S hI zeroI hS
    have next : rustClass P hP = windowSuffix values width.val W.val j.val := by
      rw [lP, lS, init, window_suffix_step _ _ _ _ jb, jp, nbit, Nat.mul_comm j.val]
      rfl
    obtain ⟨R,eR,hR,lR⟩ := pippenger_horner B inst scalars points ps hl hs rep hc width W params
      cb I hI zeroI P hP j (by omega) next
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.pippenger_signed_loop0 at eR ⊢
    apply loop_next (y := (P,j)) _ eR
    by_cases first : w = W
    · have s : A = S := by
        simpa only [first, bne_self_eq_false, Bool.false_eq_true, ite_false, Result.ok.injEq] using eS
      subst S
      have fill : edwards.pippenger_signed_loop0_loop3 width inst scalars points bit
          (Array.repeat B I) 0#usize = ok buckets := eB
      have triangle : edwards.pippenger_signed_loop0_loop4 D buckets run last = ok P := eP
      have ground : (w != W) = false := bne_eq_false_iff_eq.mpr first
      simp only [edwards.pippenger_signed_loop0.body, ite_eq_left (bne_iff_ne.mpr zero), ground,
        Bool.false_eq_true, ite_false, ej, eb, fill, eL, eRead, eD, triangle, bind_ok]
    · have scale : edwards.pippenger_signed_loop0_loop0 width A 0#usize = ok S := by
        simpa only [ite_eq_left (bne_iff_ne.mpr first)] using eS
      simp only [edwards.pippenger_signed_loop0.body, ite_eq_left (bne_iff_ne.mpr zero),
        ite_eq_left (bne_iff_ne.mpr first), scale, ej, eb, eB, eL, eRead, eD, eP, bind_ok]
termination_by w.val
decreasing_by change w.val-1 < w.val; omega

private theorem pippenger_spec {T : Type} (B : Usize) (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (width : Usize) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6) (cb : B.val = 2^(width.val-1)) :
    ∃ R, edwards.pippenger_signed width B inst scalars points = ok R ∧ ∃ hR : OnCurveRust R,
      rustClass R hR = ∑ k ∈ Finset.range points.val.length,
        ScalarProofs.toNatRust scalars.val[k]! • Classes ps points.val.length hc k := by
  have nz : width.val ≠ 0 := by omega
  obtain ⟨W,eW,nW⟩ := spec_exists (UScalar.div_ceil.spec 413#usize width nz)
  have params : (width.val = 4 ∧ W.val = 104) ∨
      (width.val = 5 ∧ W.val = 83) ∨ (width.val = 6 ∧ W.val = 69) := by
    rcases cw with e | e | e
    · exact Or.inl ⟨e, nW.trans (by rw [e]; decide)⟩
    · exact Or.inr (Or.inl ⟨e, nW.trans (by rw [e]; decide)⟩)
    · exact Or.inr (Or.inr ⟨e, nW.trans (by rw [e]; decide)⟩)
  obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
  have zI : rustClass I hI = 0 :=
    (pointClass_eq_of_eq lI hI.2 Solidus416Math.Liquidus416.identity_onCurve).trans pointClass_identity
  have init : rustClass I hI = windowSuffix (chunkWindows scalars (Classes ps points.val.length hc) width.val)
      width.val W.val W.val := zI.trans (window_suffix_end _ _ _).symm
  obtain ⟨R,eR,hR,lR⟩ := pippenger_horner B inst scalars points ps hl hs rep hc width W params
    cb I hI zI I hI W le_rfl init
  refine ⟨R, by simp only [edwards.pippenger_signed, wnaf_bits,
    core.num.Usize.div_ceil, eW, eI, eR, bind_ok], hR, ?_⟩
  rw [lR, chunk_windows_value _ _ hs _ _ params, hl]

private theorem multiscalar_equal {T : Type} (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hp : ∀ i < points.val.length, OnCurveRust (ps i)) :
    ∃ R, edwards.vartime_multiscalar_mul inst scalars points = ok (some R) ∧
      ∃ hR : OnCurveRust R, rustClass R hR = ∑ k ∈ Finset.range points.val.length,
        ScalarProofs.toNatRust scalars.val[k]! • Classes ps points.val.length hp k := by
  have sameLen : Slice.len scalars = Slice.len points :=
    UScalar.eq_of_val_eq (by simpa only [Slice.len_val] using hl)
  by_cases empty : points.val.length = 0
  · obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
    refine ⟨I, ?_, hI, by simp only [rustClass, lI, pointClass_identity, empty, Finset.sum_range_zero]⟩
    simp only [edwards.vartime_multiscalar_mul, sameLen, bne_self_eq_false, Bool.false_eq_true,
      ite_false, Slice.len_val, empty, eI, bind_ok]
  by_cases singleton : points.val.length = 1
  · have readP : (0#usize).val < points.val.length := by rw [singleton]; decide
    have readS : (0#usize).val < scalars.val.length := by rw [hl, singleton]; decide
    have readScalar : Slice.index_usize scalars 0#usize = ok scalars.val[0]! :=
      (slice_index_value scalars _ readS).trans (congrArg ok (getElem!_pos scalars.val 0 readS).symm)
    obtain ⟨R, eR, hR, lR⟩ := vartime_mul_scalar_class (ps 0) scalars.val[0]!
      (hp 0 readP) (hs 0 readS)
    refine ⟨R, ?_, hR, ?_⟩
    · simp only [edwards.vartime_multiscalar_mul, sameLen, bne_self_eq_false,
        Bool.false_eq_true, ite_false, Slice.len_val, singleton, slice_index_value points _ readP,
        rep _ readP, readScalar, bind_ok]
      change Std.bind ((ps 0).vartime_mul_scalar scalars.val[0]!) (fun q => ok (some q)) = _
      rw [eR, bind_ok]
    · simpa only [singleton, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Classes, dite_eq_left (by decide : (0 : Nat) < 1)] using lR
  let n := points.val.length
  have big : 2 ≤ n := by dsimp only [n]; omega
  have nn : points.val.length = (n-2)+2 := by dsimp only [n]; omega
  have size : 2#usize ≤ Slice.len points := by change 2 ≤ (Slice.len points).val; simpa using big
  by_cases small : n ≤ 16
  · obtain ⟨R,eR,hR,lR⟩ := straus_spec inst scalars points ps hl small hs rep hp
    have bound : Slice.len points ≤ 16#usize := by change (Slice.len points).val ≤ 16; simpa using small
    refine ⟨R, ?_, hR, lR⟩
    simp only [edwards.vartime_multiscalar_mul, sameLen, bne_self_eq_false, Bool.false_eq_true,
      ite_false, Slice.len_val, nn, size, bound, ite_true, eR, bind_ok]
  have big' : 17#usize ≤ Slice.len points := by change 17 ≤ (Slice.len points).val; simp; omega
  have notSmall : ¬ Slice.len points ≤ 16#usize := by
    change ¬ (Slice.len points).val ≤ 16
    simpa using small
  by_cases mid : n ≤ 48
  · have bound : Slice.len points ≤ 48#usize := by change (Slice.len points).val ≤ 48; simpa using mid
    obtain ⟨R,eR,hR,lR⟩ := pippenger_spec 8#usize inst scalars points ps hl hs rep hp
      4#usize (Or.inl rfl) (by decide)
    refine ⟨R, ?_, hR, lR⟩
    simp only [edwards.vartime_multiscalar_mul, sameLen, bne_self_eq_false, Bool.false_eq_true,
      ite_false, ite_true, Slice.len_val, nn, size, notSmall, big', bound, eR, bind_ok]
  · have bound : ¬ Slice.len points ≤ 48#usize := by
      change ¬ (Slice.len points).val ≤ 48
      simpa using mid
    have atleast49 : 49#usize ≤ Slice.len points := by
      change 49 ≤ (Slice.len points).val
      simp only [Slice.len_val]
      change 49 ≤ n
      omega
    by_cases medium : n ≤ 128
    · have atmost128 : Slice.len points ≤ 128#usize := by
        change (Slice.len points).val ≤ 128
        simpa only [Slice.len_val] using medium
      obtain ⟨R,eR,hR,lR⟩ := pippenger_spec 16#usize inst scalars points ps hl hs rep hp
        5#usize (Or.inr (Or.inl rfl)) (by decide)
      refine ⟨R, ?_, hR, lR⟩
      simp only [edwards.vartime_multiscalar_mul, sameLen, bne_self_eq_false, Bool.false_eq_true,
        ite_false, ite_true, Slice.len_val, nn, size, notSmall, big', bound, atleast49,
        atmost128, eR, bind_ok]
    · have above128 : ¬ Slice.len points ≤ 128#usize := by
        change ¬ (Slice.len points).val ≤ 128
        simpa only [Slice.len_val] using medium
      obtain ⟨R,eR,hR,lR⟩ := pippenger_spec 32#usize inst scalars points ps hl hs rep hp
        6#usize (Or.inr (Or.inr rfl)) (by decide)
      refine ⟨R, ?_, hR, lR⟩
      simp only [edwards.vartime_multiscalar_mul, sameLen, bne_self_eq_false, Bool.false_eq_true,
        ite_false, ite_true, Slice.len_val, nn, size, notSmall, big', bound, atleast49,
        above128, eR, bind_ok]

private theorem multiscalar_different {T : Type} (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (h : scalars.val.length ≠ points.val.length) :
    edwards.vartime_multiscalar_mul inst scalars points = ok none := by
  have len : Slice.len scalars ≠ Slice.len points := fun e => h (by
    simpa only [Slice.len_val] using congrArg UScalar.val e)
  simp only [edwards.vartime_multiscalar_mul, ite_eq_left (bne_iff_ne.mpr len)]

private theorem multiscalar_projective (scalars : Slice scalar.Scalar) (points : Slice Point)
    (h : scalars.val.length = points.val.length) (hp : ∀ i < points.val.length, OnCurveRust points.val[i]!)
    (R : Point) (hR : OnCurveRust R) (e : rustClass R hR = ∑ k ∈ Finset.range points.val.length,
      ScalarProofs.toNatRust scalars.val[k]! • Classes (fun i => points.val[i]!) points.val.length hp k) :
    ProjEq (toModelPoint R) (multiScalarSum scalars points) := by
  unfold multiScalarSum
  rw [h]
  apply (pointClass_eq (hp := hR.2) (hq := multiScalarPrefix_onCurve scalars _ _ hp)).mp
  rw [multiScalarPrefix_class]
  exact e

theorem rust_edwards_vartime_multiscalar_mul_spec (scalars : Slice scalar.Scalar) (points : Slice Point)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (hp : ∀ i < points.val.length, OnCurveRust points.val[i]!) :
    (edwards.ExtendedPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, edwards.ExtendedPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        OnCurveRust R ∧ ProjEq (toModelPoint R) (multiScalarSum scalars points)) := by
  let inst := edwards.ExtendedPoint.Insts.Liquidus416EdwardsEdwardsRepresentative
  change (edwards.vartime_multiscalar_mul inst scalars points = ok none ↔ _) ∧ _
  have good (h : scalars.val.length = points.val.length) :=
    multiscalar_equal inst scalars points (fun i => points.val[i]!) h hs
      (fun i hi => congrArg ok (getElem!_pos points.val i hi).symm) hp
  refine ⟨⟨?_, multiscalar_different inst scalars points⟩, ?_⟩
  · intro none same
    obtain ⟨_, e, _, _⟩ := good same
    have eq := Result.ok_injective (none.symm.trans e)
    cases eq
  · intro same
    obtain ⟨R, e, hR, v⟩ := good same
    exact ⟨R, e, hR, multiscalar_projective scalars points same hp R hR v⟩

theorem rust_subgroup_vartime_multiscalar_mul_spec (scalars : Slice scalar.Scalar) (points : Slice edwards.SubgroupPoint)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (hp : ∀ i < points.val.length, InSubgroup points.val[i]!) :
    (edwards.SubgroupPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, edwards.SubgroupPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        InSubgroup R ∧ ProjEq (toModelPoint R) (multiScalarSum scalars points)) := by
  let inst := edwards.SubgroupPoint.Insts.Liquidus416EdwardsEdwardsRepresentative
  have onCurve (i : Nat) (hi : i < points.val.length) : OnCurveRust points.val[i]! := (hp i hi).1
  have good (h : scalars.val.length = points.val.length) :
      ∃ R, edwards.SubgroupPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        InSubgroup R ∧ ProjEq (toModelPoint R) (multiScalarSum scalars points) := by
    obtain ⟨R, e, hR, v⟩ := multiscalar_equal inst scalars points (fun i => points.val[i]!) h hs
      (fun i hi => congrArg ok (getElem!_pos points.val i hi).symm) onCurve
    refine ⟨R, ?_, (inSubgroup_iff R hR).mpr ?_, multiscalar_projective scalars points h onCurve R hR v⟩
    · unfold edwards.SubgroupPoint.vartime_multiscalar_mul
      rw [e, bind_ok]
    · rw [v, Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have bound := Finset.mem_range.mp hi
      rw [Classes, dite_eq_left bound, smul_comm nL, (inSubgroup_iff _ (onCurve i bound)).mp (hp i bound), smul_zero]
  refine ⟨⟨?_, ?_⟩, good⟩
  · intro none same
    obtain ⟨_, e, _, _⟩ := good same
    have eq := Result.ok_injective (none.symm.trans e)
    cases eq
  · intro different
    unfold edwards.SubgroupPoint.vartime_multiscalar_mul
    rw [multiscalar_different inst scalars points different, bind_ok]

end Liquidus416Core.EdwardsProofs
