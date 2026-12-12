import Solidus416Core.EdwardsCombCertificate
import Solidus416Core.EdwardsCoreProofs

/-! The affine basepoint tables and the fixed-base comb. -/

open Aeneas Aeneas.Std Result ControlFlow solidus416 solidus416.field
open scoped BigOperators

namespace Solidus416Core.EdwardsBaseProofs

open FieldProofs FieldCompleteProofs
open ScalarCompleteProofs (rust_scalar_to_bytes_spec)
open Solidus416Math.Edwards (OnCurve ProjEq scalarAction)
open Solidus416Math.PrimeP (F residue)
local notation "Point" => edwards.EdwardsPoint

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

open EdwardsCoreProofs
open Solidus416Math.Edwards (Coords Curve ExtendedCoords ExtendedOnCurve scalarAction_onCurve
  basepoint basepoint_onCurve identity identity_onCurve neg neg_onCurve)

local instance (P : Coords) : Decidable (Curve P) := by
  unfold Curve
  infer_instance

attribute [local irreducible] scalarAction

theorem one_array :
    FieldElement.ONE = ok (Array.make 8#usize
      [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]) := by
  obtain ⟨r, er, nr, _⟩ := ScalarProofs.spec_exists
    (U64.ShiftRight_spec 1#u64 52#usize (by decide))
  have zero : r = 0#u64 := UScalar.eq_of_val_eq (nr.trans (by decide))
  have shift : 1#u64 >>> 52#usize = ok 0#u64 := zero ▸ er
  simp only [FieldElement.ONE, FieldElement.from_u64, solidus416.field.LIMB_BITS,
    mask_ok, bind_ok, lift, shift]
  rfl

abbrev baseClass : EdwardsGroup := pointClass basepoint basepoint_onCurve

theorem rust_affine_identity_spec :
    ∃ I, edwards.AffineNiels.IDENTITY = ok I ∧ ValidAffine I ∧ affineModel I = identity := by
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  let I : Affine := ⟨FieldElement.ZERO, o, FieldElement.ZERO⟩
  refine ⟨I, by simp only [edwards.AffineNiels.IDENTITY.eq_def, eo, bind_ok, I],
    ⟨rust_zero_valid, ho, rust_zero_valid, ?_⟩, ?_⟩
  · simp only [I, rust_zero_field, lo, zero_mul, mul_zero]
  · simp only [I, affineModel, identity, rust_zero_field, lo]

theorem rust_affine_generator_spec :
    ∃ G, edwards.EdwardsPoint.GENERATOR_NIELS = ok G ∧ ValidAffine G ∧ affineModel G = basepoint := by
  let G : Affine :=
    ⟨(Array.make 8#usize [
          65905890726473#u64, 1043204715942023#u64, 1041118152122915#u64,
          1538420367538533#u64, 4165572985980470#u64, 248534425191528#u64,
          2492474322994723#u64, 1631723516005112#u64
          ]),
     (Array.make 8#usize [
          4200183740104750#u64, 4188533648639852#u64, 3275168102072179#u64,
          1853602598820797#u64, 2065399190248666#u64, 2357665783865386#u64,
          1484692502551335#u64, 3665960320438261#u64
          ]),
     (Array.make 8#usize [
          2517964672798101#u64, 2112099151850433#u64, 3387079183858909#u64,
          72398840838772#u64, 3556646003539842#u64, 2095961475217992#u64,
          425857355184005#u64, 2828838116763944#u64
          ])⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · simp only [edwards.EdwardsPoint.GENERATOR_NIELS.eq_def, edwards.EdwardsPoint.GENERATOR.eq_def,
      one_array, bind_ok, G]
  · decide +kernel
  · have hx : toField G.x = basepoint.x :=
      Fin.ext (by decide +kernel)
    have hy : toField G.y = basepoint.y :=
      Fin.ext (by decide +kernel)
    exact congrArg₂ (fun x y : F => (⟨x, y, 1⟩ : Coords)) hx hy

theorem rust_affine_neg (Q : Affine) (hq : ValidAffine Q) :
    ∃ R, edwards.AffineNiels.Insts.CoreOpsArithNegAffineNiels.neg Q = ok R ∧
      ValidAffine R ∧ affineModel R = neg (affineModel Q) := by
  obtain ⟨x, ex, hx, lx⟩ := rust_neg_spec Q.x hq.1
  obtain ⟨k, ek, hk, lk⟩ := rust_neg_spec Q.k_xy hq.2.2.1
  refine ⟨⟨x,Q.y,k⟩, by simp only [edwards.AffineNiels.Insts.CoreOpsArithNegAffineNiels.neg,
    rust_neg_trait, ex, ek, bind_ok], ⟨hx,hq.2.1,hk,?_⟩, by simp only [affineModel, neg, lx]⟩
  change toField k = _
  rw [lk, hq.2.2.2]
  simp only [lx]
  clear * - Q
  grobner

theorem rust_affine_conditional_select (P Q : Affine) (hp : ValidAffine P) (hq : ValidAffine Q)
    (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    ∃ R, edwards.AffineNiels.Insts.SubtleConditionallySelectable.conditional_select P Q c = ok R ∧
      ValidAffine R ∧ (c = 0#u8 → R = P) ∧ (c = 1#u8 → R = Q) := by
  obtain ⟨x, ex, _, x0, x1⟩ := rust_conditional_select_spec P.x Q.x c hp.1 hq.1
  obtain ⟨y, ey, _, y0, y1⟩ := rust_conditional_select_spec P.y Q.y c hp.2.1 hq.2.1
  obtain ⟨k, ek, _, k0, k1⟩ := rust_conditional_select_spec P.k_xy Q.k_xy c hp.2.2.1 hq.2.2.1
  let R : Affine := ⟨x,y,k⟩
  have h0 (h : c = 0#u8) : R = P := by cases P; simp only [R, x0 h, y0 h, k0 h]
  have h1 (h : c = 1#u8) : R = Q := by cases Q; simp only [R, x1 h, y1 h, k1 h]
  exact ⟨R, by simp only [edwards.AffineNiels.Insts.SubtleConditionallySelectable.conditional_select,
    ex, ey, ek, bind_ok, R], hc.elim (fun h => h0 h ▸ hp) (fun h => h1 h ▸ hq), h0, h1⟩

theorem rust_affine_select_spec (table : Array Affine 32#usize) (digit : U8)
    (hd : digit.val < 32) (hv : ∀ i < 32, ValidAffine table[i]!) :
    edwards.AffineNiels.select table digit = ok table[digit.val]! := by
  have run (P : Affine) (hp : ValidAffine P) (i : Usize) (hi : i.val ≤ 32)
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
      obtain ⟨R, eR, hR, z, o⟩ := rust_affine_conditional_select P table[i.val]! hp (hv _ h)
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
  obtain ⟨I, ei, hi, _⟩ := rust_affine_identity_spec
  rw [edwards.AffineNiels.select, ei, bind_ok]
  exact run I hi 0#usize (by decide) (fun h => (Nat.not_lt_zero _ h).elim)

theorem rust_edwards_add_niels (P : Point) (Q : Affine)
    (hp : OnCurveRust P) (hq : ValidAffine Q) (hc : OnCurve (affineModel Q)) :
    ∃ R, edwards.EdwardsPoint.add_niels P Q = ok R ∧
      edwards.EdwardsPoint.add_niels_to_projective P Q = ok (project R) ∧
      ∃ hr : OnCurveRust R, rustClass R hr = rustClass P hp + pointClass (affineModel Q) hc := by
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec P.x Q.x hp.1.1 hq.1
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec P.y Q.y hp.1.2.1 hq.2.1
  obtain ⟨c, ec, hc', lc⟩ := rust_mul_spec P.t Q.k_xy hp.1.2.2.2 hq.2.2.1
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec P.x P.y hp.1.1 hp.1.2.1
  obtain ⟨u, eu, hu, lu⟩ := rust_add_spec Q.x Q.y hq.1 hq.2.1
  obtain ⟨su, esu, hsu, lsu⟩ := rust_mul_spec s u hs hu
  obtain ⟨v, ev, hv, lv⟩ := rust_sub_spec su a hsu ha
  obtain ⟨e, ee, he, le⟩ := rust_sub_spec v b hv hb
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec P.z c hp.1.2.2.1 hc'
  obtain ⟨g, eg, hg, lg⟩ := rust_add_spec P.z c hp.1.2.2.1 hc'
  obtain ⟨h, eh, hh, lh⟩ := rust_sub_spec b a hb ha
  obtain ⟨X, eX, hX, lX⟩ := rust_mul_spec e g he hg
  obtain ⟨Y, eY, hY, lY⟩ := rust_mul_spec f h hf hh
  obtain ⟨Z, eZ, hZ, lZ⟩ := rust_mul_spec f g hf hg
  obtain ⟨T, eT, hT, lT⟩ := rust_mul_spec e h he hh
  let R : Point := ⟨X,Y,Z,T⟩
  let S : ExtendedCoords := ⟨toField Q.x, toField Q.y, 1, toField Q.x * toField Q.y⟩
  have hs : ExtendedOnCurve S := ⟨hc, by simp only [S, one_mul]⟩
  have eqC : toField c = (44875 : F) * (toField P.t * (toField Q.x * toField Q.y)) := by
    have hk : toField Q.k_xy = (44875 : F) * (toField Q.x * toField Q.y) := hq.2.2.2
    rw [lc, hk]
    clear * - P Q
    grobner
  have model : toExtendedModel R = extendedSum (toExtendedModel P) S := by
    simp only [toExtendedModel, extendedSum, R, S, lX, lY, lZ, lT, le, lf, lg, lh, lv,
      lsu, la, lb, eqC, ls, lu, mul_one]
  have hm := extendedSum_complete ((onCurveRust_iff P).mp hp).2 hs
  rw [← model] at hm
  have hR : OnCurveRust R := (onCurveRust_iff R).mpr ⟨⟨hX,hY,hZ,hT⟩, hm.1⟩
  refine ⟨R, ?_, ?_, hR, (pointClass_eq.mpr hm.2).trans (pointClass_add hp.2 hc)⟩
  · simp +zetaHave only [edwards.EdwardsPoint.add_niels, edwards.EdwardsPoint.add_niels_factors,
      rust_mul_trait, rust_add_trait, rust_sub_trait, ea, eb, ec, es, eu, esu, ev, ee, ef, eg,
      eh, bind_ok, R]
    change (do let x ← e.mul g; let y ← f.mul h; let z ← f.mul g; let t ← e.mul h;
               ok (⟨x,y,z,t⟩ : Point)) = _
    simp only [eX,eY,eZ,eT,bind_tc_ok]
  · simp +zetaHave only [edwards.EdwardsPoint.add_niels_to_projective, edwards.EdwardsPoint.add_niels_factors,
      rust_mul_trait, rust_add_trait, rust_sub_trait, ea, eb, ec, es, eu, esu, ev, ee, ef, eg,
      eh, bind_ok, project, R]
    change (do let x ← e.mul g; let y ← f.mul h; let z ← f.mul g;
               ok (⟨x,y,z⟩ : Projective)) = _
    simp only [eX,eY,eZ,bind_tc_ok]

private theorem doubleN_class (n : Nat) (P : Solidus416Math.Edwards.Coords) (hp : OnCurve P) :
    ∃ hc : OnCurve (doubleN Solidus416Math.Edwards.double n P),
      pointClass (doubleN Solidus416Math.Edwards.double n P) hc = (2^n : Nat) • pointClass P hp := by
  induction n with
  | zero => exact ⟨hp, by simp [doubleN]⟩
  | succ n ih =>
    obtain ⟨h, g⟩ := ih
    refine ⟨Solidus416Math.Edwards.double_complete h, ?_⟩
    simp only [doubleN, pointClass_double h, g, smul_smul, pow_succ']

def signValue (b : Bool) : Int := 2 * b.toNat - 1

def combWeight (c m : Nat) : Int :=
  2^(84*c+70) + ∑ t ∈ Finset.range 5, signValue (m.testBit t) * 2^(84*c+14*t)

attribute [local irreducible] doubleN

def CombSpec (table : CombTable) : Prop :=
  ∀ c < 5, ∀ m < 32, ValidAffine (table[c]!)[m]! ∧
    ∃ h : OnCurve (combEntry table c m),
      pointClass (combEntry table c m) h =
        combWeight c m • pointClass Solidus416Math.Edwards.basepoint Solidus416Math.Edwards.basepoint_onCurve

theorem basepoint_comb_spec :
    ∃ table, edwards.basepoint_tables.BASEPOINT_COMB = table ∧ CombSpec table := by
  obtain ⟨table, et, certificate⟩ := comb_certificate
  obtain ⟨curve, first, step⟩ := comb_tooth_certificate
  let B := pointClass Solidus416Math.Edwards.basepoint Solidus416Math.Edwards.basepoint_onCurve
  have ht (i : Nat) (hi : i < 30) : OnCurve (combTooth i) :=
    ⟨(show (1 : F) ≠ 0 from by decide), curve ⟨i, hi⟩⟩
  have toothClass (i : Nat) (hi : i < 30) :
      pointClass (combTooth i) (ht i hi) = (2^ (14*i) : Nat) • B := by
    induction i with
    | zero => simpa only [Nat.mul_zero, pow_zero, one_nsmul] using
        (pointClass_eq (hp := ht 0 hi) (hq := Solidus416Math.Edwards.basepoint_onCurve)).mpr first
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
      let S := if m.testBit t then P else Solidus416Math.Edwards.neg P
      have hS : OnCurve S := by
        unfold S
        split
        · exact hP
        · exact Solidus416Math.Edwards.neg_onCurve hP
      have eS : pointClass S hS = (signValue (m.testBit t) * 2^(84*c+14*t)) • B := by
        rw [mul_zsmul]
        cases bit : m.testBit t
        · have eq : S = Solidus416Math.Edwards.neg P := by simp [S, bit]
          rw [pointClass_eq_of_eq eq hS (Solidus416Math.Edwards.neg_onCurve hP), pointClass_neg hP, eP]
          change _ = (-1 : Int) • _
          rw [neg_one_zsmul]
        · have eq : S = P := by simp [S, bit]
          rw [pointClass_eq_of_eq eq hS hP, eP]
          change _ = (1 : Int) • _
          rw [one_zsmul]
      refine ⟨Solidus416Math.Edwards.add_complete h hS, ?_⟩
      change pointClass (Solidus416Math.Edwards.add _ _) (Solidus416Math.Edwards.add_complete h hS) = _
      rw [pointClass_add h hS, e, eS, ← add_zsmul, Finset.sum_range_succ, _root_.add_assoc]
  refine ⟨table, et, ?_⟩
  intro c hc m hm
  obtain ⟨valid, onCurve, eq⟩ := certificate ⟨c, hc⟩ ⟨m, hm⟩
  have h : OnCurve (combEntry table c m) :=
    ⟨(show (1 : F) ≠ 0 from by decide), onCurve⟩
  obtain ⟨hr, er⟩ := referenceClass c m 5 hc (by decide)
  exact ⟨valid, h, ((pointClass_eq (hp := h) (hq := hr)).mpr eq).trans er⟩

theorem basepoint_odd_spec :
    ∃ table, edwards.basepoint_tables.BASEPOINT_ODD = table ∧
      ∀ i < 64, ValidAffine table[i]! ∧ OnCurve (affineModel table[i]!) ∧
        ProjEq (affineModel table[i]!) (scalarAction (2*i+1) Solidus416Math.Edwards.basepoint) := by
  obtain ⟨table, et, curve, first, step⟩ := odd_certificate
  have ht (i : Nat) (hi : i < 64) : OnCurve (affineModel table[i]!) := by
    exact ⟨(show (1 : Solidus416Math.PrimeP.F) ≠ 0 from by decide), (curve ⟨i, hi⟩).2⟩
  have hb := Solidus416Math.Edwards.basepoint_onCurve
  have hd := Solidus416Math.Edwards.double_complete hb
  let B := pointClass Solidus416Math.Edwards.basepoint hb
  refine ⟨table, et, fun i hi => ⟨(curve ⟨i, hi⟩).1, ht i hi, ?_⟩⟩
  rw [← pointClass_eq (hp := ht i hi) (hq := scalarAction_onCurve _ hb), pointClass_scalarAction]
  change pointClass (affineModel table[i]!) (ht i hi) = (2*i+1) • B
  induction i with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add, one_nsmul] using
      (pointClass_eq (hp := ht 0 hi) (hq := hb)).mpr first
  | succ i ih =>
    have h := ht i (by omega)
    have step' : ProjEq (affineModel table[i+1]!)
        (Solidus416Math.Edwards.add (affineModel table[i]!) (Solidus416Math.Edwards.double Solidus416Math.Edwards.basepoint)) := by
      exact step ⟨i, by omega⟩
    rw [(pointClass_eq (hp := ht (i+1) hi) (hq := Solidus416Math.Edwards.add_complete h hd)).mpr step',
      pointClass_add h hd, ih (by omega), pointClass_double hb, ← add_nsmul]
    congr 1

private theorem signed_basepoint_spec (d : I8) (parity : d.val.natAbs % 2 = 1)
    (bound : d.val.natAbs < 128)
    (table : Array Affine 64#usize) (et : edwards.basepoint_tables.BASEPOINT_ODD = table)
    (ht : ∀ i < 64, ValidAffine table[i]! ∧ OnCurve (affineModel table[i]!) ∧
      ProjEq (affineModel table[i]!) (scalarAction (2*i+1) basepoint)) :
    ∃ Q, edwards.signed_basepoint_multiple d = ok Q ∧ ValidAffine Q ∧
      ∃ hQ : OnCurve (affineModel Q), pointClass (affineModel Q) hQ = d.val • baseClass := by
  obtain ⟨idx, ei, ni⟩ := odd_index_spec d bound
  have hi : idx.val < 64 := by omega
  obtain ⟨v, h, model⟩ := ht idx.val hi
  have abs := (pointClass_eq (hp := h) (hq := scalarAction_onCurve _ basepoint_onCurve)).mpr model |>.trans
    (pointClass_scalarAction (2*idx.val+1) basepoint_onCurve)
  rw [show 2*idx.val+1 = d.val.natAbs by omega, ← natCast_zsmul] at abs
  by_cases sign : d < 0#i8
  · obtain ⟨Q, eq, vQ, lQ⟩ := rust_affine_neg table[idx.val]! v
    have hQ : OnCurve (affineModel Q) := lQ ▸ neg_onCurve h
    refine ⟨Q, by simp only [edwards.signed_basepoint_multiple, ei, et, index_ok table idx hi,
      bind_ok, sign, ite_true, eq], vQ, hQ, ?_⟩
    change d.val < 0 at sign
    rw [pointClass_eq_of_eq lQ hQ (neg_onCurve h), pointClass_neg h, abs, ← neg_zsmul,
      show -(d.val.natAbs : Int) = d.val by omega]
  · refine ⟨_, by simp only [edwards.signed_basepoint_multiple, ei, et, index_ok table idx hi,
      bind_ok, sign, ite_false], v, h, ?_⟩
    change ¬ d.val < 0 at sign
    rwa [show (d.val.natAbs : Int) = d.val by omega] at abs

private def doubleScalarSuffix (a b : Array I8 415#usize) (P : EdwardsGroup) (i : Nat) : EdwardsGroup :=
  suffixValue a i • P + suffixValue b i • baseClass

private theorem doubleScalarSuffix_step (a b : Array I8 415#usize) (P : EdwardsGroup)
    (i : Nat) (hi : i < 415) :
    doubleScalarSuffix a b P i = (2 : Int) • doubleScalarSuffix a b P (i+1) +
      a[i]!.val • P + b[i]!.val • baseClass := by
  simp only [doubleScalarSuffix, suffix_step a i hi, suffix_step b i hi, smul_add, mul_zsmul, add_zsmul]
  ac_rfl

private theorem skip_zero_digits (a b : Array I8 415#usize) (G : EdwardsGroup)
    (P : Projective) (hp : OnCurveProjective P) (bit : Usize) (hi : bit.val < 415)
    (acc : projectiveClass P hp = doubleScalarSuffix a b G (bit.val+1)) :
    ∃ j R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0 a b bit P =
      ok (j,R) ∧ j.val ≤ bit.val ∧ (j.val = 0 ∨ a[j.val]! ≠ 0#i8 ∨ b[j.val]! ≠ 0#i8) ∧
      ∃ hR : OnCurveProjective R, projectiveClass R hR = doubleScalarSuffix a b G (j.val+1) := by
  by_cases hz : bit = 0#usize
  · subst bit
    exact ⟨_, P, loop_last (by rfl), le_rfl, Or.inl rfl, hp, acc⟩
  · have nz := bne_iff_ne.mpr hz
    have positive : 0 < bit.val := Nat.pos_of_ne_zero (fun e => hz (UScalar.eq_of_val_eq e))
    by_cases za : a[bit.val]! = 0#i8
    · by_cases zb : b[bit.val]! = 0#i8
      · let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
        have jv : j.val = bit.val-1 := rfl
        have ej : bit - 1#usize = ok j := sub_ok _ _ positive
        obtain ⟨D, eD, hD, lD⟩ := projective_double_class P hp
        have s : projectiveClass D hD = doubleScalarSuffix a b G (j.val+1) := by
          rw [lD, acc, show j.val+1 = bit.val by omega, doubleScalarSuffix_step a b G bit.val hi,
            za, zb, show (0#i8).val = 0 from rfl]
          simp only [zero_zsmul, add_zero]
        obtain ⟨k, R, eR, hle, hd, hR, lR⟩ := skip_zero_digits a b G D hD j (by omega) s
        refine ⟨k, R, ?_, by omega, hd, hR, lR⟩
        unfold edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0 at eR ⊢
        apply loop_next (y := (j,D)) _ eR
        simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0.body,
          nz, ite_true, index_ok a bit hi, index_ok b bit hi, bind_ok, za, zb, eD, ej]
      · refine ⟨bit, P, ?_, le_rfl, Or.inr (Or.inr zb), hp, acc⟩
        unfold edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0
        apply loop_last
        simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0.body,
          nz, ite_true, index_ok a bit hi, index_ok b bit hi, bind_ok, za, zb, ite_false]
    · refine ⟨bit, P, ?_, le_rfl, Or.inr (Or.inl za), hp, acc⟩
      unfold edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0
      apply loop_last
      simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0.body,
        nz, ite_true, index_ok a bit hi, bind_ok, za, ite_false]
termination_by bit.val
decreasing_by change bit.val-1 < bit.val; omega

private theorem double_scalar_loop (P : Point) (hp : OnCurveRust P)
    (a b : Array I8 415#usize) (aBound : ∀ i < 415, digitBound 5 a[i]!)
    (bBound : ∀ i < 415, digitBound 8 b[i]!)
    (aOdd : Array Point 8#usize) (aSpec : OddTable P hp aOdd 8)
    (bOdd : Array Affine 64#usize) (ebOdd : edwards.basepoint_tables.BASEPOINT_ODD = bOdd)
    (bSpec : ∀ i < 64, ValidAffine bOdd[i]! ∧ OnCurve (affineModel bOdd[i]!) ∧
      ProjEq (affineModel bOdd[i]!) (scalarAction (2*i+1) basepoint))
    (A : Point) (hA : OnCurveRust A) (bit : Usize) (hBit : bit.val < 415)
    (hd : bit.val = 0 ∨ a[bit.val]! ≠ 0#i8 ∨ b[bit.val]! ≠ 0#i8)
    (acc : rustClass A hA = (2 : Int) • doubleScalarSuffix a b (rustClass P hp) (bit.val+1)) :
    ∃ R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0 a b aOdd A bit = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (2 : Int) • doubleScalarSuffix a b (rustClass P hp) 1 := by
  by_cases zero : bit = 0#usize
  · subst bit
    exact ⟨A, loop_last (by rfl), hA, acc⟩
  · let u := a[bit.val]!
    let v := b[bit.val]!
    have nz : bit.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨Q, eQ, hQ, lQ⟩ : ∃ Q,
        (if v != 0#i8 then do
          let T ← (if u != 0#i8 then edwards.EdwardsPoint.add_signed A aOdd.to_slice u else ok A)
          let S ← edwards.signed_basepoint_multiple v
          edwards.EdwardsPoint.add_niels_to_projective T S
        else edwards.EdwardsPoint.add_signed_to_projective A aOdd.to_slice u) = ok Q ∧
        ∃ hQ : OnCurveProjective Q,
          projectiveClass Q hQ = doubleScalarSuffix a b (rustClass P hp) bit.val := by
      by_cases vz : v = 0#i8
      · have uz : u ≠ 0#i8 := (hd.resolve_left nz).resolve_right (fun h => h vz)
        obtain ⟨parity, bound⟩ := (aBound _ hBit).resolve_left (fun e => uz (IScalar.eq_of_val_eq e))
        change u.val.natAbs < 16 at bound
        obtain ⟨R, eR, hR, lR⟩ := add_signed_to_projective_class A P hA hp aOdd aSpec u
          (by omega) (by change u.val.natAbs / 2 < 8; omega) parity
        refine ⟨R, by simpa only [vz, bne_self_eq_false, Bool.false_eq_true, ite_false] using eR,
          hR, ?_⟩
        rw [lR, acc, doubleScalarSuffix_step a b _ _ hBit, ← show v = b[bit.val]! from rfl, vz,
          show (0#i8).val = 0 from rfl, zero_zsmul, add_zero]
      · obtain ⟨parity, bound⟩ := (bBound _ hBit).resolve_left (fun e => vz (IScalar.eq_of_val_eq e))
        obtain ⟨T, eT, hT, lT⟩ := signed_or_zero A P hA hp aOdd aSpec u (aBound _ hBit) (by decide)
        obtain ⟨S, eS, vS, hS, lS⟩ := signed_basepoint_spec v parity bound bOdd ebOdd bSpec
        obtain ⟨R, _, eR, hR, lR⟩ := rust_edwards_add_niels T S hT vS hS
        exact ⟨project R, by simp only [ite_eq_left (bne_iff_ne.mpr vz), eT, eS, eR, bind_ok],
          project_onCurve R hR, by
            change rustClass R hR = _
            rw [lR, lT, lS, acc, doubleScalarSuffix_step a b _ _ hBit]⟩
    let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have jv : j.val = bit.val-1 := rfl
    have ej : bit - 1#usize = ok j := sub_ok _ _ (Nat.pos_of_ne_zero nz)
    have step : projectiveClass Q hQ = doubleScalarSuffix a b (rustClass P hp) (j.val+1) := by
      rwa [show j.val+1 = bit.val by omega]
    obtain ⟨k, C, eC, hk, digits, hC, lC⟩ := skip_zero_digits a b (rustClass P hp) Q hQ j (by omega) step
    obtain ⟨D, eD, hD, lD⟩ := projective_double_to_extended_class C hC
    obtain ⟨R, eR, hR, lR⟩ := double_scalar_loop P hp a b aBound bBound aOdd aSpec bOdd ebOdd bSpec
      D hD k (by omega) digits (lD.trans (by rw [lC]))
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0 at eR ⊢
    apply loop_next (y := (D,k)) _ eR
    simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0.body,
      ite_eq_left (bne_iff_ne.mpr zero), index_ok a bit hBit, index_ok b bit hBit, bind_ok, lift]
    let finish (out : Result edwards.ProjectivePoint) := do
      let Q' ← out
      let j' ← bit - 1#usize
      let (k', C') ← edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0_loop0 a b j' Q'
      let D' ← edwards.ProjectivePoint.double_to_extended C'
      ok (cont (D', k') : ControlFlow (Point × Usize) Point)
    refine (congrArg finish eQ).trans ?_
    simp only [finish, ej, eC, eD, bind_tc_ok]
termination_by bit.val
decreasing_by omega

theorem rust_edwards_vartime_double_scalar_mul_basepoint_spec
    (a : scalar.Scalar) (P : Point) (b : scalar.Scalar) (hp : OnCurveRust P)
    (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R)
        (Solidus416Math.Edwards.add (scalarAction (ScalarProofs.toNatRust a) (toModelPoint P))
          (scalarAction (ScalarProofs.toNatRust b) basepoint)) := by
  obtain ⟨ad,al,ea,hal,na,va,za,la⟩ := wnaf_spec a ha 5#usize (by decide) (by decide)
  obtain ⟨bd,bl,eb,hbl,nb,vb,zb,lb⟩ := wnaf_spec b hb 8#usize (by decide) (by decide)
  obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
  let len := core.cmp.impls.OrdUsize.max al bl
  have nlen : len.val = max al.val bl.val := core.cmp.impls.OrdUsize.max_val ..
  have hlen : len.val ≤ 415 := nlen ▸ max_le hal hbl
  have zea := suffix_zero ad len.val al.val (nlen ▸ Nat.le_max_left al.val bl.val) za
  have zeb := suffix_zero bd len.val bl.val (nlen ▸ Nat.le_max_right al.val bl.val) zb
  have clsI : rustClass I hI = 0 := (pointClass_eq_of_eq lI hI.2 _).trans pointClass_identity
  suffices run : ∃ R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = doubleScalarSuffix ad bd (rustClass P hp) 0 by
    obtain ⟨R, eR, hR, lR⟩ := run
    refine ⟨R, eR, hR, (pointClass_eq (hp := hR.2) (hq := Solidus416Math.Edwards.add_complete
      (scalarAction_onCurve _ hp.2) (scalarAction_onCurve _ basepoint_onCurve))).mp ?_⟩
    rw [pointClass_add (scalarAction_onCurve _ hp.2) (scalarAction_onCurve _ basepoint_onCurve),
      pointClass_scalarAction _ hp.2, pointClass_scalarAction _ basepoint_onCurve]
    simpa only [doubleScalarSuffix, suffix_at_zero, na, nb, natCast_zsmul] using lR
  by_cases zero : len = 0#usize
  · refine ⟨I, ?_, hI, ?_⟩
    · simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint, ea, bind_ok]
      change (do let q ← edwards.wnaf b 8#usize; _) = _
      rw [eb, bind_tc_ok]
      simp only [lift, bind_ok]
      change (if len = 0#usize then _ else _) = _
      rw [ite_eq_left zero]
      exact eI
    · rw [zero] at zea zeb
      simp only [show (0#usize).val = 0 from rfl] at zea zeb
      simp only [doubleScalarSuffix, clsI, zea, zeb, zero_zsmul, zero_add]
  · have pos : 0 < len.val := Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))
    let j := Usize.ofNatCore (len.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) len.bv.isLt)
    have jv : j.val = len.val-1 := rfl
    have je : j.val+1 = len.val := by omega
    have jb : j.val < 415 := by omega
    have ej : len - 1#usize = ok j := sub_ok _ _ pos
    have leading : ad[j.val]! ≠ 0#i8 ∨ bd[j.val]! ≠ 0#i8 := by
      by_cases h : bl.val ≤ al.val
      · left
        rw [nlen, max_eq_left h] at pos
        have eq : j.val = al.val-1 := by rw [jv, nlen, max_eq_left h]
        intro z
        have hh := la pos
        rw [← eq, z] at hh
        exact (by decide : ¬ 0 < (0#i8).val) hh
      · right
        have g : al.val ≤ bl.val := by omega
        rw [nlen, max_eq_right g] at pos
        have eq : j.val = bl.val-1 := by rw [jv, nlen, max_eq_right g]
        intro z
        have hh := lb pos
        rw [← eq, z] at hh
        exact (by decide : ¬ 0 < (0#i8).val) hh
    obtain ⟨ao,eo,ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
    obtain ⟨bo,ebo,hbo⟩ := basepoint_odd_spec
    obtain ⟨A, eA, hA, lA⟩ := double_scalar_loop P hp ad bd va vb ao ho bo ebo hbo I hI j jb
      (Or.inr leading) (by rw [je, doubleScalarSuffix, zea, zeb, clsI, zero_zsmul, zero_zsmul, zero_add, smul_zero])
    obtain ⟨T, eT, hT, lT⟩ := signed_or_zero A P hA hp ao ho ad[0]! (va 0 (by decide)) (by decide)
    obtain ⟨R, eR, hR, lR⟩ : ∃ R,
        (if bd[0]! != 0#i8 then do
          let Q ← edwards.signed_basepoint_multiple bd[0]!
          edwards.EdwardsPoint.add_niels T Q
        else ok T) = ok R ∧
        ∃ hR : OnCurveRust R, rustClass R hR = rustClass T hT + bd[0]!.val • baseClass := by
      by_cases z : bd[0]! = 0#i8
      · exact ⟨T, by simp [z], hT, by simp only [z, show (0#i8).val = 0 from rfl, zero_zsmul, add_zero]⟩
      · obtain ⟨parity,bound⟩ := (vb 0 (by decide)).resolve_left (fun e => z (IScalar.eq_of_val_eq e))
        obtain ⟨Q,eQ,vQ,hQ,lQ⟩ := signed_basepoint_spec bd[0]! parity bound bo ebo hbo
        obtain ⟨R,eR,_,hR,lR⟩ := rust_edwards_add_niels T Q hT vQ hQ
        exact ⟨R, by simp only [ite_eq_left (bne_iff_ne.mpr z), eQ, eR, bind_ok],
          hR, lR.trans (by rw [lQ])⟩
    refine ⟨R, ?_, hR, by rw [lR, lT, lA, doubleScalarSuffix_step ad bd _ 0 (by decide)]⟩
    simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint, ea, bind_ok]
    change (do let q ← edwards.wnaf b 8#usize; _) = _
    rw [eb, bind_tc_ok]
    simp only [lift, bind_ok]
    change (if len = 0#usize then _ else _) = _
    simp only [zero, ite_false, eo, eI, index_ok ad 0#usize (by decide),
      index_ok bd 0#usize (by decide), bind_ok, show (0#usize).val = 0 from rfl]
    change (do
      let k ← len - 1#usize
      let B ← edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop0 ad bd ao I k
      let U ← (if ad[0]! != 0#i8 then edwards.EdwardsPoint.add_signed B ao.to_slice ad[0]! else ok B)
      if bd[0]! != 0#i8 then do
        let Q ← edwards.signed_basepoint_multiple bd[0]!
        edwards.EdwardsPoint.add_niels U Q
      else ok U) = _
    rw [ej, bind_tc_ok, eA, bind_tc_ok, eT, bind_tc_ok]
    exact eR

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

def bitByte (b : Bool) : U8 := UScalar.cast_fromBool .U8 b

theorem bitByte_binary (b : Bool) : bitByte b = 0#u8 ∨ bitByte b = 1#u8 := by
  cases b <;> decide

private theorem choice_from_bit (s : U8) (h : s = 0#u8 ∨ s = 1#u8) :
    subtle.Choice.Insts.CoreConvertFromU8.from s = ok s := by
  rcases h with rfl | rfl <;> rfl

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

theorem read_comb_bit (bytes : Array U8 52#usize) (bit : Usize) (h : bit.val < 416) :
    (do
      let index ← bit >>> 3#i32
      let a ← Array.index_usize bytes index
      let x ← a >>> (bit &&& 7#usize)
      ok (x &&& 1#u8)) = ok (bitByte (byteBit bytes bit.val)) := by
  obtain ⟨index, eIndex, nIndex, _⟩ := ScalarProofs.spec_exists
    (Usize.ShiftRight_IScalar_spec bit 3#i32 (by decide) (by
      have h := System.Platform.le_numBits
      change 3 < (System.Platform.numBits : Int)
      omega))
  have ni : index.val = bit.val / 8 := nIndex.trans (Nat.shiftRight_eq_div_pow ..)
  let shift := bit &&& 7#usize
  have ns : shift.val = bit.val % 8 := Nat.and_two_pow_sub_one_eq_mod bit.val 3
  have ii : index.val < 52 := by omega
  obtain ⟨x, ex, lx, _⟩ := ScalarProofs.spec_exists
    (U8.ShiftRight_spec bytes[index.val]! shift (by omega))
  simp only [eIndex, index_ok bytes index ii, bind_ok]
  change (do let x ← bytes[index.val]! >>> shift; ok (x &&& 1#u8)) = _
  rw [ex, bind_tc_ok]
  congr 1
  rw [byteBit, Nat.testBit_eq_decide_div_mod_eq, ← ni, ← ns, ← Array.getElem!_Nat_eq]
  apply bitByte_and
  rw [Nat.and_one_is_mod, lx, Nat.shiftRight_eq_div_pow]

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
    add_comm (signValue top * (2 : Int)^(84*c+70))]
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
    (digit : U8) (hd : digit.val = toothPrefix bytes comb.val row.val tooth.val) :
    ∃ out, edwards.EdwardsPoint.mul_base_loop0_loop0_loop0 ⟨bytes⟩ row comb
      (bitByte (!combTop bytes comb.val row.val)) digit tooth = ok out ∧
      out.val = toothPrefix bytes comb.val row.val 5 := by
  by_cases h : tooth.val < 5
  · let base := Usize.ofNat (84*comb.val) (by change _ ≤ 4294967295; omega)
    let rowBase := Usize.ofNat (row.val+84*comb.val) (by change _ ≤ 4294967295; omega)
    let offset := Usize.ofNat (14*tooth.val) (by change _ ≤ 4294967295; omega)
    let j := Usize.ofNat (row.val+84*comb.val+14*tooth.val) (by change _ ≤ 4294967295; omega)
    let bit := Usize.ofNat (row.val+84*comb.val+14*tooth.val+1) (by change _ ≤ 4294967295; omega)
    have eBase : 84#usize * comb = ok base := mul_index _ _ _
    have eRow : row + base = ok rowBase := next_index _ _ _
    have eOffset : 14#usize * tooth = ok offset := mul_index _ _ _
    have eJ : rowBase + offset = ok j := next_index _ _ _
    have eBit : j + 1#usize = ok bit := next_index _ _ _
    have nBit : bit.val = row.val+84*comb.val+14*tooth.val+1 := rfl
    have bi : bit.val < 416 := by omega
    have input := read_comb_bit bytes bit bi
    let b := relativeBit bytes comb.val row.val tooth.val
    have same : bitByte (byteBit bytes bit.val) ^^^ bitByte (!combTop bytes comb.val row.val) =
        bitByte b := by
      change _ = bitByte (relativeBit bytes comb.val row.val tooth.val)
      rw [bitByte_xor, nBit, relativeBit, combBit, ite_eq_left (nBit ▸ bi)]
    obtain ⟨packed, ePacked, lPacked, _⟩ := ScalarProofs.spec_exists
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
    obtain ⟨out, tail, model⟩ := comb_teeth bytes row comb next hr hc (by omega) (digit ||| packed) nextDigit
    refine ⟨out, ?_, model⟩
    unfold edwards.EdwardsPoint.mul_base_loop0_loop0_loop0 at tail ⊢
    apply loop_next (y := (digit ||| packed, next)) _ tail
    simp only [edwards.EdwardsPoint.mul_base_loop0_loop0_loop0.body, show tooth < 5#usize from h,
      ite_true, eBase, eRow, eOffset, eJ, eBit, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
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
    unfold edwards.EdwardsPoint.mul_base_loop0_loop0_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint.mul_base_loop0_loop0_loop0.body, show ¬ tooth < 5#usize from h,
      ite_false]
termination_by 5 - tooth.val
decreasing_by change 5-(tooth.val+1) < 5-tooth.val; omega

private theorem comb_call_step (bytes : Array U8 52#usize) (r : Usize) (hr : r.val < 14)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = table) (ht : CombSpec table)
    (A : Point) (ha : OnCurveRust A) (c : Usize) (hc : c.val < 5) :
    ∃ R j, j.val = c.val+1 ∧ edwards.EdwardsPoint.mul_base_loop0_loop0.body ⟨bytes⟩ r ⟨A⟩ c =
        ok (cont (zeroize.Zeroizing.mk R,j)) ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        (if c = 4#usize ∧ r ≠ 0#usize then (2 : Int) else 1) •
          (rustClass A ha + combColumn bytes c.val r.val • baseClass) := by
  let base := Usize.ofNat (84*c.val) (by change _ ≤ 4294967295; omega)
  let rowBase := Usize.ofNat (r.val+84*c.val) (by change _ ≤ 4294967295; omega)
  let top := Usize.ofNat (r.val+84*c.val+71) (by change _ ≤ 4294967295; omega)
  have eBase : 84#usize * c = ok base := mul_index _ _ _
  have eRow : r + base = ok rowBase := next_index _ _ _
  have eTop : rowBase + 71#usize = ok top := next_index _ _ _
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
      exact read_comb_bit bytes top h
    · rw [ite_eq_right (show ¬ top < 416#usize from h), ite_eq_right h]
      have eq : (top = 420#usize) ↔ top.val = 420 :=
        ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
      simp only [eq, bitByte]
  obtain ⟨digit, ed, nd⟩ := comb_teeth bytes r c 0#usize hr hc (by decide) 0#u8 (by simp [toothPrefix])
  have bd : digit.val < 32 := nd ▸ toothPrefix_bound _ _ _ _
  let Q := (table[c.val]!)[digit.val]!
  obtain ⟨vQ, hQ, lQ⟩ := ht c.val hc digit.val bd
  change ValidAffine Q at vQ
  change OnCurve (affineModel Q) at hQ
  change pointClass (affineModel Q) hQ = _ at lQ
  have select := rust_affine_select_spec table[c.val]! digit bd (fun i h => (ht c.val hc i h).1)
  obtain ⟨N, eN, vN, lN⟩ := rust_affine_neg Q vQ
  obtain ⟨T, eT, vT, zT, oT⟩ := rust_affine_conditional_select Q N vQ vN sign (bitByte_binary _)
  have lT : affineModel T = if b then affineModel Q else neg (affineModel Q) := by
    cases eb : b
    · rw [ite_eq_right Bool.false_ne_true, oT (congrArg (fun b => bitByte (!b)) eb), lN]
    · rw [ite_eq_left rfl, zT (congrArg (fun b => bitByte (!b)) eb)]
  have hT : OnCurve (affineModel T) := by
    rw [lT]
    split
    · exact hQ
    · exact Solidus416Math.Edwards.neg_onCurve hQ
  obtain ⟨S, eS, eP, hS, lS⟩ := rust_edwards_add_niels A T ha vT hT
  obtain ⟨R, eR, hR, lR⟩ : ∃ R,
      (if c = 4#usize then
        if r != 0#usize then
          (do let P ← edwards.EdwardsPoint.add_niels_to_projective A T
              edwards.ProjectivePoint.double_to_extended P)
        else edwards.EdwardsPoint.add_niels A T
      else edwards.EdwardsPoint.add_niels A T) = ok R ∧
      ∃ hR : OnCurveRust R,
        rustClass R hR = (if c = 4#usize ∧ r ≠ 0#usize then (2 : Int) else 1) • rustClass S hS := by
    by_cases h : c = 4#usize ∧ r ≠ 0#usize
    · obtain ⟨D, eD, hD, lD⟩ := projective_double_to_extended_class (project S) (project_onCurve S hS)
      exact ⟨D, by simp only [h.1, ite_true, ite_eq_left (bne_iff_ne.mpr h.2), eP, bind_ok, eD],
        hD, by rw [ite_eq_left h]; exact lD⟩
    · refine ⟨S, ?_, hS, by rw [ite_eq_right h, one_zsmul]⟩
      by_cases eq : c = 4#usize
      · have zr : r = 0#usize := Classical.byContradiction fun nz => h ⟨eq,nz⟩
        simp only [eq, zr, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false, eS]
      · simp only [eq, ite_false, eS]
  let j := Usize.ofNat (c.val+1) (by change _ ≤ 4294967295; omega)
  have ej : c + 1#usize = ok j := next_index _ _ _
  refine ⟨R, j, rfl, ?_, hR, ?_⟩
  · simp only [edwards.EdwardsPoint.mul_base_loop0_loop0.body, show c < 5#usize from hc, ite_true,
      eBase, eRow, eTop, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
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
      (edwards.EdwardsPoint.mul_base_loop0_loop0_loop0 ⟨bytes⟩ r c sign 0#u8 0#usize) _ = _
    rw [show edwards.EdwardsPoint.mul_base_loop0_loop0_loop0 ⟨bytes⟩ r c sign 0#u8 0#usize =
      ok digit from ed, bind_ok]
    simp +zetaHave only [et, index_ok table c hc, bind_ok, select,
      subtle.ConditionallySelectable.conditional_assign.default, ej]
    change (do
      let N' ← edwards.AffineNiels.Insts.CoreOpsArithNegAffineNiels.neg Q
      let sign' ← subtle.Choice.Insts.CoreConvertFromU8.from sign
      let T' ← edwards.AffineNiels.Insts.SubtleConditionallySelectable.conditional_select Q N' sign'
      let R' ← (if c = 4#usize then
        if r != 0#usize then do
          let P ← edwards.EdwardsPoint.add_niels_to_projective A T'
          edwards.ProjectivePoint.double_to_extended P
        else edwards.EdwardsPoint.add_niels A T'
      else edwards.EdwardsPoint.add_niels A T')
      ok (cont (zeroize.Zeroizing.mk R', j))) = _
    rw [eN, bind_tc_ok, eChoice, bind_tc_ok, eT, bind_tc_ok, eR, bind_tc_ok]
  · rw [lR, lS]
    have term : pointClass (affineModel T) hT =
        signValue b • (combWeight c.val digit.val •
          pointClass Solidus416Math.Edwards.basepoint Solidus416Math.Edwards.basepoint_onCurve) := by
      cases eb : b
      · have eq : affineModel T = Solidus416Math.Edwards.neg (affineModel Q) := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT (Solidus416Math.Edwards.neg_onCurve hQ), pointClass_neg hQ, lQ]
        change _ = (-1 : Int) • _
        rw [neg_one_zsmul]
      · have eq : affineModel T = affineModel Q := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT hQ, lQ]
        change _ = (1 : Int) • _
        rw [one_zsmul]
    rw [term, combColumn, mul_zsmul, ← nd]

private theorem comb_columns (bytes : Array U8 52#usize)
    (r : Usize) (hr : r.val < 14)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = table)
    (ht : CombSpec table) (A : Point) (ha : OnCurveRust A) (c : Usize) (hc : c.val < 5) :
    ∃ R, edwards.EdwardsPoint.mul_base_loop0_loop0 ⟨bytes⟩ ⟨A⟩ r c = ok ⟨R⟩ ∧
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
    · unfold edwards.EdwardsPoint.mul_base_loop0_loop0
      apply loop_next (y := (zeroize.Zeroizing.mk S,j)) eS
      apply loop_last
      simp only [edwards.EdwardsPoint.mul_base_loop0_loop0.body, outside, ite_false]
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
    · unfold edwards.EdwardsPoint.mul_base_loop0_loop0 at eR ⊢
      exact loop_next (x := (zeroize.Zeroizing.mk A,c)) (y := (zeroize.Zeroizing.mk S,j)) eS eR
    · rw [lR, lS, ite_eq_right (fun h : c = 4#usize ∧ r ≠ 0#usize => done h.1), one_zsmul,
        parts, Finset.sum_insert fresh, add_zsmul, add_assoc]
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
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [show i-r = i-(r+1)+1 by omega, pow_succ]
  ac_rfl

private theorem comb_rows (bytes : Array U8 52#usize)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = table)
    (ht : CombSpec table) (A : Point) (ha : OnCurveRust A) (row : Usize) (hr : row.val ≤ 14)
    (hA : rustClass A ha = (if row = 0#usize then (1 : Int) else 2) •
      (combPrefix bytes row.val • baseClass)) :
    ∃ R, edwards.EdwardsPoint.mul_base_loop0 ⟨bytes⟩ ⟨A⟩ row = ok ⟨R⟩ ∧
      ∃ hR : OnCurveRust R, rustClass R hR = combPrefix bytes 0 • baseClass := by
  by_cases h : row = 0#usize
  · subst row
    refine ⟨A, ?_, ha, by simpa only [ite_true, one_zsmul, show (0#usize).val = 0 from rfl] using hA⟩
    unfold edwards.EdwardsPoint.mul_base_loop0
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
    unfold edwards.EdwardsPoint.mul_base_loop0 at eR ⊢
    apply loop_next (y := (zeroize.Zeroizing.mk C,r)) _ eR
    simp only [edwards.EdwardsPoint.mul_base_loop0.body, ite_eq_left (bne_iff_ne.mpr h), er, eC, bind_ok]
termination_by row.val
decreasing_by change row.val-1 < row.val; omega

theorem rust_edwards_mul_base_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.mul_base s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) Solidus416Math.Edwards.basepoint) := by
  obtain ⟨bytes, ebytes, nbytes⟩ := rust_scalar_to_bytes_spec s hs
  obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
  obtain ⟨table, et, ht⟩ := basepoint_comb_spec
  let B := pointClass Solidus416Math.Edwards.basepoint Solidus416Math.Edwards.basepoint_onCurve
  have hStart : rustClass I hI = (if (14#usize : Usize) = 0#usize then (1 : Int) else 2) • (combPrefix bytes 14 • B) := by
    have empty : (Finset.range 14).filter (14 ≤ ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun _ hi => Nat.not_le_of_gt (Finset.mem_range.mp hi))
    rw [show rustClass I hI = 0 from
      (pointClass_eq_of_eq lI hI.2 Solidus416Math.Edwards.identity_onCurve).trans pointClass_identity,
      combPrefix, empty, Finset.sum_empty, zero_zsmul, smul_zero]
  obtain ⟨A, eA, hA, lA⟩ := comb_rows bytes table et ht I hI 14#usize (by decide) hStart
  obtain ⟨G, eG, hG, lG⟩ := rust_affine_generator_spec
  obtain ⟨J, eJ, hJ, lJ⟩ := rust_affine_identity_spec
  obtain ⟨N, eN, hN, lN⟩ := rust_affine_neg G hG
  let b := byteBit bytes 0
  let c := bitByte (!b)
  have low : bytes[0]! &&& 1#u8 = bitByte b := by
    unfold b byteBit
    simp only [Nat.zero_div, Nat.zero_mod, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one,
      Array.getElem!_Nat_eq]
    exact bitByte_and _ _ (Nat.and_one_is_mod _)
  obtain ⟨T, eT, vT, zT, oT⟩ := rust_affine_conditional_select J N hJ hN c (bitByte_binary _)
  have lT : affineModel T = if b then identity else neg basepoint := by
    cases eb : b
    · have ce : c = 1#u8 := congrArg (fun b => bitByte (!b)) eb
      rw [ite_eq_right Bool.false_ne_true, oT ce, lN, lG]
    · have ce : c = 0#u8 := congrArg (fun b => bitByte (!b)) eb
      rw [ite_eq_left rfl, zT ce, lJ]
  have hT : OnCurve (affineModel T) := by
    rw [lT]
    split
    · exact Solidus416Math.Edwards.identity_onCurve
    · exact Solidus416Math.Edwards.neg_onCurve Solidus416Math.Edwards.basepoint_onCurve
  obtain ⟨R, eR, _, hR, lR⟩ := rust_edwards_add_niels A T hA vT hT
  refine ⟨R, ?_, hR, ?_⟩
  · have choice : subtle.Choice.Insts.CoreConvertFromU8.from c = ok c :=
      choice_from_bit c (bitByte_binary _)
    have parity : (bytes[(0#usize).val]! &&& 1#u8) ^^^ 1#u8 = c := by
      change (bytes[0]! &&& 1#u8) ^^^ 1#u8 = c
      rw [low, bitByte_not]
    simp only [edwards.EdwardsPoint.mul_base, ebytes, zeroize.Zeroizing.new,
      eI, eA, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, index_ok bytes 0#usize (by decide),
      eJ, eG, eN, bind_ok, lift, parity, choice, eT, eR]
  · apply (pointClass_eq (hp := hR.2) (hq := scalarAction_onCurve _ Solidus416Math.Edwards.basepoint_onCurve)).mp
    rw [pointClass_scalarAction]
    change rustClass R hR = (ScalarProofs.toNatRust s) • B
    have classT : pointClass (affineModel T) hT = ((b.toNat : Int)-1) • B := by
      cases eb : b
      · have eq : affineModel T = Solidus416Math.Edwards.neg Solidus416Math.Edwards.basepoint := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT (Solidus416Math.Edwards.neg_onCurve Solidus416Math.Edwards.basepoint_onCurve),
          pointClass_neg Solidus416Math.Edwards.basepoint_onCurve]
        change -B = (-1 : Int) • B
        rw [neg_one_zsmul]
      · have eq : affineModel T = Solidus416Math.Edwards.identity := by simp [lT, eb]
        rw [pointClass_eq_of_eq eq hT Solidus416Math.Edwards.identity_onCurve, pointClass_identity]
        change 0 = (0 : Int) • B
        rw [zero_zsmul]
    have digits (n : Nat) : readDigits 256 (fun i => bytes.val[i]!.val) n =
        ScalarCompleteProofs.digits 256 (fun i => bytes.val[i]!.val) n := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [readDigits, ScalarCompleteProofs.digits, ih]
    rw [lR, classT, lA, combPrefix, show (Finset.range 14).filter (0 ≤ ·) = Finset.range 14 by simp]
    simp only [Nat.sub_zero]
    have value : readDigits 256 (fun i => bytes.val[i]!.val) 52 = ScalarProofs.toNatRust s :=
      (digits 52).trans nbytes
    rw [comb_row_value, value]
    change ((ScalarProofs.toNatRust s : Int) + 1 - (b.toNat : Int)) • B + _ = _
    rw [← add_zsmul, ← natCast_zsmul]
    congr 1
    ring

end Solidus416Core.EdwardsBaseProofs
