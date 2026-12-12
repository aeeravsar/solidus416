import Solidus416IfmaCore.EdwardsBatchProofs

/-! Refinement of the fixed-base comb against the certified Edwards416 table. -/

open Aeneas Aeneas.Std Result ControlFlow
open solidus416_ifma solidus416_ifma.portable
open scoped BigOperators
open Solidus416Core.FieldProofs (ValidRust toField index_ok update_ok next_index mul_index add_ok sub_ok
  loop_next loop_last read_set)
open Solidus416Core.EdwardsCoreProofs (EdwardsGroup pointClass pointClass_eq pointClass_eq_of_eq
  pointClass_add pointClass_double pointClass_identity pointClass_scalarAction pointClass_neg
  byteBit readDigits byte_bits_value block_sum)
open Solidus416Core.EdwardsBaseProofs (affineModel ValidAffine combWeight baseClass signValue
  combTop combColumn combRow combPrefix comb_prefix_step comb_row_value toothPrefix toothPrefix_bound
  bitByte bitByte_binary bitByte_not bitByte_and read_comb_bit)
open Solidus416Math.Edwards (Coords OnCurve ProjEq scalarAction scalarAction_onCurve
  add_complete double_complete identity_onCurve basepoint_onCurve)
open Solidus416IfmaCore.EdwardsProofs
open Solidus416IfmaCore.FieldLaneProofs (zero_valid scalar_one)
open Solidus416IfmaCore.FieldCodecProofs (select_limbs)

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

namespace Solidus416IfmaCore.EdwardsCombProofs

private def transferRow (row : Array basepoint_table.AffineNiels 32#usize) :
    Array solidus416.edwards.AffineNiels 32#usize :=
  Array.from (row.val.map toScalarAffine) (by simp)

private def transferTable (table : Array (Array basepoint_table.AffineNiels 32#usize) 5#usize) :
    Array (Array solidus416.edwards.AffineNiels 32#usize) 5#usize :=
  Array.from (table.val.map transferRow) (by simp)

private theorem map_read {T U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (a : Array T n) (f : T → U) (i : Nat) (hi : i < n.val) :
    (Array.from (a.val.map f) (by simp : (a.val.map f).length = n.val))[i]! = f a[i]! := by
  have ha : i < a.val.length := by simpa
  simp only [Array.getElem!_Nat_eq, Array.from_val, List.getElem!_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some, Option.getD_some]

private theorem transfer_read (table : Array (Array basepoint_table.AffineNiels 32#usize) 5#usize)
    (c m : Nat) (hc : c < 5) (hm : m < 32) :
    ((transferTable table)[c]!)[m]! = toScalarAffine (table[c]!)[m]! := by
  rw [transferTable, map_read table transferRow c hc, transferRow,
    map_read table[c]! toScalarAffine m hm]

private theorem table_matches :
    solidus416.edwards.basepoint_tables.BASEPOINT_COMB =
      transferTable basepoint_table.BASEPOINT_COMB := by
  simp only [solidus416.edwards.basepoint_tables.BASEPOINT_COMB.eq_def,
    basepoint_table.BASEPOINT_COMB.eq_def]
  rfl

theorem basepoint_comb (c m : Nat) (hc : c < 5) (hm : m < 32) :
    let entry := toScalarAffine (basepoint_table.BASEPOINT_COMB[c]!)[m]!
    ValidAffine entry ∧ ∃ h : OnCurve (affineModel entry),
      pointClass (affineModel entry) h =
        combWeight c m • Solidus416Core.EdwardsBaseProofs.baseClass := by
  obtain ⟨table, et, h⟩ := Solidus416Core.EdwardsBaseProofs.basepoint_comb_spec
  have hcm := h c hc m hm
  rw [et.symm.trans table_matches] at hcm
  simpa only [Solidus416Core.EdwardsBaseProofs.combEntry, Solidus416Core.EdwardsBaseProofs.baseClass,
    transfer_read _ c m hc hm] using hcm

private abbrev Affine := basepoint_table.AffineNiels
private abbrev validAffine (q : Affine) := ValidAffine (toScalarAffine q)
private abbrev affinePoint (q : Affine) := affineModel (toScalarAffine q)

private theorem base_table_valid (c : Nat) (hc : c < 5) :
    ∀ m < 32, validAffine (basepoint_table.BASEPOINT_COMB[c]!)[m]! :=
  fun m hm => (basepoint_comb c m hc hm).1

private theorem zero_field : toField field.ZERO = 0 := by
  simpa only [field.ZERO.eq_def, _root_.solidus416.field.FieldElement.ZERO.eq_def] using
    Solidus416Core.FieldProofs.rust_zero_field

private theorem affine_identity : validAffine basepoint_table.AffineNiels.IDENTITY ∧
    affinePoint basepoint_table.AffineNiels.IDENTITY = Solidus416Math.Edwards.identity := by
  rw [basepoint_table.AffineNiels.IDENTITY.eq_def]
  refine ⟨⟨zero_valid, scalar_one.1, zero_valid, ?_⟩, ?_⟩
  · simp only [toScalarAffine, zero_field, scalar_one.2, zero_mul, mul_zero]
  · simp only [toScalarAffine, affineModel, zero_field, scalar_one.2,
      Solidus416Math.Edwards.identity]

private theorem affine_generator : validAffine basepoint_table.AffineNiels.GENERATOR ∧
    affinePoint basepoint_table.AffineNiels.GENERATOR = Solidus416Math.Edwards.basepoint := by
  obtain ⟨G, eG, hG, lG⟩ := Solidus416Core.EdwardsBaseProofs.rust_affine_generator_spec
  have call : _root_.solidus416.edwards.EdwardsPoint.GENERATOR_NIELS =
      ok (toScalarAffine basepoint_table.AffineNiels.GENERATOR) := by
    simp only [_root_.solidus416.edwards.EdwardsPoint.GENERATOR_NIELS.eq_def,
      _root_.solidus416.edwards.EdwardsPoint.GENERATOR.eq_def,
      Solidus416Core.EdwardsBaseProofs.one_array, bind_ok, basepoint_table.AffineNiels.GENERATOR.eq_def,
      basepoint_table.GENERATOR_X.eq_def, basepoint_table.GENERATOR_Y.eq_def, toScalarAffine]
  have eq := Result.ok_injective (eG.symm.trans call)
  change ValidAffine (toScalarAffine basepoint_table.AffineNiels.GENERATOR) ∧
    affineModel (toScalarAffine basepoint_table.AffineNiels.GENERATOR) = Solidus416Math.Edwards.basepoint
  rw [← eq]
  exact ⟨hG, lG⟩

private theorem affine_select_pair (P Q : Affine) (hp : validAffine P) (hq : validAffine Q)
    (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    basepoint_table.AffineNiels.conditional_select P Q c = ok (if c = 0#u8 then P else Q) := by
  obtain ⟨x,ex,_,x0,x1⟩ := select_limbs P.x Q.x c hp.1 hq.1
  obtain ⟨y,ey,_,y0,y1⟩ := select_limbs P.y Q.y c hp.2.1 hq.2.1
  obtain ⟨k,ek,_,k0,k1⟩ := select_limbs P.k_xy Q.k_xy c hp.2.2.1 hq.2.2.1
  simp only [basepoint_table.AffineNiels.conditional_select,ex,ey,ek,bind_ok]
  rcases hc with h | h
  · simp only [x0 h,y0 h,k0 h,h,ite_true]
  · simp only [x1 h,y1 h,k1 h,h,show ¬ (1#u8 : U8) = 0#u8 by decide,ite_false]

private theorem affine_neg (P : Affine) (hp : validAffine P) :
    ∃ R, basepoint_table.AffineNiels.neg P = ok R ∧ validAffine R ∧
      affinePoint R = Solidus416Math.Edwards.neg (affinePoint P) := by
  obtain ⟨x,ex,hx,lx⟩ := FieldCodecProofs.sub_limbs field.ZERO P.x zero_valid hp.1
  obtain ⟨k,ek,hk,lk⟩ := FieldCodecProofs.sub_limbs field.ZERO P.k_xy zero_valid hp.2.2.1
  have xeq : toField x = -toField P.x := by rw [lx, zero_field]; grobner
  have keq : toField k = -toField P.k_xy := by rw [lk, zero_field]; grobner
  refine ⟨⟨x,P.y,k⟩,by simp only [basepoint_table.AffineNiels.neg,ex,ek,bind_ok],
    ⟨hx,hp.2.1,hk,?_⟩, by simp only [affineModel,toScalarAffine,Solidus416Math.Edwards.neg,xeq]⟩
  have eq : toField P.k_xy = (44875 : Solidus416Math.PrimeP.F) * (toField P.x * toField P.y) := hp.2.2.2
  change toField k = _ * (toField x * toField P.y)
  rw [keq, eq, xeq]
  clear * - P
  grobner

private theorem affine_select_loop (table : Array Affine 32#usize) (digit : U8)
    (hd : digit.val < 32) (hv : ∀ i < 32, validAffine table[i]!)
    (P : Affine) (hp : validAffine P) (i : Usize) (hi : i.val ≤ 32)
    (selected : digit.val < i.val → P = table[digit.val]!) :
    basepoint_table.AffineNiels.select_loop table digit P i = ok table[digit.val]! := by
  by_cases h : i.val < 32
  · let byte := UScalar.cast .U8 i
    have nb : byte.val = i.val := by
      have e := UScalar.cast_inBounds_spec .U8 i (by rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]; omega)
      simpa only [lift, WP.spec_ok, byte] using e
    let bit := if digit = byte then 1#u8 else 0#u8
    let Q := table[i.val]!
    have hQ := hv _ h
    let R := if bit = 0#u8 then P else Q
    have vv : validAffine R := by unfold R; split <;> assumption
    have eb := affine_select_pair P Q hp hQ bit (by unfold bit; split <;> simp)
    let j := Usize.ofNatCore (i.val+1) (by
      have bound : i.val+1 ≤ (32#usize).val := by change i.val+1 ≤ 32; omega
      exact Nat.lt_of_le_of_lt bound (32#usize).bv.isLt)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    have selected' : digit.val < j.val → R = table[digit.val]! := by
      intro hh
      by_cases e : digit = byte
      · have eq : digit.val = i.val := (congrArg UScalar.val e).trans nb
        simp only [R, bit, e, ite_true, show ¬ (1#u8 : U8) = 0#u8 by decide, ite_false, Q, nb]
      · have neq : digit.val ≠ i.val := fun v => e (UScalar.eq_of_val_eq (v.trans nb.symm))
        have eq : R = P := by
          simp only [R, bit, e, ite_false, ite_true]
        rw [eq, selected (by omega)]
    have tail := affine_select_loop table digit hd hv R vv j (by omega) selected'
    unfold basepoint_table.AffineNiels.select_loop at tail ⊢
    apply loop_next (y := (R,j)) _ tail
    simp only [basepoint_table.AffineNiels.select_loop.body, show i < 32#usize from h, ite_true,
      lift, bind_ok, solidus416_ifma.U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq,
      index_ok table i h, ej]
    change (do let r ← basepoint_table.AffineNiels.conditional_select P Q bit
               ok (cont (r,j))) = _
    rw [eb, bind_tc_ok]
  · rw [← selected (by omega)]
    unfold basepoint_table.AffineNiels.select_loop
    apply loop_last
    simp only [basepoint_table.AffineNiels.select_loop.body, show ¬ i < 32#usize from h, ite_false]
termination_by 32-i.val
decreasing_by change 32-(i.val+1) < 32-i.val; omega

private theorem affine_select (table : Array Affine 32#usize) (digit : U8)
    (hd : digit.val < 32) (hv : ∀ i < 32, validAffine table[i]!) :
    basepoint_table.AffineNiels.select table digit = ok table[digit.val]! := by
  unfold basepoint_table.AffineNiels.select
  exact affine_select_loop table digit hd hv _ affine_identity.1 0#usize (by decide)
    (fun h => (Nat.not_lt_zero _ h).elim)


private theorem comb_digit (bytes : Array U8 52#usize) (r c : Usize)
    (hr : r.val < 14) (hc : c.val < 5) :
    ∃ digit, edwards.comb_digit bytes r c = ok (digit, bitByte (!combTop bytes c.val r.val)) ∧
      digit.val = toothPrefix bytes c.val r.val 5 ∧ digit.val < 32 := by
  let base := Usize.ofNat (84*c.val) (by change _ ≤ 4294967295; omega)
  let rowBase := Usize.ofNat (r.val+84*c.val) (by change _ ≤ 4294967295; omega)
  let top := Usize.ofNat (r.val+84*c.val+71) (by change _ ≤ 4294967295; omega)
  have eBase : 84#usize * c = ok base := mul_index _ _ _
  have eRow : r + base = ok rowBase := next_index _ _ _
  have eTop : rowBase + 71#usize = ok top := next_index _ _ _
  let b := combTop bytes c.val r.val
  let sign := bitByte (!b)
  let read : Result U8 :=
      if top < 416#usize then (do
        let index ← top >>> 3#i32
        let a ← Array.index_usize bytes index
        let x ← a >>> (top &&& 7#usize)
        ok (x &&& 1#u8))
      else ok (UScalar.cast_fromBool .U8 (top = 420#usize))
  have readTop : read = ok (bitByte b) := by
    have bit : r.val+84*c.val+70+1 = top.val := rfl
    unfold read b combTop Solidus416Core.EdwardsBaseProofs.combBit
    rw [bit]
    by_cases h : top.val < 416
    · rw [ite_eq_left (show top < 416#usize from h), ite_eq_left h]
      exact read_comb_bit bytes top h
    · rw [ite_eq_right (show ¬ top < 416#usize from h), ite_eq_right h]
      have eq : (top = 420#usize) ↔ top.val = 420 :=
        ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
      simp only [eq, bitByte]
  obtain ⟨d, ed, nd⟩ := Solidus416Core.EdwardsBaseProofs.comb_teeth bytes r c 0#usize hr hc
    (by decide) 0#u8 (by simp [toothPrefix])
  have digits : edwards.comb_digit_loop bytes r c sign 0#u8 0#usize = ok d := by
    simpa only [edwards.comb_digit_loop, _root_.solidus416.edwards.EdwardsPoint.mul_base_loop0_loop0_loop0,
      edwards.comb_digit_loop.body, _root_.solidus416.edwards.EdwardsPoint.mul_base_loop0_loop0_loop0.body,
      _root_.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_ok] using ed
  refine ⟨d, ?_, nd, nd ▸ toothPrefix_bound _ _ _ _⟩
  simp only [edwards.comb_digit, eBase, eRow, eTop, lift, bind_ok]
  change Std.bind read _ = _
  rw [readTop, bind_ok, bitByte_not]
  change (do let digit ← edwards.comb_digit_loop bytes r c sign 0#u8 0#usize; ok (digit, sign)) = _
  rw [digits, bind_tc_ok]

abbrev classOf (p : edwards.EdwardsPoint) (h : onPoint p) : EdwardsGroup :=
  pointClass (modelPoint p) h.1

private abbrev generatorClass : EdwardsGroup := baseClass

private theorem affine_signed (P : Affine) (vp : validAffine P) (hp : OnCurve (affinePoint P)) (b : Bool) :
    ∃ N, basepoint_table.AffineNiels.neg P = ok N ∧
      ∃ Q, basepoint_table.AffineNiels.conditional_select P N (bitByte (!b)) = ok Q ∧ validAffine Q ∧
        ∃ hQ : OnCurve (affinePoint Q), pointClass (affinePoint Q) hQ =
          signValue b • pointClass (affinePoint P) hp := by
  obtain ⟨N, eN, vN, lN⟩ := affine_neg P vp
  have call := affine_select_pair P N vp vN (bitByte (!b)) (bitByte_binary _)
  cases b
  · have hn : OnCurve (affinePoint N) := lN.symm ▸ Solidus416Math.Edwards.neg_onCurve hp
    exact ⟨N, eN, N, (by simpa only [show bitByte (!false) = 1#u8 from rfl,
      show ¬ (1#u8 : U8) = 0#u8 by decide, ite_false] using call), vN, hn, by
      change _ = (-1 : Int) • _
      rw [pointClass_eq_of_eq lN hn (Solidus416Math.Edwards.neg_onCurve hp), pointClass_neg hp, neg_one_zsmul]⟩
  · exact ⟨N, eN, P, (by simpa only [show bitByte (!true) = 0#u8 from rfl, ite_true] using call),
      vp, hp, by change _ = (1 : Int) • _; rw [one_zsmul]⟩

private theorem comb_column_step (bytes : Array U8 52#usize) (row c : Usize)
    (hr : row.val < 14) (hc : c.val < 5) (p : edwards.EdwardsPoint) (hp : validPoint p) (onP : onPoint p) :
    ∃ r, ∃ j : Usize, j.val = c.val+1 ∧
      edwards.EdwardsPoint.mul_base_bytes_loop0_loop0.body bytes row p c = ok (cont (r,j)) ∧
      validPoint r ∧ ∃ onR : onPoint r,
        classOf r onR = classOf p onP + combColumn bytes c.val row.val • generatorClass := by
  obtain ⟨m, em, lm, hm⟩ := comb_digit bytes row c hr hc
  let A := (basepoint_table.BASEPOINT_COMB[c.val]!)[m.val]!
  obtain ⟨vA,hA,lA⟩ := basepoint_comb c.val m.val hc hm
  obtain ⟨N,eN,Q,eQ,vQ,hQ,lQ⟩ := affine_signed A vA hA (combTop bytes c.val row.val)
  obtain ⟨r,er,vr,onR,lr⟩ := edwards_add_niels p Q hp onP vQ hQ
  let j := Usize.ofNat (c.val+1) (by change _ ≤ 4294967295; omega)
  have ej : c + 1#usize = ok j := next_index _ _ _
  have sel := affine_select basepoint_table.BASEPOINT_COMB[c.val]! m hm (base_table_valid _ hc)
  refine ⟨r,j,rfl,?_,vr,onR,?_⟩
  · simp only [edwards.EdwardsPoint.mul_base_bytes_loop0_loop0.body, show c < 5#usize from hc, ite_true,
      em, bind_ok]
    change (do
      let table ← Array.index_usize basepoint_table.BASEPOINT_COMB c
      let a ← basepoint_table.AffineNiels.select table m
      let n ← basepoint_table.AffineNiels.neg a
      let s ← subtle.Choice.Insts.CoreConvertFromU8.from (bitByte (!combTop bytes c.val row.val))
      let q ← basepoint_table.AffineNiels.conditional_select a n s
      let r ← edwards.EdwardsPoint.add_niels p q
      let j ← c + 1#usize
      ok (cont (r,j))) = _
    simp only [index_ok basepoint_table.BASEPOINT_COMB c hc, sel,
      _root_.subtle.Choice.Insts.CoreConvertFromU8.from, ej, bind_tc_ok]
    change (do
      let n ← basepoint_table.AffineNiels.neg A
      let q ← basepoint_table.AffineNiels.conditional_select A n (bitByte (!combTop bytes c.val row.val))
      let r ← edwards.EdwardsPoint.add_niels p q
      ok (cont (r,j))) = _
    rw [eN, bind_tc_ok, eQ, bind_tc_ok, er, bind_tc_ok]
  · have add := ((pointClass_eq (hp := onR.1) (hq := add_complete onP.1 hQ)).mpr lr).trans
      (pointClass_add onP.1 hQ)
    change classOf r onR = classOf p onP + pointClass (affinePoint Q) hQ at add
    rw [add, lQ, lA, smul_smul, lm, combColumn]

private theorem comb_columns (bytes : Array U8 52#usize) (row c : Usize)
    (hr : row.val < 14) (hc : c.val ≤ 5) (p : edwards.EdwardsPoint)
    (hp : validPoint p) (onP : onPoint p) :
    ∃ r, edwards.EdwardsPoint.mul_base_bytes_loop0_loop0 bytes p row c = ok r ∧
      validPoint r ∧ ∃ onR : onPoint r,
        classOf r onR = classOf p onP +
          (∑ j ∈ (Finset.range 5).filter (c.val ≤ ·), combColumn bytes j row.val) • generatorClass := by
  by_cases h : c.val < 5
  · obtain ⟨step,j,nj,es,vs,onS,ls⟩ := comb_column_step bytes row c hr h p hp onP
    obtain ⟨r,er,vr,onR,lr⟩ := comb_columns bytes row j hr (by omega) step vs onS
    refine ⟨r, ?_, vr, onR, ?_⟩
    · unfold edwards.EdwardsPoint.mul_base_bytes_loop0_loop0 at er ⊢
      exact loop_next es er
    · have parts : (Finset.range 5).filter (c.val ≤ ·) =
          insert c.val ((Finset.range 5).filter (j.val ≤ ·)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        omega
      have fresh : c.val ∉ (Finset.range 5).filter (j.val ≤ ·) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [lr, ls, parts, Finset.sum_insert fresh, add_zsmul, add_assoc]
  · have empty : (Finset.range 5).filter (c.val ≤ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      have b := Finset.mem_range.mp hi
      omega
    refine ⟨p, ?_, hp, onP, by rw [empty, Finset.sum_empty, zero_zsmul, add_zero]⟩
    unfold edwards.EdwardsPoint.mul_base_bytes_loop0_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint.mul_base_bytes_loop0_loop0.body, show ¬ c < 5#usize from h, ite_false]
termination_by 5-c.val
decreasing_by rw [nj]; omega

private theorem comb_prefix_last (bytes : Array U8 52#usize) : combPrefix bytes 14 = 0 := by
  have empty : (Finset.range 14).filter (14 ≤ ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun _ h => Nat.not_le_of_gt (Finset.mem_range.mp h))
  rw [combPrefix, empty, Finset.sum_empty]

private theorem comb_rows (bytes : Array U8 52#usize) (n : Nat) (row : Usize)
    (en : row.val = n) (hn : n ≤ 14) (p : edwards.EdwardsPoint) (hp : validPoint p)
    (onP : onPoint p)
    (lc : classOf p onP = combPrefix bytes n • generatorClass) :
    ∃ r, edwards.EdwardsPoint.mul_base_bytes_loop0 bytes p row = ok r ∧ validPoint r ∧
      ∃ onR : onPoint r, classOf r onR = combPrefix bytes 0 • generatorClass := by
  induction n generalizing row p with
  | zero =>
    have e : row = 0#usize := UScalar.eq_of_val_eq en
    subst row
    refine ⟨p, ?_, hp, onP, lc⟩
    unfold edwards.EdwardsPoint.mul_base_bytes_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint.mul_base_bytes_loop0.body, bne_self_eq_false, Bool.false_eq_true, ite_false]
  | succ n ih =>
    have nonzero : row ≠ 0#usize := fun h => Nat.noConfusion (en.symm.trans (congrArg UScalar.val h))
    let j := Usize.ofNatCore (row.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) row.bv.isLt)
    have ej : row - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ row.val; omega)
    have jv : j.val = n := by change row.val-1 = n; omega
    obtain ⟨a,ea,va,onA,la⟩ :
        ∃ a, (if j != 13#usize then edwards.EdwardsPoint.double p else ok p) = ok a ∧
          validPoint a ∧ ∃ onA : onPoint a,
            classOf a onA = (2*combPrefix bytes (n+1)) • generatorClass := by
      by_cases top : j = 13#usize
      · have htop : n+1 = 14 := by
          have hv : j.val = 13 := congrArg UScalar.val top
          omega
        refine ⟨p, by simp only [top, bne_self_eq_false, Bool.false_eq_true, ite_false], hp, onP, ?_⟩
        rw [lc, htop, comb_prefix_last, mul_zero]
      · obtain ⟨a,ea,va,onA,la⟩ := edwards_double_complete p hp onP
        refine ⟨a, (ite_eq_left (bne_iff_ne.mpr top)).trans ea, va, onA, ?_⟩
        have h : classOf a onA = (2 : Int) • classOf p onP :=
          by
            change _ = ((2 : Nat) : Int) • _
            rw [natCast_zsmul]
            exact (pointClass_eq_of_eq la onA.1 _).trans (pointClass_double onP.1)
        rw [h, lc, smul_smul]
    obtain ⟨s,es,vs,onS,ls⟩ := comb_columns bytes j 0#usize (by omega) (by decide) a va onA
    have hS : classOf s onS = combPrefix bytes n • generatorClass := by
      rw [ls, la, ← add_zsmul, comb_prefix_step bytes n (by omega), jv]
      rw [show (Finset.range 5).filter ((0#usize).val ≤ ·) = Finset.range 5 by simp]
      rfl
    obtain ⟨r,er,vr,onR,lr⟩ := ih j jv (by omega) s vs onS hS
    refine ⟨r, ?_, vr, onR, lr⟩
    unfold edwards.EdwardsPoint.mul_base_bytes_loop0 at er ⊢
    apply loop_next _ er
    simp only [edwards.EdwardsPoint.mul_base_bytes_loop0.body, ite_eq_left (bne_iff_ne.mpr nonzero),
      ej, bind_ok]
    rw [ea, bind_ok, es, bind_ok]

private theorem identity_model :
    validPoint edwards.EdwardsPoint.IDENTITY ∧
    modelPoint edwards.EdwardsPoint.IDENTITY = Solidus416Math.Edwards.identity ∧ onPoint edwards.EdwardsPoint.IDENTITY := by
  rw [edwards.EdwardsPoint.IDENTITY.eq_def]
  refine ⟨⟨zero_valid, scalar_one.1, scalar_one.1, zero_valid⟩, ?_, ?_⟩
  · simp only [modelPoint, Solidus416Math.Edwards.identity, zero_field, scalar_one.2]
  · refine ⟨?_, ?_⟩
    · change OnCurve ⟨toField field.ZERO, toField field.ONE, toField field.ONE⟩
      simpa only [zero_field, scalar_one.2, Solidus416Math.Edwards.identity] using identity_onCurve
    · simp only [extendedPoint, zero_field, scalar_one.2, zero_mul, mul_zero]

private theorem comb_final_value (bytes : Array U8 52#usize) :
    combPrefix bytes 0 + ((byteBit bytes 0).toNat : Int) - 1 =
      (Solidus416Core.ScalarCompleteProofs.bytesToNat bytes : Int) := by
  have digits (n : Nat) : readDigits 256 (fun i => bytes.val[i]!.val) n =
        Solidus416Core.ScalarCompleteProofs.digits 256 (fun i => bytes.val[i]!.val) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [readDigits, Solidus416Core.ScalarCompleteProofs.digits, ih]
  rw [combPrefix, show (Finset.range 14).filter (0 ≤ ·) = Finset.range 14 by simp]
  simp only [Nat.sub_zero]
  rw [comb_row_value, digits]
  change (_ : Int) = ↑(Solidus416Core.ScalarCompleteProofs.digits 256
    (fun i => bytes.val[i]!.val) 52)
  omega

theorem edwards_mul_base (bytes : Array U8 52#usize) :
    ∃ r, edwards.EdwardsPoint.mul_base_bytes bytes = ok r ∧ validPoint r ∧ onPoint r ∧
      ProjEq (modelPoint r)
        (scalarAction (Solidus416Core.ScalarCompleteProofs.bytesToNat bytes) Solidus416Math.Edwards.basepoint) := by
  let p := edwards.EdwardsPoint.IDENTITY
  have onP : onPoint p := identity_model.2.2
  have lc : classOf p onP = combPrefix bytes 14 • generatorClass := by
    rw [comb_prefix_last, zero_zsmul]
    exact (pointClass_eq_of_eq identity_model.2.1 onP.1 identity_onCurve).trans pointClass_identity
  obtain ⟨a,ea,va,onA,la⟩ := comb_rows bytes 14 14#usize rfl (by decide) p identity_model.1 onP lc
  let b := byteBit bytes 0
  let flag := bitByte (!b)
  have low : bytes[0]! &&& 1#u8 = bitByte b := by
    unfold b byteBit
    simp only [Nat.zero_div, Nat.zero_mod, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one,
      Array.getElem!_Nat_eq]
    exact bitByte_and _ _ (Nat.and_one_is_mod _)
  obtain ⟨n,en,vn,ln⟩ := affine_neg basepoint_table.AffineNiels.GENERATOR affine_generator.1
  let q := if flag = 0#u8 then basepoint_table.AffineNiels.IDENTITY else n
  have eq := affine_select_pair _ _ affine_identity.1 vn flag (bitByte_binary _)
  have vq : validAffine q := by unfold q; split <;> first | exact affine_identity.1 | exact vn
  have lq : affinePoint q = if b then Solidus416Math.Edwards.identity else
      Solidus416Math.Edwards.neg Solidus416Math.Edwards.basepoint := by
    cases h : b
    · have e : flag = 1#u8 := congrArg (fun b => bitByte (!b)) h
      simp only [q, e, show ¬ (1#u8 : U8) = 0#u8 by decide, ite_false, ln, affine_generator.2,
        Bool.false_eq_true]
    · have e : flag = 0#u8 := congrArg (fun b => bitByte (!b)) h
      simp only [q, e, ite_true, affine_identity.2]
  have hq : OnCurve (affinePoint q) := by
    rw [lq]; split
    · exact identity_onCurve
    · exact Solidus416Math.Edwards.neg_onCurve basepoint_onCurve
  obtain ⟨r,er,vr,onR,lr⟩ := edwards_add_niels a q va onA vq hq
  refine ⟨r, ?_, vr, onR, ?_⟩
  · simp only [edwards.EdwardsPoint.mul_base_bytes, bind_ok, en, index_ok bytes 0#usize (by decide),
      show (0#usize).val = 0 from rfl, lift, low, bitByte_not,
      solidus416_ifma.subtle.Choice.Insts.CoreConvertFromU8.from]
    change (do
      let acc ← edwards.EdwardsPoint.mul_base_bytes_loop0 bytes p 14#usize
      let t ← basepoint_table.AffineNiels.conditional_select basepoint_table.AffineNiels.IDENTITY n flag
      edwards.EdwardsPoint.add_niels acc t) = _
    rw [ea, bind_tc_ok, eq, bind_tc_ok]
    exact er
  · have cl : pointClass (affinePoint q) hq = ((b.toNat : Int)-1) • generatorClass := by
      cases h : b
      · have eq : affinePoint q = Solidus416Math.Edwards.neg Solidus416Math.Edwards.basepoint := by
          simp only [lq, h, Bool.false_eq_true, ite_false]
        change _ = (-1 : Int) • _
        rw [pointClass_eq_of_eq eq hq (Solidus416Math.Edwards.neg_onCurve basepoint_onCurve),
          pointClass_neg basepoint_onCurve, neg_one_zsmul]
      · have eq : affinePoint q = Solidus416Math.Edwards.identity := by simp only [lq, h, ite_true]
        change _ = (0 : Int) • _
        rw [pointClass_eq_of_eq eq hq identity_onCurve, pointClass_identity, zero_zsmul]
    apply (pointClass_eq (hp := onR.1) (hq := scalarAction_onCurve _ basepoint_onCurve)).mp
    rw [pointClass_scalarAction]
    have add := ((pointClass_eq (hp := onR.1) (hq := add_complete onA.1 hq)).mpr lr).trans
      (pointClass_add onA.1 hq)
    change classOf r onR = classOf a onA + pointClass (affinePoint q) hq at add
    change classOf r onR = _ • generatorClass
    rw [add, la, cl, ← add_zsmul, ← natCast_zsmul]
    simp only [b, ← add_sub_assoc, comb_final_value]

/-! ### Fixed-base comb across independent packed lanes -/

open Solidus416IfmaCore.EdwardsBatchProofs
open Solidus416IfmaCore.FieldProofs (Valid laneField fe8_select_fields)

private abbrev SignRows := Array U64 8#usize

private theorem comb_digits8 (bytes : ByteRows) (row c : Usize)
    (hr : row.val < 14) (hc : c.val < 5) (d : Array U8 8#usize) (s : SignRows) :
    ∃ out flags, edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0_loop0 bytes
      ⟨d⟩ ⟨s⟩ row c 0#usize = ok (⟨out⟩,⟨flags⟩) ∧
      (∀ l < 8, out[l]!.val = toothPrefix bytes[l]! c.val row.val 5 ∧ out[l]!.val < 32) ∧
      ∀ l < 8, flags[l]! = choiceWord (!combTop bytes[l]! c.val row.val) := by
  classical
  let digit (l : Nat) : U8 := if h : l < 8 then Classical.choose (comb_digit bytes[l]! row c hr hc) else 0#u8
  let sign (l : Nat) := !combTop bytes[l]! c.val row.val
  have spec (l : Nat) (hl : l < 8) := Classical.choose_spec (comb_digit bytes[l]! row c hr hc)
  have call (l : Nat) (hl : l < 8) :
      edwards.comb_digit bytes[l]! row c = ok (digit l, bitByte (sign l)) := by
    simpa only [digit, sign, dite_eq_left hl] using (spec l hl).1
  have word (b : Bool) : core.convert.num.FromU64U8.from (bitByte b) = choiceWord b := by
    cases b <;> rfl
  let body := fun (d,s,i) => edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0_loop0.body bytes row c d s i
  have run (d : Array U8 8#usize) (s : SignRows) (i : Usize) (hi : i.val ≤ 8)
      (pre : ∀ l < i.val, d[l]! = digit l ∧ s[l]! = choiceWord (sign l)) :
      ∃ out flags, loop body (⟨d⟩,⟨s⟩,i) = ok (⟨out⟩,⟨flags⟩) ∧
        ∀ l < 8, out[l]! = digit l ∧ flags[l]! = choiceWord (sign l) := by
    generalize h : 8-i.val = n
    induction n generalizing d s i with
    | zero =>
      refine ⟨d,s,loop_last ?_,fun l hl => pre l (by omega)⟩
      simp only [body, edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0_loop0.body,
        show ¬ i < 8#usize by change ¬ i.val < 8; omega, ite_false]
    | succ n ih =>
      have il : i.val < 8 := by omega
      let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
      have jv : j.val = i.val+1 := rfl
      have ej : i + 1#usize = ok j := next_index _ _ _
      let d' := d.set i (digit i.val)
      let s' := s.set i (choiceWord (sign i.val))
      have next (l : Nat) (hl : l < j.val) : d'[l]! = digit l ∧ s'[l]! = choiceWord (sign l) := by
        by_cases h : i.val = l
        · have hl8 : l < 8 := by omega
          rw [show d' = _ from rfl, show s' = _ from rfl, read_set d i _ l h hl8,
            read_set s i _ l h hl8, h]
          exact ⟨rfl,rfl⟩
        · simp only [d',s', Array.getElem!_Nat_set_ne _ _ _ _ h]
          exact pre l (by omega)
      obtain ⟨out,flags,er,lr⟩ := ih d' s' j (by omega) next (by omega)
      refine ⟨out,flags,loop_next (y := (⟨d'⟩,⟨s'⟩,j)) ?_ er,lr⟩
      simp only [body, edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0_loop0.body,
        show i < 8#usize from il, ite_true,
        index_ok bytes i il,
        call i.val il, bind_ok]
      simp only [solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        lift, bind_ok]
      change (do
        let d' ← Array.update d i (digit i.val)
        let s' ← Array.update s i (core.convert.num.FromU64U8.from (bitByte (sign i.val)))
        let j' ← i + 1#usize
        ok (cont (solidus416_ifma.zeroize.Zeroizing.mk d',solidus416_ifma.zeroize.Zeroizing.mk s',j'))) = _
      simp only [word, update_ok d i _ il, update_ok s i _ il, ej, bind_tc_ok, d', s']
  obtain ⟨out,flags,er,lr⟩ := run d s 0#usize (by decide) (fun l h => (Nat.not_lt_zero l h).elim)
  refine ⟨out,flags,er,fun l hl => ?_,fun l hl => (lr l hl).2⟩
  simp only [(lr l hl).1, digit, dite_eq_left hl]
  exact (spec l hl).2

private def validNiels8 (q : edwards.AffineNiels8) : Prop := Valid q.x ∧ Valid q.y ∧ Valid q.k_xy

private def nielsCoords (q : edwards.AffineNiels8) (l : Nat) : Solidus416Math.PrimeP.F × Solidus416Math.PrimeP.F × Solidus416Math.PrimeP.F :=
  (laneField q.x l, laneField q.y l, laneField q.k_xy l)

private def affineCoords (q : Affine) : Solidus416Math.PrimeP.F × Solidus416Math.PrimeP.F × Solidus416Math.PrimeP.F :=
  (toField q.x, toField q.y, toField q.k_xy)

private theorem niels_identity :
    ∃ q, edwards.AffineNiels8.IDENTITY = ok q ∧ validNiels8 q ∧
      ∀ l < 8, nielsCoords q l = affineCoords basepoint_table.AffineNiels.IDENTITY := by
  obtain ⟨z,ez,vz,lz⟩ := FieldProofs.fe8_zero
  obtain ⟨o,eo,vo,lo⟩ := FieldLaneProofs.fe8_one
  exact ⟨⟨z,o,z⟩, by simp only [edwards.AffineNiels8.IDENTITY.eq_def,ez,eo,bind_ok],
    ⟨vz,vo,vz⟩, fun l hl => by
      simp only [nielsCoords, affineCoords, basepoint_table.AffineNiels.IDENTITY, lz l hl, lo l hl, zero_field, scalar_one.2]⟩

private theorem niels_splat (q : Affine) (hq : validAffine q) :
    ∃ Q, edwards.AffineNiels8.splat q = ok Q ∧ validNiels8 Q ∧
      ∀ l < 8, nielsCoords Q l = affineCoords q := by
  obtain ⟨x,ex,vx,lx⟩ := FieldCodecProofs.fe8_splat q.x hq.1
  obtain ⟨y,ey,vy,ly⟩ := FieldCodecProofs.fe8_splat q.y hq.2.1
  obtain ⟨k,ek,vk,lk⟩ := FieldCodecProofs.fe8_splat q.k_xy hq.2.2.1
  exact ⟨⟨x,y,k⟩, by simp only [edwards.AffineNiels8.splat,ex,ey,ek,bind_ok],
    ⟨vx,vy,vk⟩, fun l hl => by simp only [nielsCoords,affineCoords,lx l hl,ly l hl,lk l hl]⟩

private theorem niels_select_pair (p q : edwards.AffineNiels8) (m : simd.Vec8) (b : Nat → Bool)
    (vp : validNiels8 p) (vq : validNiels8 q) (hm : ∀ l < 8, m[l]! = mask (b l)) :
    ∃ r, edwards.AffineNiels8.conditional_select p q m = ok r ∧ validNiels8 r ∧
      ∀ l < 8, nielsCoords r l = if b l then nielsCoords q l else nielsCoords p l := by
  have okm l hl := (hm l hl).symm ▸ mask_valid (b l)
  obtain ⟨x,ex,vx,lx⟩ := fe8_select_fields p.x q.x m vp.1 vq.1 okm
  obtain ⟨y,ey,vy,ly⟩ := fe8_select_fields p.y q.y m vp.2.1 vq.2.1 okm
  obtain ⟨k,ek,vk,lk⟩ := fe8_select_fields p.k_xy q.k_xy m vp.2.2 vq.2.2 okm
  refine ⟨⟨x,y,k⟩, by simp only [edwards.AffineNiels8.conditional_select,ex,ey,ek,bind_ok],
    ⟨vx,vy,vk⟩, fun l hl => ?_⟩
  simp only [nielsCoords, lx l hl, ly l hl, lk l hl, hm l hl, mask_zero]
  cases b l <;> rfl

private theorem niels_select (table : Array Affine 32#usize) (vt : ∀ i < 32, validAffine table[i]!)
    (digits : Array U8 8#usize) (vd : ∀ l < 8, digits[l]!.val < 32) :
    ∃ Q, edwards.AffineNiels8.select table digits = ok Q ∧ validNiels8 Q ∧
      ∀ l < 8, nielsCoords Q l = affineCoords table[digits[l]!.val]! := by
  obtain ⟨I,eI,hI,_⟩ := niels_identity
  have run (A : edwards.AffineNiels8) (hA : validNiels8 A) (i : Usize) (hi : i.val ≤ 32)
      (pre : ∀ l < 8, digits[l]!.val < i.val → nielsCoords A l = affineCoords table[digits[l]!.val]!) :
      ∃ Q, edwards.AffineNiels8.select_loop table digits A i = ok Q ∧ validNiels8 Q ∧
        ∀ l < 8, nielsCoords Q l = affineCoords table[digits[l]!.val]! := by
    generalize h : 32-i.val = n
    induction n generalizing A i with
    | zero =>
      refine ⟨A,?_,hA,fun l hl => pre l hl (by have h := vd l hl; omega)⟩
      unfold edwards.AffineNiels8.select_loop
      apply loop_last
      simp only [edwards.AffineNiels8.select_loop.body,
        show ¬ i < 32#usize by change ¬ i.val < 32; omega, ite_false]
    | succ n ih =>
      have il : i.val < 32 := by omega
      let index := UScalar.cast .U8 i
      have ni : index.val = i.val := by
        rw [show index = UScalar.cast .U8 i from rfl, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by change i.val < 256; omega)
      obtain ⟨m,em,lm⟩ := digit_mask digits index vd (by omega)
      obtain ⟨B,eB,hB,lB⟩ := niels_splat table[i.val]! (vt _ il)
      obtain ⟨C,eC,hC,lC⟩ := niels_select_pair A B m (fun l => digits[l]! == index) hA hB lm
      let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
      have jv : j.val = i.val+1 := rfl
      have ej : i + 1#usize = ok j := next_index _ _ _
      have next (l : Nat) (hl : l < 8) (hj : digits[l]!.val < j.val) :
          nielsCoords C l = affineCoords table[digits[l]!.val]! := by
        by_cases e : digits[l]! = index
        · rw [lC l hl, ite_eq_left (beq_iff_eq.mpr e), lB l hl, (congrArg UScalar.val e).trans ni]
        · rw [lC l hl, ite_eq_right (fun h => e (beq_iff_eq.mp h))]
          have ne : digits[l]!.val ≠ i.val := fun h => e (UScalar.eq_of_val_eq (h.trans ni.symm))
          exact pre l hl (by omega)
      obtain ⟨Q,eQ,vQ,lQ⟩ := ih C hC j (by omega) next (by omega)
      refine ⟨Q,?_,vQ,lQ⟩
      unfold edwards.AffineNiels8.select_loop at eQ ⊢
      apply loop_next (y := (C,j)) _ eQ
      simp only [edwards.AffineNiels8.select_loop.body, show i < 32#usize from il, ite_true, lift,
        index_ok table i il, eB, ej, bind_ok]
      change (do
        let m ← edwards.digit_mask digits index
        let r ← edwards.AffineNiels8.conditional_select A B m
        ok (cont (r,j))) = _
      rw [em, bind_tc_ok, eC, bind_tc_ok]
  rw [edwards.AffineNiels8.select, eI, bind_ok]
  exact run I hI 0#usize (by decide) (fun l _ h => (Nat.not_lt_zero _ h).elim)

private theorem niels_signed (q : edwards.AffineNiels8) (hq : validNiels8 q)
    (m : simd.Vec8) (b : Nat → Bool) (hm : ∀ l < 8, m[l]! = mask (!b l)) :
    ∃ r, edwards.AffineNiels8.conditional_negate q m = ok r ∧ validNiels8 r ∧
      ∀ l < 8, nielsCoords r l =
        if b l then nielsCoords q l else (-laneField q.x l, laneField q.y l, -laneField q.k_xy l) := by
  have okm l hl := (hm l hl).symm ▸ mask_valid (!b l)
  obtain ⟨x,ex,vx,lx⟩ := FieldProofs.fe8_neg q.x hq.1
  obtain ⟨k,ek,vk,lk⟩ := FieldProofs.fe8_neg q.k_xy hq.2.2
  obtain ⟨X,eX,vX,lX⟩ := fe8_select_fields q.x x m hq.1 vx okm
  obtain ⟨K,eK,vK,lK⟩ := fe8_select_fields q.k_xy k m hq.2.2 vk okm
  refine ⟨⟨X,q.y,K⟩, by simp only [edwards.AffineNiels8.conditional_negate,ex,ek,eX,eK,bind_ok],
    ⟨vX,hq.2.1,vK⟩, fun l hl => ?_⟩
  simp only [nielsCoords, lX l hl, lK l hl, lx l hl, lk l hl, hm l hl, mask_zero]
  cases b l <;> rfl

private theorem niels_add_class (p : edwards.EdwardsPoint8) (vp : valid8 p) (hp : ∀ l < 8, on8 p l)
    (q : edwards.AffineNiels8) (vq : validNiels8 q) (M : Nat → Coords)
    (coords : ∀ l < 8, M l = Solidus416Math.Edwards.affine (laneField q.x l) (laneField q.y l))
    (hq : ∀ l < 8, OnCurve (M l))
    (k : ∀ l < 8, laneField q.k_xy l = (44875 : Solidus416Math.PrimeP.F) *
      (laneField q.x l * laneField q.y l)) :
    ∃ r, edwards.EdwardsPoint8.add_niels p q = ok r ∧ valid8 r ∧
      ∀ l (hl : l < 8), ∃ hr : on8 r l, laneClass r l hr =
        laneClass p l (hp l hl) + pointClass (M l) (hq l hl) := by
  obtain ⟨r,er,vr,lr⟩ := edwards8_add_niels p q vp hp vq.1 vq.2.1 vq.2.2 k
    (fun l hl => coords l hl ▸ hq l hl)
  refine ⟨r,er,vr,fun l hl => ⟨(lr l hl).1,?_⟩⟩
  have eq : ProjEq (model8 r l) (Solidus416Math.Edwards.add (model8 p l) (M l)) :=
    (coords l hl).symm ▸ (lr l hl).2
  exact ((pointClass_eq (hp := (lr l hl).1.1) (hq := add_complete (hp l hl).1 (hq l hl))).mpr
    eq).trans (pointClass_add (hp l hl).1 (hq l hl))

private theorem comb_column8 (bytes : ByteRows) (row c : Usize)
    (hr : row.val < 14) (hc : c.val < 5) (d : Array U8 8#usize) (s : SignRows)
    (p : edwards.EdwardsPoint8) (vp : valid8 p) (hp : ∀ l < 8, on8 p l) :
    ∃ d' s' r j, j.val = c.val+1 ∧
      edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0.body bytes row ⟨d⟩ ⟨s⟩ p c =
        ok (cont (⟨d'⟩,⟨s'⟩,r,j)) ∧ valid8 r ∧
      ∀ l (hl : l < 8), ∃ h : on8 r l, laneClass r l h =
        laneClass p l (hp l hl) + combColumn bytes[l]! c.val row.val • generatorClass := by
  obtain ⟨d',s',ed,ld,ls⟩ := comb_digits8 bytes row c hr hc d s
  let table := basepoint_table.BASEPOINT_COMB[c.val]!
  let b (l : Nat) := combTop bytes[l]! c.val row.val
  let Q (l : Nat) := table[d'[l]!.val]!
  obtain ⟨q,eq,vq,lq⟩ := niels_select table (base_table_valid c.val hc) d' (fun l hl => (ld l hl).2)
  obtain ⟨m,em,lm⟩ := vector_mask s' (fun l => !b l) ls
  obtain ⟨T,eT,vT,lT⟩ := niels_signed q vq m b lm
  let M l := if b l then affinePoint (Q l) else Solidus416Math.Edwards.neg (affinePoint (Q l))
  have info (l : Nat) (hl : l < 8) := basepoint_comb c.val d'[l]!.val hc (ld l hl).2
  have coords (l : Nat) (hl : l < 8) :
      M l = Solidus416Math.Edwards.affine (laneField T.x l) (laneField T.y l) ∧
      laneField T.k_xy l = (44875 : Solidus416Math.PrimeP.F) * (laneField T.x l * laneField T.y l) := by
    have t := lT l hl
    have e := lq l hl
    have hx := congrArg Prod.fst e
    have hy := congrArg (fun x => x.2.1) e
    have hk := congrArg (fun x => x.2.2) e
    change laneField q.x l = toField (Q l).x at hx
    change laneField q.y l = toField (Q l).y at hy
    change laneField q.k_xy l = toField (Q l).k_xy at hk
    have law : toField (Q l).k_xy = (44875 : Solidus416Math.PrimeP.F) *
        (toField (Q l).x * toField (Q l).y) := (info l hl).1.2.2.2
    simp only [nielsCoords, hx, hy, hk, law] at t
    have tx := congrArg Prod.fst t
    have ty := congrArg (fun x => x.2.1) t
    have tk := congrArg (fun x => x.2.2) t
    cases e : b l <;> simp only [M, e, Bool.false_eq_true, ite_true, ite_false] at tx ty tk ⊢
    · change laneField T.x l = -toField (Q l).x at tx
      change laneField T.y l = toField (Q l).y at ty
      change laneField T.k_xy l = _ at tk
      rw [tx, ty, tk]
      refine ⟨rfl, ?_⟩
      clear * - Q l
      grobner
    · change laneField T.x l = toField (Q l).x at tx
      change laneField T.y l = toField (Q l).y at ty
      change laneField T.k_xy l = _ at tk
      rw [tx, ty, tk]
      exact ⟨rfl,rfl⟩
  have on (l : Nat) (hl : l < 8) : OnCurve (M l) := by
    obtain ⟨h,_⟩ := (info l hl).2
    unfold M
    split
    · exact h
    · exact Solidus416Math.Edwards.neg_onCurve h
  obtain ⟨r,er,vr,lr⟩ := niels_add_class p vp hp T vT M (fun l hl => (coords l hl).1)
    on (fun l hl => (coords l hl).2)
  let j := Usize.ofNat (c.val+1) (by change _ ≤ 4294967295; omega)
  have ej : c + 1#usize = ok j := next_index _ _ _
  refine ⟨d',s',r,j,rfl,?_,vr,fun l hl => ?_⟩
  · simp only [edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0.body,
      show c < 5#usize from hc, ite_true, ed, bind_ok]
    simp only [solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok]
    change (do
      let a ← Array.index_usize basepoint_table.BASEPOINT_COMB c
      let q ← edwards.AffineNiels8.select a d'
      let v ← simd.Vec8.from_array s'
      let m ← simd.Vec8.mask_from_bit v
      let t ← edwards.AffineNiels8.conditional_negate q m
      let r ← edwards.EdwardsPoint8.add_niels p t
      let j ← c + 1#usize
      ok (cont (solidus416_ifma.zeroize.Zeroizing.mk d',solidus416_ifma.zeroize.Zeroizing.mk s',r,j))) = _
    simp only [index_ok basepoint_table.BASEPOINT_COMB c hc, simd.Vec8.from_array,
      em, ej, bind_tc_ok]
    change (do
      let q ← edwards.AffineNiels8.select table d'
      let t ← edwards.AffineNiels8.conditional_negate q m
      let r ← edwards.EdwardsPoint8.add_niels p t
      ok (cont (solidus416_ifma.zeroize.Zeroizing.mk d',solidus416_ifma.zeroize.Zeroizing.mk s',r,j))) = _
    rw [eq, bind_tc_ok, eT, bind_tc_ok, er, bind_tc_ok]
  · obtain ⟨h,lR⟩ := lr l hl
    refine ⟨h, ?_⟩
    rw [lR]
    obtain ⟨hQ,lQ⟩ := (info l hl).2
    have term : pointClass (M l) (on l hl) = signValue (b l) • pointClass (affinePoint (Q l)) hQ := by
      cases e : b l
      · have eq : M l = Solidus416Math.Edwards.neg (affinePoint (Q l)) := by simp only [M,e,Bool.false_eq_true,ite_false]
        rw [pointClass_eq_of_eq eq (on l hl) (Solidus416Math.Edwards.neg_onCurve hQ), pointClass_neg hQ]
        change -_ = (-1 : Int) • _
        rw [neg_one_zsmul]
      · have eq : M l = affinePoint (Q l) := by simp only [M,e,ite_true]
        rw [pointClass_eq_of_eq eq (on l hl) hQ]
        change _ = (1 : Int) • _
        rw [one_zsmul]
    rw [term, lQ, smul_smul, (ld l hl).1, combColumn]

private theorem comb_cols8 (bytes : ByteRows) (row c : Usize)
    (hr : row.val < 14) (hc : c.val ≤ 5)
    (d : Array U8 8#usize) (s : SignRows) (p : edwards.EdwardsPoint8) (vp : valid8 p)
    (hp : ∀ l < 8, on8 p l) :
    ∃ d' s' r, edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0 bytes ⟨d⟩ ⟨s⟩ p row c =
      ok (⟨d'⟩,⟨s'⟩,r) ∧ valid8 r ∧
      ∀ l (hl : l < 8), ∃ h : on8 r l,
        laneClass r l h = laneClass p l (hp l hl) +
          (∑ j ∈ (Finset.range 5).filter (c.val ≤ ·), combColumn bytes[l]! j row.val) • generatorClass := by
  classical
  generalize hn : 5-c.val = n
  induction n generalizing c d s p with
  | zero =>
    have empty : (Finset.range 5).filter (c.val ≤ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      have b := Finset.mem_range.mp hi
      omega
    refine ⟨d,s,p,?_,vp,fun l hl => ⟨hp l hl,by rw [empty,Finset.sum_empty,zero_zsmul,add_zero]⟩⟩
    unfold edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0.body,
      show ¬c < 5#usize from Nat.not_lt.mpr (by omega : 5 ≤ c.val),ite_false]
  | succ n ih =>
    obtain ⟨d',s',P,j,jv,es,vs,ls⟩ := comb_column8 bytes row c hr (by omega) d s p vp hp
    let hs l hl := Classical.choose (ls l hl)
    obtain ⟨d'',s'',r,er,vr,lr⟩ := ih j (by omega) d' s' P vs hs (by omega)
    refine ⟨d'',s'',r,?_,vr,fun l hl => ?_⟩
    · unfold edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0_loop0 at er ⊢
      exact loop_next es er
    · obtain ⟨hq,lq⟩ := lr l hl
      refine ⟨hq,?_⟩
      have ls' : laneClass P l (hs l hl) = _ := Classical.choose_spec (ls l hl)
      have parts : (Finset.range 5).filter (c.val ≤ ·) =
          insert c.val ((Finset.range 5).filter (j.val ≤ ·)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert]
        omega
      have fresh : c.val ∉ (Finset.range 5).filter (j.val ≤ ·) := by
        simp only [Finset.mem_filter,Finset.mem_range]
        omega
      rw [lq,ls',parts,Finset.sum_insert fresh,add_zsmul,add_assoc]

private theorem comb_rows8 (bytes : ByteRows) (n : Nat) (row : Usize)
    (en : row.val = n) (hn : n ≤ 14) (d : Array U8 8#usize) (s : SignRows) (p : edwards.EdwardsPoint8) (vp : valid8 p)
    (hp : ∀ l < 8, on8 p l)
    (lc : ∀ l (hl : l < 8), laneClass p l (hp l hl) = combPrefix bytes[l]! n • generatorClass) :
    ∃ s' r, edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0 bytes ⟨d⟩ ⟨s⟩ p row = ok (⟨s'⟩,r) ∧ valid8 r ∧
      ∀ l < 8, ∃ h : on8 r l, laneClass r l h = combPrefix bytes[l]! 0 • generatorClass := by
  classical
  induction n generalizing row d s p with
  | zero =>
    have e : row = 0#usize := UScalar.eq_of_val_eq en
    subst row
    refine ⟨s,p,?_,vp,fun l hl => ⟨hp l hl,lc l hl⟩⟩
    unfold edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0.body,bne_self_eq_false,Bool.false_eq_true,ite_false]
  | succ n ih =>
    have nonzero : row ≠ 0#usize := fun h => Nat.noConfusion (en.symm.trans (congrArg UScalar.val h))
    let j := Usize.ofNatCore (row.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) row.bv.isLt)
    have ej : row-1#usize = ok j := sub_ok _ _ (by change 1 ≤ row.val; omega)
    have jv : j.val = n := by change row.val-1 = n; omega
    obtain ⟨a,ea,va,la⟩ :
        ∃ a, (if j != 13#usize then edwards.EdwardsPoint8.double p else ok p) = ok a ∧
          valid8 a ∧ ∀ l (hl : l < 8), ∃ h : on8 a l,
            laneClass a l h = (2*combPrefix bytes[l]! (n+1)) • generatorClass := by
      by_cases top : j = 13#usize
      · have htop : n+1 = 14 := by have h : j.val = 13 := congrArg UScalar.val top; omega
        refine ⟨p,by simp only [top,bne_self_eq_false,Bool.false_eq_true,ite_false],vp,fun l hl => ⟨hp l hl,?_⟩⟩
        rw [lc l hl,htop,comb_prefix_last,mul_zero]
      · obtain ⟨r,er,vr,lr⟩ := packed_double p vp hp
        refine ⟨r,(ite_eq_left (bne_iff_ne.mpr top)).trans er,vr,fun l hl => ?_⟩
        obtain ⟨h,lh⟩ := lr l hl
        refine ⟨h,?_⟩
        rw [lh, ← natCast_zsmul, lc l hl, smul_smul]
        rfl
    let ha l hl := Classical.choose (la l hl)
    obtain ⟨d',s',P,es,vs,ls⟩ := comb_cols8 bytes j 0#usize (by omega) (by decide) d s a va ha
    let hs l hl := Classical.choose (ls l hl)
    have hS (l : Nat) (hl : l < 8) : laneClass P l (hs l hl) = combPrefix bytes[l]! n • generatorClass := by
      have ls' : laneClass P l (hs l hl) = _ := Classical.choose_spec (ls l hl)
      have la' : laneClass a l (ha l hl) = _ := Classical.choose_spec (la l hl)
      rw [ls',la',← add_zsmul,comb_prefix_step bytes[l]! n (by omega),jv]
      rw [show (Finset.range 5).filter ((0#usize).val ≤ ·) = Finset.range 5 by simp]
      rfl
    obtain ⟨s'',r,er,vr,lr⟩ := ih j jv (by omega) d' s' P vs hs hS
    refine ⟨s'',r,?_,vr,lr⟩
    unfold edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0 at er ⊢
    apply loop_next _ er
    simp only [edwards.EdwardsPoint8.mul_base_batch8_bytes_loop0.body,
      ite_eq_left (bne_iff_ne.mpr nonzero),ej,bind_ok]
    rw [ea, bind_ok, es, bind_ok]
    rfl

private theorem batch_correction_bits (bytes : ByteRows) (s : SignRows) :
    ∃ out, edwards.EdwardsPoint8.mul_base_batch8_bytes_loop1 bytes ⟨s⟩ 0#usize = ok ⟨out⟩ ∧
      ∀ l < 8, out[l]! = choiceWord (!byteBit bytes[l]! 0) := by
  let f (l : Nat) := choiceWord (!byteBit bytes[l]! 0)
  have run (s : SignRows) (i : Usize) (hi : i.val ≤ 8)
      (h : ∀ l < i.val, s[l]! = f l) :
      ∃ out, edwards.EdwardsPoint8.mul_base_batch8_bytes_loop1 bytes ⟨s⟩ i = ok ⟨out⟩ ∧
        ∀ l < 8, out[l]! = f l := by
    generalize eq : 8-i.val = n
    induction n generalizing s i with
    | zero =>
      refine ⟨s,?_,fun l hl => h l (by omega)⟩
      unfold edwards.EdwardsPoint8.mul_base_batch8_bytes_loop1
      apply loop_last
      simp only [edwards.EdwardsPoint8.mul_base_batch8_bytes_loop1.body,
        show ¬ i < 8#usize by change ¬ i.val < 8; omega, ite_false]
    | succ n ih =>
      have il : i.val < 8 := by omega
      let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
      have jv : j.val = i.val+1 := rfl
      have ej : i + 1#usize = ok j := next_index _ _ _
      let s' := s.set i (f i.val)
      have hs' (l : Nat) (hl : l < j.val) : s'[l]! = f l := by
        by_cases eq : i.val = l
        · have hl8 : l < 8 := by omega
          rw [show s' = _ from rfl, read_set s i _ l eq hl8, eq]
        · simp only [s',Array.getElem!_Nat_set_ne _ _ _ _ eq]
          exact h l (by omega)
      obtain ⟨out,eo,lo⟩ := ih s' j (by omega) hs' (by omega)
      refine ⟨out,?_,lo⟩
      unfold edwards.EdwardsPoint8.mul_base_batch8_bytes_loop1 at eo ⊢
      apply loop_next (y := (⟨s'⟩,j)) _ eo
      have low : (bytes[i.val]!)[(0#usize).val]! &&& 1#u8 = bitByte (byteBit bytes[i.val]! 0) := by
        simp only [byteBit, show (0#usize).val = 0 from rfl, Nat.zero_div, Nat.zero_mod,
          Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Array.getElem!_Nat_eq]
        exact bitByte_and _ _ (Nat.and_one_is_mod _)
      have word (b : Bool) : core.convert.num.FromU64U8.from (bitByte b) = choiceWord b := by
        cases b <;> rfl
      simp only [edwards.EdwardsPoint8.mul_base_batch8_bytes_loop1.body, show i < 8#usize from il, ite_true,
        solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        index_ok bytes i il, index_ok bytes[i.val]! 0#usize (by decide), low,
        bitByte_not, word, ej, lift, bind_ok]
      change (do
        let out ← Array.update s i (f i.val)
        ok (cont (solidus416_ifma.zeroize.Zeroizing.mk out,j))) = _
      rw [update_ok s i _ il, bind_tc_ok]
  exact run s 0#usize (by decide) (fun l h => (Nat.not_lt_zero l h).elim)

theorem edwards8_mul_base (b : ByteRows) :
    ∃ r, edwards.EdwardsPoint8.mul_base_batch8_bytes b = ok r ∧ valid8 r ∧
      ∀ l < 8, on8 r l ∧ ProjEq (model8 r l)
        (scalarAction (Solidus416Core.ScalarCompleteProofs.bytesToNat b[l]!) Solidus416Math.Edwards.basepoint) := by
  classical
  obtain ⟨p,ep,vp,lp⟩ := packed_identity
  let hp l hl := (lp l hl).2
  have lc (l : Nat) (hl : l < 8) : laneClass p l (hp l hl) = combPrefix b[l]! 14 • generatorClass := by
    rw [comb_prefix_last,zero_zsmul]
    exact identity_lane_class p l (lp l hl).1 (hp l hl)
  obtain ⟨flags,a,ea,va,la⟩ := comb_rows8 b 14 14#usize rfl (by decide)
    (Array.repeat 8#usize 0#u8) (Array.repeat 8#usize 0#u64) p vp hp lc
  let ha l hl := Classical.choose (la l hl)
  obtain ⟨signs,es,ls⟩ := batch_correction_bits b flags
  obtain ⟨m,em,lm⟩ := vector_mask signs (fun l => !byteBit b[l]! 0) ls
  obtain ⟨n,en,vn,ln⟩ := affine_neg basepoint_table.AffineNiels.GENERATOR affine_generator.1
  obtain ⟨N,eN,vN,lN⟩ := niels_splat n vn
  obtain ⟨I,eI,vI,lI⟩ := niels_identity
  obtain ⟨T,eT,vT,lT⟩ := niels_select_pair I N m (fun l => !byteBit b[l]! 0) vI vN lm
  let Q (l : Nat) := if byteBit b[l]! 0 then basepoint_table.AffineNiels.IDENTITY else n
  have coord (l : Nat) (hl : l < 8) : nielsCoords T l = affineCoords (Q l) := by
    rw [lT l hl, lN l hl, lI l hl]
    unfold Q
    cases byteBit b[l]! 0 <;> rfl
  have valid (l : Nat) : validAffine (Q l) := by
    unfold Q
    split
    · exact affine_identity.1
    · exact vn
  have on (l : Nat) (_ : l < 8) : OnCurve (affinePoint (Q l)) := by
    unfold Q
    split
    · rw [affine_identity.2]
      exact identity_onCurve
    · rw [ln, affine_generator.2]
      exact Solidus416Math.Edwards.neg_onCurve basepoint_onCurve
  have values (l : Nat) (hl : l < 8) :
      affinePoint (Q l) = Solidus416Math.Edwards.affine (laneField T.x l) (laneField T.y l) ∧
      laneField T.k_xy l = (44875 : Solidus416Math.PrimeP.F) * (laneField T.x l * laneField T.y l) := by
    have h := coord l hl
    have x : laneField T.x l = toField (Q l).x := congrArg Prod.fst h
    have y : laneField T.y l = toField (Q l).y := congrArg (fun v => v.2.1) h
    have k : laneField T.k_xy l = toField (Q l).k_xy := congrArg (fun v => v.2.2) h
    rw [x,y,k]
    exact ⟨rfl, (valid l).2.2.2⟩
  obtain ⟨r,er,vr,lr⟩ := niels_add_class a va ha T vT (fun l => affinePoint (Q l))
    (fun l hl => (values l hl).1) on (fun l hl => (values l hl).2)
  refine ⟨r, ?_, vr, fun l hl => ?_⟩
  · simp only [edwards.EdwardsPoint8.mul_base_batch8_bytes, ep, ea, solidus416_ifma.zeroize.Zeroizing.new,bind_ok]
    change Std.bind (edwards.EdwardsPoint8.mul_base_batch8_bytes_loop1 b ⟨flags⟩ 0#usize) _ = _
    rw [es, bind_ok]
    simp only [solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      simd.Vec8.from_array, em, en, eN, eI, eT, er, bind_ok]
  · obtain ⟨h,lR⟩ := lr l hl
    refine ⟨h,(pointClass_eq (hp := h.1) (hq := scalarAction_onCurve _ basepoint_onCurve)).mp ?_⟩
    rw [pointClass_scalarAction]
    change laneClass r l h = _ • generatorClass
    have lA : laneClass a l (ha l hl) = _ := Classical.choose_spec (la l hl)
    have term : pointClass (affinePoint (Q l)) (on l hl) =
        (((byteBit b[l]! 0).toNat : Int)-1) • generatorClass := by
      cases eq : byteBit b[l]! 0
      · have e : affinePoint (Q l) = Solidus416Math.Edwards.neg Solidus416Math.Edwards.basepoint := by
          simp only [Q,eq,Bool.false_eq_true,ite_false,ln,affine_generator.2]
        change _ = (-1 : Int) • _
        rw [pointClass_eq_of_eq e (on l hl) (Solidus416Math.Edwards.neg_onCurve basepoint_onCurve),
          pointClass_neg basepoint_onCurve, neg_one_zsmul]
      · have e : affinePoint (Q l) = Solidus416Math.Edwards.identity := by
          simp only [Q,eq,ite_true,affine_identity.2]
        change _ = (0 : Int) • _
        rw [pointClass_eq_of_eq e (on l hl) identity_onCurve, pointClass_identity, zero_zsmul]
    rw [lR,lA,term,← add_zsmul,← natCast_zsmul]
    simp only [← add_sub_assoc,comb_final_value]

theorem edwards_mul_base_batch8 (b : ByteRows) :
    ∃ r, edwards.mul_base_batch8_bytes b = ok r ∧ ∀ l < 8, validPoint r[l]! ∧ onPoint r[l]! ∧
      ProjEq (modelPoint r[l]!)
        (scalarAction (Solidus416Core.ScalarCompleteProofs.bytesToNat b[l]!) Solidus416Math.Edwards.basepoint) := by
  obtain ⟨p,ep,vp,lp⟩ := edwards8_mul_base b
  obtain ⟨r,er,lr⟩ := unpack_model p vp
  refine ⟨r,by simp only [edwards.mul_base_batch8_bytes,ep,er,bind_ok],fun l hl => ⟨(lr l hl).1,?_⟩⟩
  constructor
  · change Solidus416Math.Edwards.ExtendedOnCurve (extendedPoint r[l]!)
    rw [(lr l hl).2]
    exact (lp l hl).1
  · have e : modelPoint r[l]! = model8 p l :=
      congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords (lr l hl).2
    rw [e]
    exact (lp l hl).2

end Solidus416IfmaCore.EdwardsCombProofs
