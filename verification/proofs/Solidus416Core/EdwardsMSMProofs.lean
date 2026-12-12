import Solidus416Core.MathlibBridge
import Solidus416Core.EdwardsBaseProofs

/-! Rust MIR refinement for the Straus and Pippenger multiscalar multipliers. -/

open Aeneas Aeneas.Std Result ControlFlow solidus416
open Solidus416Math
open scoped BigOperators

namespace Solidus416Core.EdwardsMSMProofs

open FieldProofs EdwardsCoreProofs
open Edwards (OnCurve ProjEq)
open Edwards (scalarAction scalarAction_onCurve)
local notation "Point" => edwards.EdwardsPoint

set_option Elab.async false
set_option maxRecDepth 4000
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] scalarAction

/-! ### Multiscalar multiplication -/

def multiScalarPrefix (scalars : Slice scalar.Scalar) (points : Nat → Point) : Nat → Edwards.Coords
  | 0 => Edwards.identity
  | i+1 => Edwards.add (multiScalarPrefix scalars points i)
      (scalarAction (ScalarProofs.toNatRust scalars.val[i]!) (toModelPoint (points i)))

def multiScalarSum (scalars : Slice scalar.Scalar) (points : Slice Point) : Edwards.Coords :=
  multiScalarPrefix scalars (fun i => points.val[i]!) scalars.val.length

private def Classes (points : Nat → Point) (n : Nat)
    (onCurve : ∀ i < n, OnCurveRust (points i)) (i : Nat) : EdwardsGroup :=
  if h : i < n then rustClass (points i) (onCurve i h) else 0

theorem multiScalarPrefix_onCurve (scalars : Slice scalar.Scalar) (points : Nat → Point)
    (n : Nat) (hc : ∀ i < n, OnCurveRust (points i)) :
    OnCurve (multiScalarPrefix scalars points n) := by
  induction n with
  | zero => exact Edwards.identity_onCurve
  | succ n ih =>
    exact Edwards.add_complete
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
    change pointClass (Edwards.add (multiScalarPrefix scalars points n)
      (scalarAction (ScalarProofs.toNatRust scalars.val[n]!) (toModelPoint (points n))))
      (Edwards.add_complete (multiScalarPrefix_onCurve scalars points n hpref)
        (scalarAction_onCurve _ hterm)) = _
    rw [pointClass_add (multiScalarPrefix_onCurve scalars points n hpref) (scalarAction_onCurve _ hterm),
      pointClass_scalarAction _ hterm, ih hpref, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      simp only [Classes, dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h)]
    · simp only [Classes, dite_eq_left (Nat.lt_succ_self n), rustClass]

private theorem slice_index_value {T : Type} (points : Slice T) (i : Usize)
    (h : i.val < points.val.length) : Slice.index_usize points i = ok points.val[i.val] := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

private abbrev StrausOdd := Array (Array Point 4#usize) 16#usize
private abbrev StrausDigits := Array (Array I8 415#usize) 16#usize

private def StrausEntry (P : Point) (hp : OnCurveRust P) (s : scalar.Scalar)
    (odd : Array Point 4#usize) (digits : Array I8 415#usize) (len : Nat) : Prop :=
  digitValue digits = ScalarProofs.toNatRust s ∧
  (∀ j, len ≤ j → j < 415 → digits[j]!.val = 0) ∧
  ∀ j < 415, digitBound 4 digits[j]! ∧
    (digits[j]!.val ≠ 0 → OddTable P hp odd 4)

private theorem straus_prepare {T : Type} (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T)
    (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length) (hn : points.val.length ≤ 16)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (odd : StrausOdd) (digits : StrausDigits) (len i : Usize) (hi : i.val ≤ points.val.length)
    (hLen : len.val ≤ 415)
    (zero : ∀ k, i.val ≤ k → k < 16 → digits[k]! = Array.repeat 415#usize 0#i8)
    (prepared : ∀ k (hk : k < i.val), StrausEntry (ps k) (hc k (by omega))
      scalars.val[k]! odd[k]! digits[k]! len.val) :
    ∃ o d l, edwards.straus_loop0 inst scalars points odd digits len i = ok (o,d,l) ∧
      l.val ≤ 415 ∧ ∀ k (hk : k < points.val.length),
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
        let o ← edwards.EdwardsPoint.odd_multiples 4#usize P
        let o' ← Array.update odd i o
        let d' ← Array.update digits i ds
        let l ← lift (core.cmp.impls.OrdUsize.max len ls)
        ok (o',d',l))
      else ok (odd,digits,len))
    obtain ⟨o,d,l,est,vl,zero',prep'⟩ :
        ∃ o d l, step = ok (o,d,l) ∧ l.val ≤ 415 ∧
          (∀ k, j.val ≤ k → k < 16 → d[k]! = Array.repeat 415#usize 0#i8) ∧
          ∀ k (hk : k < j.val), StrausEntry (ps k) (hc k (by omega))
            scalars.val[k]! o[k]! d[k]! l.val := by
      by_cases empty : ls = 0#usize
      · subst ls
        refine ⟨odd,digits,len,by simp [step],hLen,fun k hk hc => zero k (by omega) hc,?_⟩
        intro k hk
        by_cases same : i.val = k
        · subst k
          have valZero (k : Nat) (hk : k < 415) : (digits[i.val]!)[k]!.val = 0 := by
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
    (bit : Usize) (hb : bit.val < 415) (A : Point) (hA : OnCurveRust A)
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
      ∃ D, (if digit != 0#i8 then edwards.EdwardsPoint.add_signed A odd[i.val]!.to_slice digit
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
        index_ok digits[i.val]! bit hb, index_ok odd i iBound, lift, bind_ok, ej]
      change (do
        let R ← (if digit != 0#i8 then A.add_signed odd[i.val]!.to_slice digit else ok A)
        ok (cont (R,j))) = _
      simp only [eD, bind_tc_ok]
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
    (hl : len.val ≤ 415) (bit : Usize) (hb : bit.val ≤ len.val) (A : Point) (hA : OnCurveRust A)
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
    have jBit : j.val < 415 := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    obtain ⟨D,eD,hD,lD⟩ : ∃ D,
        (if bit != len then edwards.EdwardsPoint.double A else ok A) = ok D ∧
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
    change (do let D ← (if bit != len then edwards.EdwardsPoint.double A else ok A)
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
  obtain ⟨o,d,l,e,hL,prep⟩ := straus_prepare inst scalars points ps hl hn hs rep hc
    (Array.repeat 16#usize (Array.repeat 4#usize I))
    (Array.repeat 16#usize (Array.repeat 415#usize 0#i8)) 0#usize 0#usize
    (Nat.zero_le _) (by decide) (fun k _ hk => read_repeat _ _ hk)
    (fun k hk => False.elim (Nat.not_lt_zero _ hk))
  have init : rustClass I hI = ∑ k ∈ Finset.range points.val.length,
      suffixValue d[k]! l.val • Classes ps points.val.length hc k := by
    rw [show rustClass I hI = 0 from
      (pointClass_eq_of_eq lI hI.2 Edwards.identity_onCurve).trans pointClass_identity]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [suffix_zero _ _ _ le_rfl (prep _ (Finset.mem_range.mp hk)).2.1, zero_zsmul]
  obtain ⟨R,eR,hR,lR⟩ := straus_bits points scalars ps hc hn o d l prep hL l le_rfl I hI init
  refine ⟨R, ?_, hR, lR⟩
  simp only [edwards.straus, eI, e, bind_ok]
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

/-- The supported window widths leave the highest sign bit above bit 413. -/
private theorem last_window_sign_zero (n c W : Nat) (hn : n < 2^414)
    (hparams : (c = 4 ∧ W = 104) ∨ (c = 5 ∧ W = 83) ∨ (c = 6 ∧ W = 70)) :
    unsignedDigit n (2^c) (W-1) / 2^(c-1) = 0 := by
  have highest : 414 ≤ c * (W-1) + (c-1) := by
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

private theorem pippengerDigit_sum (n c W : Nat) (hn : n < 2^414)
    (params : (c = 4 ∧ W = 104) ∨ (c = 5 ∧ W = 83) ∨ (c = 6 ∧ W = 70)) :
    (∑ w ∈ Finset.range W, pippengerDigit n c (c*w) * (2 : Int)^(c*w)) = (n : Int) := by
  have hc : 0 < c := by rcases params with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hW : 0 < W := by rcases params with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have enough : 414 ≤ c*W := by rcases params with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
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

private theorem window_carry_spec (s : scalar.Scalar) (bit : Usize) (hb : bit.val < 448) :
    ∃ prev, (if bit = 0#usize then ok 0#u8 else
      (do let k ← bit - 1#usize
          edwards.unsigned_window s k 1#usize)) = ok prev ∧
      prev.val = windowCarry (ScalarProofs.toNatRust s) bit.val ∧ prev.val ≤ 1 := by
  by_cases h : bit = 0#usize
  · subst bit
    exact ⟨0#u8, by rw [ite_eq_left rfl], rfl, by decide⟩
  · have hn : bit.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    let k := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nk : k.val = bit.val-1 := rfl
    have ek : bit - 1#usize = ok k := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    obtain ⟨prev, ep, np⟩ := unsigned_window_spec s k 1#usize (by omega) (by decide) (by decide)
    refine ⟨prev, by simp only [h, ite_false, ek, bind_ok, ep], ?_, ?_⟩
    · rw [np, windowCarry, ite_eq_right hn, nk]
      rfl
    · change prev.val = ScalarProofs.toNatRust s / 2^k.val % 2 at np
      rw [np]
      have := Nat.mod_lt (ScalarProofs.toNatRust s / 2^k.val) (by decide : 0 < 2)
      omega

/-- The checked arithmetic before a Pippenger bucket update. -/
private theorem pippenger_digit_mir (s : scalar.Scalar) (bit width : Usize)
    (hb : bit.val < 448) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6) :
    ∃ (unsigned previous : U8) (half : Usize) (sign sum : U8) (shifted digit : I8),
      edwards.unsigned_window s bit width = ok unsigned ∧
      (if bit = 0#usize then ok 0#u8 else (do
        let k ← bit - 1#usize
        edwards.unsigned_window s k 1#usize)) = ok previous ∧
      width - 1#usize = ok half ∧ unsigned >>> half = ok sign ∧
      unsigned + previous = ok sum ∧ (UScalar.hcast .I8 sign) <<< width = ok shifted ∧
      UScalar.hcast .I8 sum - shifted = ok digit ∧
      digit.val = pippengerDigit (ScalarProofs.toNatRust s) width.val bit.val ∧
      digit.val.natAbs ≤ 2^(width.val-1) := by
  obtain ⟨u, eu, nu⟩ := unsigned_window_spec s bit width hb (by omega) (by omega)
  obtain ⟨p, ep, np, vp⟩ := window_carry_spec s bit hb
  have uv : u.val < 2^width.val := by rw [nu]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  let half := Usize.ofNatCore (width.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) width.bv.isLt)
  have nh : half.val = width.val-1 := rfl
  have eh : width - 1#usize = ok half := sub_ok _ _ (by change 1 ≤ width.val; omega)
  obtain ⟨sign, es, ns, _⟩ := ScalarProofs.spec_exists (U8.ShiftRight_spec u half (by omega))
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
    ScalarProofs.spec_exists (I8.ShiftLeft_spec (UScalar.hcast .I8 sign) width (by omega))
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
  obtain ⟨d, ed, nd⟩ := ScalarProofs.spec_exists (IScalar.sub_spec lo hi)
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
      obtain ⟨x, ex, nx⟩ := ScalarProofs.spec_exists (IScalar.neg_step d hn)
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
    ∃ R, (if d < 0#i8 then edwards.EdwardsPoint.sub A P else edwards.EdwardsPoint.add A P) = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A hA +
        if d.val < 0 then -rustClass P hP else rustClass P hP := by
  by_cases h : d < 0#i8
  · obtain ⟨R,eR,hR,lR⟩ := rust_edwards_sub_onCurve A P hA hP
    refine ⟨R, by simp only [h, ite_true, eR], hR, ?_⟩
    rw [ite_eq_left (show d.val < 0 from h)]
    have hNeg := Edwards.neg_onCurve hP.2
    exact ((pointClass_eq (hp := hR.2) (hq := Edwards.add_complete hA.2 hNeg)).mpr lR).trans
      ((pointClass_add hA.2 hNeg).trans (by rw [pointClass_neg hP.2]))
  · obtain ⟨R,eR,hR,lR⟩ := rust_edwards_add_onCurve A P hA hP
    refine ⟨R, by simp only [h, ite_false, eR], hR, ?_⟩
    rw [ite_eq_right (show ¬ d.val < 0 from h)]
    exact ((pointClass_eq (hp := hR.2) (hq := Edwards.add_complete hA.2 hP.2)).mpr lR).trans
      (pointClass_add hA.2 hP.2)

private def BucketsMatch {B : Usize} (buckets : Array Point B)
    (digit : Nat → Int) (P : Nat → EdwardsGroup) (i : Nat) : Prop :=
  ∀ j < B.val, ∃ hj : OnCurveRust buckets[j]!,
    rustClass buckets[j]! hj = ∑ k ∈ Finset.range i, bucketTerm (digit k) (P k) j

private theorem pippenger_fill {T : Type} {B : Usize}
    (inst : edwards.EdwardsRepresentative T) (scalars : Slice scalar.Scalar) (points : Slice T)
    (ps : Nat → Point) (hl : scalars.val.length = points.val.length)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (width bit : Usize) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6)
    (cb : B.val = 2^(width.val-1)) (hb : bit.val < 448)
    (buckets : Array Point B) (i : Usize) (hi : i.val ≤ scalars.val.length)
    (matchBuckets : BucketsMatch buckets
      (fun i => pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val)
      (Classes ps points.val.length hc) i.val) :
    ∃ out, edwards.pippenger_window_loop0 width inst scalars points bit buckets i = ok out ∧
      BucketsMatch out
        (fun i => pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val)
        (Classes ps points.val.length hc) scalars.val.length := by
  let digit := fun (k : Nat) => pippengerDigit (ScalarProofs.toNatRust scalars.val[k]!) width.val bit.val
  let C := Classes ps points.val.length hc
  by_cases h : i.val < scalars.val.length
  · have ip : i.val < points.val.length := by omega
    let s := scalars.val[i.val]!
    obtain ⟨u,p,half,sign,sum,shifted,d,eu,ep,eh,es,esum,eShifted,ed,nd,bd⟩ :=
      pippenger_digit_mir s bit width hb cw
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
      let R ← if d < 0#i8 then edwards.EdwardsPoint.sub bucket point
        else edwards.EdwardsPoint.add bucket point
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
    obtain ⟨R, eR, hR⟩ := pippenger_fill inst scalars points ps hl rep hc width bit cw cb hb b' j
      (by omega) hUpdate
    refine ⟨R, ?_, hR⟩
    unfold edwards.pippenger_window_loop0 at eR ⊢
    apply loop_next (y := (b',j)) _ eR
    have inside : i < Slice.len scalars := by change i.val < (Slice.len scalars).val; simpa using h
    simp only [s] at eu ep
    simp only [update, lift, bind_ok] at eUpdate
    simp only [edwards.pippenger_window_loop0.body, inside, ite_true,
      slice_index_value scalars i h, ← getElem!_pos scalars.val i.val h, lift,
      eu, ep, eh, es, esum, eShifted, ed, eUpdate, ej, bind_ok]
  · have equal : i.val = scalars.val.length := by omega
    have outside : ¬ i < Slice.len scalars := by change ¬ i.val < (Slice.len scalars).val; simpa using h
    refine ⟨buckets, ?_, equal ▸ matchBuckets⟩
    unfold edwards.pippenger_window_loop0
    apply loop_last
    simp only [edwards.pippenger_window_loop0.body, outside, ite_false]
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
    ∃ R, edwards.pippenger_window_loop1 buckets j running A = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A hA +
        (∑ k ∈ Finset.range j.val, bucketSuffix (Classes (fun i => buckets[i]!) B.val hc) B.val k) := by
  let C := Classes (fun i => buckets[i]!) B.val hc
  by_cases z : j = 0#usize
  · subst j
    refine ⟨A, ?_, hA, by simp⟩
    unfold edwards.pippenger_window_loop1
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
      have addCurve := Edwards.add_complete hRun.2 (hc _ kb).2
      have model := ((pointClass_eq (hp := hS.2) (hq := addCurve)).mpr lS).trans
        (pointClass_add hRun.2 (hc _ kb).2)
      simpa only [rustClass,Classes,C,dite_eq_left kb] using model
    obtain ⟨D,eD,hD,lD⟩ := rust_edwards_add_onCurve A S hA hS
    have nd : rustClass D hD = rustClass A hA + bucketSuffix C B.val k.val := by
      rw [← ns]
      exact ((pointClass_eq (hp := hD.2) (hq := Edwards.add_complete hA.2 hS.2)).mpr lD).trans
        (pointClass_add hA.2 hS.2)
    obtain ⟨R,eR,hR,lR⟩ := pippenger_triangle buckets hc D S hD hS k kb ns
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.pippenger_window_loop1 at eR ⊢
      apply loop_next (y := (k,S,D)) _ eR
      simp only [edwards.pippenger_window_loop1.body, ite_eq_left (bne_iff_ne.mpr z),
        ek, index_ok buckets k kb,
        edwards.EdwardsPoint.Insts.CoreOpsArithAddAssignEdwardsPoint.add_assign, eS, eD, bind_ok]
    · rw [lR, nd, ← nk', Finset.sum_range_succ]
      ac_rfl
termination_by j.val
decreasing_by change j.val-1 < j.val; omega

private theorem pippenger_scale (width i : Usize) (hw : width.val ≤ 6) (hi : i.val ≤ width.val)
    (A : Point) (ha : OnCurveRust A) :
    ∃ R, edwards.merge_pippenger_window_loop width A i = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (2 : Int)^(width.val-i.val) • rustClass A ha := by
  by_cases h : i.val < width.val
  · let j := Usize.ofNatCore (i.val+1)
      (Nat.lt_of_le_of_lt (by omega : i.val+1 ≤ width.val) width.bv.isLt)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    obtain ⟨D,eD,hD,lD⟩ := rust_edwards_double_onCurve A ha
    obtain ⟨R,eR,hR,lR⟩ := pippenger_scale width j hw (by omega) D hD
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.merge_pippenger_window_loop at eR ⊢
      apply loop_next (y := (D,j)) _ eR
      simp only [edwards.merge_pippenger_window_loop.body, show i < width from h, ite_true,
        eD, ej, bind_ok]
    · rw [lR, pointClass_rust_double _ _ ha hD lD, smul_smul, ← pow_succ,
        show width.val-j.val+1 = width.val-i.val by omega]
  · have equal : width.val-i.val = 0 := by omega
    refine ⟨A, ?_, ha, by rw [equal, pow_zero, one_zsmul]⟩
    unfold edwards.merge_pippenger_window_loop
    apply loop_last
    simp only [edwards.merge_pippenger_window_loop.body, show ¬ i < width from h, ite_false]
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


private theorem pippenger_window {T : Type} {B : Usize}
    (inst : edwards.EdwardsRepresentative T) (scalars : Slice scalar.Scalar) (points : Slice T)
    (ps : Nat → Point) (hl : scalars.val.length = points.val.length)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (width bit : Usize) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6)
    (cb : B.val = 2^(width.val-1)) (hb : bit.val < 448)
    (last : Usize) (nlast : last.val+1 = B.val)
    :
    ∃ R, edwards.pippenger_window B width inst scalars points bit = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        ∑ i ∈ Finset.range points.val.length,
          pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val •
            Classes ps points.val.length hc i := by
  obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
  have zI : rustClass I hI = 0 :=
    (pointClass_eq_of_eq lI hI.2 Edwards.identity_onCurve).trans pointClass_identity
  have el : B - 1#usize = ok last := by
    rw [sub_ok B 1#usize (by change 1 ≤ B.val; omega)]
    congr 1
    exact UScalar.eq_of_val_eq (by change B.val - 1 = last.val; omega)
  let digit := fun (i : Nat) => pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val
  let C := Classes ps points.val.length hc
  obtain ⟨buckets,eB,hB⟩ := pippenger_fill inst scalars points ps hl rep hc width bit
    cw cb hb (Array.repeat B I) 0#usize (Nat.zero_le _) (by
      intro j hj
      rw [read_repeat _ _ hj]
      exact ⟨hI, by simp [zI]⟩)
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
  obtain ⟨R,eR,hR,lR⟩ := pippenger_triangle buckets onCurve run run hRun hRun last inside nRun
  refine ⟨R, ?_, hR, ?_⟩
  · simp only [edwards.pippenger_window, eI, eB, el, index_ok buckets last inside, eR, bind_ok, run]
  have nR : rustClass R hR = ∑ j ∈ Finset.range B.val, bucketSuffix bucket B.val j := by
    have parts := (congrArg (fun n => ∑ j ∈ Finset.range n, bucketSuffix bucket B.val j)
      nlast.symm).trans (Finset.sum_range_succ _ _)
    rw [lR, nRun, parts, add_comm]
  rw [nR, show (∑ j ∈ Finset.range B.val, bucketSuffix bucket B.val j) =
      ∑ j ∈ Finset.range B.val, (j+1) • bucket j from triangle_bucket_sum B.val bucket]
  unfold bucket onCurve
  rw [pippenger_bucket_sum buckets digit C scalars.val.length hB]
  · rw [hl]
  · intro i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,v⟩ :=
      pippenger_digit_mir scalars.val[i]! bit width hb cw
    change (pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val bit.val).natAbs ≤ B.val
    rw [← e,cb]
    exact v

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

private theorem merge_window (width : Usize) (hw : width.val ≤ 6)
    (A S : Point) (hA : OnCurveRust A) (hS : OnCurveRust S) :
    ∃ R, edwards.merge_pippenger_window width A S = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        (2 : Int)^width.val • rustClass A hA + rustClass S hS := by
  obtain ⟨D,eD,hD,lD⟩ := pippenger_scale width 0#usize hw (Nat.zero_le _) A hA
  obtain ⟨R,eR,hR,lR⟩ := rust_edwards_add_onCurve D S hD hS
  refine ⟨R, by simp only [edwards.merge_pippenger_window, eD, eR, bind_ok], hR, ?_⟩
  simp only [(pointClass_eq (hp := hR.2) (hq := Edwards.add_complete hD.2 hS.2)).mpr lR,
    pointClass_add hD.2 hS.2, lD, show (0#usize).val = 0 from rfl, Nat.sub_zero]

private def chunkWindows (scalars : Slice scalar.Scalar) (C : Nat → EdwardsGroup)
    (width w : Nat) : EdwardsGroup :=
  ∑ i ∈ Finset.range scalars.val.length,
    pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width (width*w) • C i

private theorem pippenger_horner {T : Type} (B : Usize) (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (width : Usize) (W : Nat)
    (params : (width.val = 4 ∧ W = 104) ∨ (width.val = 5 ∧ W = 83) ∨ (width.val = 6 ∧ W = 70))
    (cb : B.val = 2^(width.val-1))
    (A : Point) (hA : OnCurveRust A) (w : Usize) (hw : w.val ≤ W)
    (init : rustClass A hA =
      windowSuffix (chunkWindows scalars (Classes ps points.val.length hc) width.val)
        width.val W w.val) :
    ∃ R, edwards.pippenger_signed_loop B width inst scalars points w A = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        windowSuffix (chunkWindows scalars (Classes ps points.val.length hc) width.val)
          width.val W 0 := by
  let C := Classes ps points.val.length hc
  by_cases zero : w = 0#usize
  · subst w
    exact ⟨A, loop_last rfl, hA, init⟩
  · have nz : w.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    let j := Usize.ofNatCore (w.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.bv.isLt)
    have nj : j.val = w.val-1 := rfl
    have ej : w - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ w.val; omega)
    have jb : j.val < W := by omega
    have jp : j.val+1 = w.val := by omega
    have cw := params.imp And.left (Or.imp And.left And.left)
    have bBound : j.val*width.val < 448 := by
      rcases params with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a] <;> rw [b] at jb <;> omega
    let bit := Usize.ofNat (j.val*width.val) (by change _ ≤ 4294967295; omega)
    have nbit : bit.val = j.val*width.val := rfl
    have eb : j * width = ok bit := mul_index _ _ _
    have bPos : 0 < B.val := by rw [cb]; positivity
    let last := Usize.ofNatCore (B.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) B.bv.isLt)
    have nlast : last.val+1 = B.val := by change B.val-1+1 = B.val; omega
    obtain ⟨S,eS,hS,lS⟩ := pippenger_window inst scalars points ps hl rep hc width bit cw cb
      (by omega) last nlast
    obtain ⟨P,eP,hP,lP⟩ := merge_window width (by omega) A S hA hS
    have next : rustClass P hP = windowSuffix (chunkWindows scalars C width.val) width.val W j.val := by
      rw [lP, init, window_suffix_step _ _ _ _ jb, jp, lS, nbit, Nat.mul_comm j.val]
      exact congrArg (fun n => _ + ∑ i ∈ Finset.range n,
        pippengerDigit (ScalarProofs.toNatRust scalars.val[i]!) width.val (width.val*j.val) • C i)
        hl.symm
    obtain ⟨R,eR,hR,lR⟩ := pippenger_horner B inst scalars points ps hl rep hc width W params
      cb P hP j (by omega) next
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.pippenger_signed_loop at eR ⊢
    apply loop_next (y := (j,P)) _ eR
    simp only [edwards.pippenger_signed_loop.body, ite_eq_left (bne_iff_ne.mpr zero),
      ej, eb, eS, eP, bind_ok]
termination_by w.val
decreasing_by change w.val-1 < w.val; omega

private theorem wnaf_bits : edwards.WNAF_BITS = ok 415#usize := by
  rw [edwards.WNAF_BITS.eq_def, edwards.SCALAR_BITS.eq_def]
  exact next_index 414#usize 1#usize (by decide)

private theorem window_suffix_last (windows : Nat → EdwardsGroup) (c w : Nat) :
    windowSuffix windows c (w+1) w = windows w := by
  rw [window_suffix_step _ _ _ _ (Nat.lt_succ_self w), window_suffix_end, smul_zero, zero_add]

private theorem chunk_windows_value (scalars : Slice scalar.Scalar) (C : Nat → EdwardsGroup)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (c W : Nat) (params : (c = 4 ∧ W = 104) ∨ (c = 5 ∧ W = 83) ∨ (c = 6 ∧ W = 70)) :
    windowSuffix (chunkWindows scalars C c) c W 0 =
      ∑ i ∈ Finset.range scalars.val.length, ScalarProofs.toNatRust scalars.val[i]! • C i := by
  simp only [windowSuffix, chunkWindows, Nat.zero_le, Finset.filter_true, Nat.sub_zero, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have subOrder := Nat.lt_trans (hs i (Finset.mem_range.mp hi)) (by decide : Solidus416Math.n < 2^414)
  simp only [smul_smul, mul_comm ((2 : Int) ^ _), ← Finset.sum_smul,
    pippengerDigit_sum _ _ _ subOrder params, natCast_zsmul]

private theorem pippenger_spec {T : Type} (B : Usize) (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (width : Usize) (cw : width.val = 4 ∨ width.val = 5 ∨ width.val = 6) (cb : B.val = 2^(width.val-1)) :
    ∃ R, edwards.pippenger_signed B width inst scalars points = ok R ∧ ∃ hR : OnCurveRust R,
      rustClass R hR = ∑ k ∈ Finset.range points.val.length,
        ScalarProofs.toNatRust scalars.val[k]! • Classes ps points.val.length hc k := by
  have nz : width.val ≠ 0 := by omega
  obtain ⟨W,eW,nW⟩ := ScalarProofs.spec_exists (UScalar.div_ceil.spec 415#usize width nz)
  have params : (width.val = 4 ∧ W.val = 104) ∨ (width.val = 5 ∧ W.val = 83) ∨ (width.val = 6 ∧ W.val = 70) := by
    rcases cw with e | e | e
    · exact Or.inl ⟨e, nW.trans (by rw [e]; decide)⟩
    · exact Or.inr (Or.inl ⟨e, nW.trans (by rw [e]; decide)⟩)
    · exact Or.inr (Or.inr ⟨e, nW.trans (by rw [e]; decide)⟩)
  let j := Usize.ofNatCore (W.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) W.bv.isLt)
  have nj : j.val+1 = W.val := by
    change W.val-1+1 = W.val
    omega
  have ej : W - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ W.val; omega)
  have bBound : j.val*width.val < 448 := by
    rcases params with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a] <;> omega
  let bit := Usize.ofNat (j.val*width.val) (by change _ ≤ 4294967295; omega)
  have nbit : bit.val = j.val*width.val := rfl
  have eb : j * width = ok bit := mul_index _ _ _
  have bPos : 0 < B.val := by rw [cb]; positivity
  let last := Usize.ofNatCore (B.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) B.bv.isLt)
  have nlast : last.val+1 = B.val := by change B.val-1+1 = B.val; omega
  obtain ⟨S,eS,hS,lS⟩ := pippenger_window inst scalars points ps hl rep hc width bit cw cb
    (by omega) last nlast
  let C := Classes ps points.val.length hc
  have init : rustClass S hS = windowSuffix (chunkWindows scalars C width.val) width.val W.val j.val := by
    rw [← nj, window_suffix_last, lS, nbit, Nat.mul_comm j.val, chunkWindows, hl]
  obtain ⟨R,eR,hR,lR⟩ := pippenger_horner B inst scalars points ps hl rep hc width W.val params cb
    S hS j (by omega) init
  refine ⟨R, by simp only [edwards.pippenger_signed, wnaf_bits,
    core.num.Usize.div_ceil, eW, ej, eb, eS, eR, bind_ok], hR, ?_⟩
  rw [lR, chunk_windows_value _ _ hs _ _ params, hl]

theorem rust_vartime_multiscalar_mul_spec {T : Type} (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i)) :
    (edwards.vartime_multiscalar_mul inst scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, edwards.vartime_multiscalar_mul inst scalars points = ok (some R) ∧ OnCurveRust R ∧
        ProjEq (toModelPoint R) (multiScalarPrefix scalars ps scalars.val.length)) := by
  by_cases same : scalars.val.length = points.val.length
  · have sameLen : Slice.len scalars = Slice.len points :=
      UScalar.eq_of_val_eq (by simpa only [Slice.len_val] using same)
    have success : ∃ R, edwards.vartime_multiscalar_mul_equal inst scalars points = ok R ∧
        ∃ hR : OnCurveRust R, rustClass R hR = ∑ i ∈ Finset.range points.val.length,
          ScalarProofs.toNatRust scalars.val[i]! • Classes ps points.val.length hc i := by
      by_cases empty : points.val.length = 0
      · obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
        refine ⟨I, ?_, hI, by simp only [rustClass,lI,pointClass_identity,empty,Finset.sum_range_zero]⟩
        simp only [edwards.vartime_multiscalar_mul_equal, sameLen, massert, ite_true, Slice.len_val, empty, eI, bind_ok]
      · by_cases singleton : points.val.length = 1
        · have readP : (0#usize).val < points.val.length := by rw [singleton]; decide
          have readS : (0#usize).val < scalars.val.length := by rw [same,singleton]; decide
          have readScalar : Slice.index_usize scalars 0#usize = ok scalars.val[0]! :=
            (slice_index_value scalars _ readS).trans
              (congrArg ok (getElem!_pos scalars.val 0 readS).symm)
          obtain ⟨R,eR,hR,lR⟩ := rust_edwards_vartime_mul_scalar_spec (ps 0) scalars.val[0]!
            (hc 0 readP) (hs 0 readS)
          refine ⟨R, ?_, hR, ?_⟩
          · simp only [edwards.vartime_multiscalar_mul_equal, sameLen, massert, ite_true, Slice.len_val, singleton, slice_index_value points _ readP,
              rep _ readP, readScalar, bind_ok]
            exact eR
          · have h := (pointClass_eq (hp := hR.2)
                (hq := scalarAction_onCurve _ (hc 0 readP).2)).mpr lR
            rw [pointClass_scalarAction] at h
            simpa only [singleton, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
              Classes, dite_eq_left (by decide : (0 : Nat) < 1)] using h
        · let n := points.val.length
          have big : 2 ≤ n := by dsimp only [n]; omega
          have nn : points.val.length = (n-2)+2 := by dsimp only [n]; omega
          have size : 2#usize ≤ Slice.len points := by change 2 ≤ (Slice.len points).val; simpa using big
          by_cases small : n ≤ 16
          · obtain ⟨R,eR,hR,lR⟩ := straus_spec inst scalars points ps same small hs rep hc
            have bound : Slice.len points ≤ 16#usize := by change (Slice.len points).val ≤ 16; simpa using small
            exact ⟨R, by simp only [edwards.vartime_multiscalar_mul_equal, sameLen, massert, ite_true, size, bound, ite_true, Slice.len_val, nn, eR, bind_ok],
              hR,lR⟩
          · have big' : 17#usize ≤ Slice.len points := by change 17 ≤ (Slice.len points).val; simp; omega
            have notSmall : ¬ Slice.len points ≤ 16#usize := by
              change ¬ (Slice.len points).val ≤ 16
              simpa using small
            by_cases mid : n ≤ 48
            · have bound : Slice.len points ≤ 48#usize := by
                change (Slice.len points).val ≤ 48
                simpa using mid
              obtain ⟨R,eR,hR,lR⟩ := pippenger_spec 8#usize inst scalars points ps same hs rep hc
                4#usize (Or.inl rfl) (by decide)
              exact ⟨R, by simp only [edwards.vartime_multiscalar_mul_equal, sameLen, massert, ite_true, size, notSmall, big', bound, ite_false, Slice.len_val,
                nn, eR, bind_ok], hR,lR⟩
            · have bound : ¬ Slice.len points ≤ 48#usize := by
                change ¬ (Slice.len points).val ≤ 48
                simpa using mid
              have medium : 49#usize ≤ Slice.len points := by
                change 49 ≤ (Slice.len points).val
                simp
                omega
              by_cases wide : Slice.len points ≤ 128#usize
              · obtain ⟨R,eR,hR,lR⟩ := pippenger_spec 16#usize inst scalars points ps same hs rep hc
                  5#usize (Or.inr (Or.inl rfl)) (by decide)
                exact ⟨R, by simp only [edwards.vartime_multiscalar_mul_equal, sameLen, massert, ite_true,
                  size, notSmall, big', bound, medium, wide, ite_false, Slice.len_val, nn, eR, bind_ok], hR,lR⟩
              · obtain ⟨R,eR,hR,lR⟩ := pippenger_spec 32#usize inst scalars points ps same hs rep hc
                  6#usize (Or.inr (Or.inr rfl)) (by decide)
                exact ⟨R, by simp only [edwards.vartime_multiscalar_mul_equal, sameLen, massert, ite_true,
                  size, notSmall, big', bound, medium, wide, ite_false, Slice.len_val, nn, eR, bind_ok], hR,lR⟩
    obtain ⟨R,eR,hR,lR⟩ := success
    have result : edwards.vartime_multiscalar_mul inst scalars points = ok (some R) := by
      simp only [edwards.vartime_multiscalar_mul, sameLen, bne_self_eq_false,
        Bool.false_eq_true, ite_false, eR, bind_ok]
    refine ⟨?_, fun _ => ⟨R,result,hR,?_⟩⟩
    · rw [result]
      simp [same]
    · rw [same]
      apply (pointClass_eq (hp := hR.2) (hq := multiScalarPrefix_onCurve scalars ps _ hc)).mp
      rw [multiScalarPrefix_class]
      exact lR
  · have notSame : Slice.len scalars ≠ Slice.len points := fun e => same (by
      simpa only [Slice.len_val] using congrArg UScalar.val e)
    simp only [edwards.vartime_multiscalar_mul, ite_eq_left (bne_iff_ne.mpr notSame),
      same, true_iff, false_implies]
    exact ⟨same, trivial⟩

theorem rust_edwards_vartime_multiscalar_mul_spec (scalars : Slice scalar.Scalar) (points : Slice Point)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (hp : ∀ i < points.val.length, OnCurveRust points.val[i]!) :
    (edwards.EdwardsPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, edwards.EdwardsPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        OnCurveRust R ∧ ProjEq (toModelPoint R) (multiScalarSum scalars points)) := by
  exact rust_vartime_multiscalar_mul_spec
    edwards.EdwardsPoint.Insts.Solidus416EdwardsEdwardsRepresentative scalars points
    (fun i => points.val[i]!) hs (fun i hi => by
      change ok points.val[i] = ok points.val[i]!
      rw [getElem!_pos points.val i hi]) hp

/-- Each accumulated window represents a point of the Edwards group. -/
def WindowAccumulator (acc : edwards.PippengerAccumulator) (windows : Nat → EdwardsGroup) : Prop :=
  ∀ w < 104, ∃ h : OnCurveRust acc.sums[w]!, rustClass acc.sums[w]! h = windows w

/-- The signed contributions of one chunk to each streaming Pippenger window. -/
def chunkWindowSums (scalars : Slice scalar.Scalar) (points : Nat → Point) (len : Nat)
    (hc : ∀ i < len, OnCurveRust (points i)) : Nat → EdwardsGroup :=
  chunkWindows scalars (Classes points len hc) 4

/-- Evaluation of the 104 radix-16 windows maintained by the accumulator. -/
def accumulatedSum (windows : Nat → EdwardsGroup) : EdwardsGroup :=
  windowSuffix windows 4 104 0

theorem pippenger_accumulator_new_spec :
    ∃ acc, edwards.PippengerAccumulator.new = ok acc ∧ WindowAccumulator acc (fun _ => 0) := by
  obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
  refine ⟨⟨Array.repeat 104#usize I⟩, by simp only [edwards.PippengerAccumulator.new, eI, bind_ok],
    fun w hw => ?_⟩
  change ∃ h : OnCurveRust (Array.repeat 104#usize I)[w]!,
    rustClass (Array.repeat 104#usize I)[w]! h = 0
  rw [read_repeat _ _ hw]
  exact ⟨hI, (pointClass_eq_of_eq lI hI.2 Edwards.identity_onCurve).trans pointClass_identity⟩

private theorem batch_windows : edwards.BATCH_WINDOWS = ok 104#usize := by
  rw [edwards.BATCH_WINDOWS.eq_def, wnaf_bits, bind_ok]
  rfl

private theorem add_chunk_loop {T : Type} (inst : edwards.EdwardsRepresentative T)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i))
    (old : Nat → EdwardsGroup) (acc : edwards.PippengerAccumulator) (w : Usize)
    (hw : w.val ≤ 104)
    (inv : WindowAccumulator acc (fun k =>
      if k < w.val then old k + chunkWindowSums scalars ps points.val.length hc k else old k)) :
    ∃ out, edwards.PippengerAccumulator.add_chunk_loop inst acc scalars points w = ok out ∧
      WindowAccumulator out (fun k => old k + chunkWindowSums scalars ps points.val.length hc k) := by
  by_cases more : w.val < 104
  · let bit := Usize.ofNat (w.val * 4) (by change _ ≤ 4294967295; omega)
    have eb : w * 4#usize = ok bit := mul_index _ _ _
    obtain ⟨S,eS,hS,lS⟩ := pippenger_window (B := 8#usize) inst scalars points ps hl rep hc
      4#usize bit (Or.inl rfl) (by decide) (by change w.val * 4 < 448; omega) 7#usize (by decide)
    obtain ⟨hW,lW⟩ := inv w.val more
    have lW' : rustClass acc.sums[w.val]! hW = old w.val := by simpa only [lt_self_iff_false, ite_false] using lW
    have lS' : rustClass S hS = chunkWindowSums scalars ps points.val.length hc w.val := by
      simpa only [chunkWindowSums, chunkWindows, hl, show (4#usize).val = 4 from rfl,
        show bit.val = w.val * 4 from rfl, Nat.mul_comm w.val 4] using lS
    obtain ⟨P,eP,hP,lP⟩ := rust_edwards_add_onCurve acc.sums[w.val]! S hW hS
    let j := Usize.ofNat (w.val+1) (by change _ ≤ 4294967295; omega)
    have nj : j.val = w.val+1 := rfl
    have ej : w + 1#usize = ok j := next_index _ _ _
    let updated : edwards.PippengerAccumulator := ⟨acc.sums.set w P⟩
    have next : WindowAccumulator updated (fun k =>
        if k < j.val then old k + chunkWindowSums scalars ps points.val.length hc k else old k) := by
      intro k hk
      change ∃ h : OnCurveRust (acc.sums.set w P)[k]!, rustClass (acc.sums.set w P)[k]! h =
        (if k < j.val then old k + chunkWindowSums scalars ps points.val.length hc k else old k)
      by_cases same : w.val = k
      · subst k
        rw [read_set _ _ _ _ rfl more, ite_eq_left (by omega : w.val < j.val)]
        exact ⟨hP, ((pointClass_eq (hp := hP.2) (hq := Edwards.add_complete hW.2 hS.2)).mpr lP).trans
          ((pointClass_add hW.2 hS.2).trans (congrArg₂ (· + ·) lW' lS'))⟩
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
        simpa only [show (k < j.val) ↔ k < w.val by omega] using inv k hk
    obtain ⟨R,eR,hR⟩ := add_chunk_loop inst scalars points ps hl rep hc old updated j (by omega) next
    refine ⟨R, ?_, hR⟩
    have read : Array.index_mut_usize acc.sums w = ok (acc.sums[w.val]!, acc.sums.set w) := by
      simp only [Array.index_mut_usize, index_ok acc.sums w more, bind_tc_ok]
    unfold edwards.PippengerAccumulator.add_chunk_loop at eR ⊢
    apply loop_next (y := (updated,j)) _ eR
    simp only [edwards.PippengerAccumulator.add_chunk_loop.body, batch_windows, bind_ok,
      show w < 104#usize from more, ite_true, eb, eS, read,
      edwards.EdwardsPoint.Insts.CoreOpsArithAddAssignEdwardsPoint.add_assign, ej, updated]
    change (do
      let ep ← acc.sums[w.val]!.add S
      ok (cont (edwards.PippengerAccumulator.mk (acc.sums.set w ep), j))) = _
    rw [eP, bind_tc_ok]
  · refine ⟨acc, ?_, fun k hk => ?_⟩
    · unfold edwards.PippengerAccumulator.add_chunk_loop
      apply loop_last
      simp only [edwards.PippengerAccumulator.add_chunk_loop.body, batch_windows, bind_ok,
        show ¬ w < 104#usize from more, ite_false]
    · simpa only [ite_eq_left (show k < w.val by omega)] using inv k hk
termination_by 104 - w.val
decreasing_by change 104-(w.val+1) < 104-w.val; omega

theorem pippenger_accumulator_add_chunk_spec {T : Type} (inst : edwards.EdwardsRepresentative T)
    (acc : edwards.PippengerAccumulator) (old : Nat → EdwardsGroup) (hAcc : WindowAccumulator acc old)
    (scalars : Slice scalar.Scalar) (points : Slice T) (ps : Nat → Point)
    (hl : scalars.val.length = points.val.length)
    (rep : ∀ i (hi : i < points.val.length), inst.as_edwards points.val[i] = ok (ps i))
    (hc : ∀ i < points.val.length, OnCurveRust (ps i)) :
    ∃ out, edwards.PippengerAccumulator.add_chunk inst acc scalars points = ok out ∧
      WindowAccumulator out (fun k => old k + chunkWindowSums scalars ps points.val.length hc k) := by
  obtain ⟨R,eR,hR⟩ := add_chunk_loop inst scalars points ps hl rep hc old acc 0#usize (by decide)
    (fun k hk => by simpa only [show (0#usize).val = 0 from rfl, Nat.not_lt_zero, ite_false] using hAcc k hk)
  have sameLen : Slice.len scalars = Slice.len points := UScalar.eq_of_val_eq (by simpa using hl)
  exact ⟨R, by simp only [edwards.PippengerAccumulator.add_chunk, sameLen, massert, ite_true, bind_ok, eR], hR⟩

private theorem finish_loop (acc : edwards.PippengerAccumulator) (windows : Nat → EdwardsGroup)
    (hAcc : WindowAccumulator acc windows) (w : Usize) (hw : w.val ≤ 104)
    (A : Point) (hA : OnCurveRust A) (init : rustClass A hA = windowSuffix windows 4 104 w.val) :
    ∃ R, edwards.PippengerAccumulator.finish_loop acc.sums w A = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = accumulatedSum windows := by
  by_cases zero : w = 0#usize
  · subst w
    exact ⟨A, loop_last rfl, hA, init⟩
  · have nz : w.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    let j := Usize.ofNatCore (w.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.bv.isLt)
    have nj : j.val = w.val-1 := rfl
    have ej : w - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ w.val; omega)
    have jb : j.val < 104 := by omega
    obtain ⟨hS,lS⟩ := hAcc j.val jb
    obtain ⟨P,eP,hP,lP⟩ := merge_window 4#usize (by decide) A acc.sums[j.val]! hA hS
    have next : rustClass P hP = windowSuffix windows 4 104 j.val := by
      rw [lP, init, lS, window_suffix_step _ _ _ _ jb, show j.val+1 = w.val by omega]
      rfl
    obtain ⟨R,eR,hR,lR⟩ := finish_loop acc windows hAcc j (by omega) P hP next
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.PippengerAccumulator.finish_loop at eR ⊢
    apply loop_next (y := (j,P)) _ eR
    simp only [edwards.PippengerAccumulator.finish_loop.body, ite_eq_left (bne_iff_ne.mpr zero),
      ej, index_ok acc.sums j jb, eP, bind_ok]
termination_by w.val
decreasing_by change w.val-1 < w.val; omega

theorem pippenger_accumulator_finish_spec (acc : edwards.PippengerAccumulator)
    (windows : Nat → EdwardsGroup) (hAcc : WindowAccumulator acc windows) :
    ∃ R, edwards.PippengerAccumulator.finish acc = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = accumulatedSum windows := by
  obtain ⟨hA,lA⟩ := hAcc 103 (by decide)
  obtain ⟨R,eR,hR,lR⟩ := finish_loop acc windows hAcc 103#usize (by decide) acc.sums[103]! hA
    (by rw [lA]; exact (window_suffix_last windows 4 103).symm)
  refine ⟨R, ?_, hR, lR⟩
  simp only [edwards.PippengerAccumulator.finish, batch_windows, bind_ok,
    show 104#usize - 1#usize = ok 103#usize from sub_ok _ _ (by decide),
    index_ok acc.sums 103#usize (by decide)]
  exact eR

/-- Each appended chunk adds its Edwards linear combination to the accumulated result. -/
theorem accumulated_sum_add_chunk (scalars : Slice scalar.Scalar) (points : Nat → Point)
    (hc : ∀ i < scalars.val.length, OnCurveRust (points i))
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (old : Nat → EdwardsGroup) :
    accumulatedSum (fun k => old k + chunkWindowSums scalars points scalars.val.length hc k) =
      accumulatedSum old + pointClass (multiScalarPrefix scalars points scalars.val.length)
        (multiScalarPrefix_onCurve scalars points scalars.val.length hc) := by
  have value := chunk_windows_value scalars (Classes points scalars.val.length hc) hs 4 104
    (Or.inl ⟨rfl, rfl⟩)
  rw [multiScalarPrefix_class scalars points scalars.val.length hc, ← value]
  simp only [accumulatedSum, windowSuffix, chunkWindowSums, smul_add, Finset.sum_add_distrib]

end Solidus416Core.EdwardsMSMProofs
