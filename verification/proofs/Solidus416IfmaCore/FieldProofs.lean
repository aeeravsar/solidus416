import Solidus416Core.FieldProofs
import Solidus416IfmaCore.Funs
import Solidus416IfmaCore.FieldArithmetic

/-! Lane projections and refinement of packed field operations. -/

open Aeneas Aeneas.Std Result ControlFlow
open solidus416_ifma solidus416_ifma.portable
open Solidus416Core.FieldProofs (array_ext_of_reads array_write_loop_spec index_ok
  update_ok read_set read_repeat next_index loop_next loop_last)
open Solidus416Math.PrimeP (F residue)
open Solidus416IfmaCore.FieldArithmetic (B)

set_option Elab.async false

namespace Solidus416IfmaCore.FieldProofs

abbrev Limbs := Array U64 8#usize
abbrev Packed (w : Usize) := Array (Array U64 w) 8#usize

def laneDigit {w} (a : Packed w) (lane i : Nat) : Nat := (a[i]!)[lane]!.val

def Valid {w} (a : Packed w) : Prop :=
  ∀ lane < w.val, ∀ i < 8, laneDigit a lane i < B

def laneField {w} (a : Packed w) (lane : Nat) : F :=
  residue (FieldArithmetic.value (laneDigit a lane) 8)

private theorem lanes_read {T : Type} [Inhabited T] {w : Usize} {f : Fin w.val → T}
    (i : Nat) (hi : i < w.val) : (simd.lanes w f)[i]! = f ⟨i, hi⟩ := by
  have h : i < (List.ofFn f).length := by simpa
  simp only [simd.lanes, Array.getElem!_Nat_eq, Array.from_val]
  rw [getElem!_pos (List.ofFn f) i h, List.getElem_ofFn]

private theorem zip_read {w : Usize} (f : U64 → U64 → U64) (a b : Array U64 w)
    (i : Nat) (hi : i < w.val) : (simd.zipLanes f a b)[i]! = f a[i]! b[i]! :=
  lanes_read (w := w) i hi

private theorem zip3_read {w : Usize} (f : U64 → U64 → U64 → U64)
    (a b c : Array U64 w) (i : Nat) (hi : i < w.val) :
    (simd.zip3Lanes f a b c)[i]! = f a[i]! b[i]! c[i]! :=
  lanes_read (w := w) i hi

private def next (i : Usize) (h : i.val < 8) : Usize :=
  Usize.ofNat (i.val + 1) (Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide))

private theorem next_ok (i : Usize) (h : i.val < 8) :
    i + 1#usize = ok (next i h) := next_index _ _ (Nat.le_trans (by change i.val + 1 ≤ 8; omega) (by decide))

private theorem mask_ok : field.MASK = ok 4503599627370495#u64 := by
  unfold field.MASK
  change Std.bind (ok 4503599627370496#u64) _ = _
  rw [bind_ok]
  rfl

private theorem low_digit (x : U64) :
    (x &&& 4503599627370495#u64).val = x.val % B := by
  change x.val &&& (2^52-1) = x.val % 2^52
  exact Nat.and_two_pow_sub_one_eq_mod ..

private def column {w : Usize} (a : Array Limbs w) (i : Nat) : Array U64 w :=
  simd.lanes w fun lane => (a[lane.val]!)[i]!

private def transpose {w : Usize} (a : Array Limbs w) : Packed w :=
  simd.lanes 8#usize fun i => column a i.val

private theorem write_array {T S : Type} [Inhabited T] {n : Usize}
    (body : S → Result (ControlFlow S (Array T n)))
    (state : Array T n → Usize → S) (f : Fin n.val → T)
    (step : ∀ out i (h : i.val < n.val), ∃ j, j.val = i.val + 1 ∧
      body (state out i) = ok (cont (state (out.set i (f ⟨i.val, h⟩)) j)))
    (stop : ∀ out i, n.val ≤ i.val → body (state out i) = ok (done out))
    (out : Array T n) :
    loop body (state out 0#usize) = ok (simd.lanes n f) := by
  let target := simd.lanes n f
  obtain ⟨r, hr, reads⟩ := array_write_loop_spec body state (fun i => target[i]!)
    (fun out i hi => by simpa only [target, lanes_read i.val hi] using step out i hi)
    stop out 0#usize (Nat.zero_le _) (fun _ h => (Nat.not_lt_zero _ h).elim)
  rwa [array_ext_of_reads reads] at hr

local macro "pack_limbs_proof" "[" input:term "," outer:ident "," outerBody:ident "," inner:ident ","
    innerBody:ident "," zero:ident "," splat:ident "," fromArray:ident "," width:term "]" :
    tactic =>
  `(tactic| (
    have inner_spec (i : Usize) (hi : i.val < 8) :
        $inner $input i (Array.repeat $width 0#u64) 0#usize = ok (column $input i.val) := by
      unfold $inner column
      apply write_array
        (fun (out, j) => $innerBody $input i out j) (fun out j => (out, j))
      · intro out j hj
        have h8 : j.val < 8 := Nat.lt_of_lt_of_le hj (by decide)
        refine ⟨next j h8, rfl, ?_⟩
        unfold $innerBody
        simp only [show j < $width from hj, ite_true, index_ok _ j hj,
          index_ok (n := 8#usize) _ i hi, bind_ok, update_ok _ j _ hj, next_ok j h8]
      · intro out j hj
        unfold $innerBody
        simp only [show ¬ j < $width from Nat.not_lt.mpr hj, ite_false]
    have outer_spec :
        $outer $input (Array.repeat 8#usize (Array.repeat $width 0#u64)) 0#usize =
          ok (transpose $input) := by
      unfold $outer transpose
      apply write_array (fun (out, i) => $outerBody $input out i) (fun out i => (out, i))
      · intro out i hi
        refine ⟨next i hi, rfl, ?_⟩
        unfold $outerBody $fromArray
        simp only [show i < 8#usize from hi, ite_true, inner_spec i hi,
          bind_ok, update_ok _ i _ hi, next_ok i hi]
      · intro out i hi
        unfold $outerBody
        simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]
    unfold $zero $splat
    simp only [bind_ok, outer_spec]))

private theorem fe4_pack_limbs_eq (a : Array Limbs 4#usize) :
    field.Fe4.pack_limbs a = ok (transpose a) := by
  unfold field.Fe4.pack_limbs
  pack_limbs_proof [a, field.Fe4.pack_limbs_loop0, field.Fe4.pack_limbs_loop0.body,
    field.Fe4.pack_limbs_loop0_loop0, field.Fe4.pack_limbs_loop0_loop0.body,
    simd.Vec4.ZERO, simd.Vec4.splat, simd.Vec4.from_array, 4#usize]

private theorem fe8_pack_limbs_eq (a : Array Limbs 8#usize) :
    field.Fe8.pack_limbs a = ok (transpose a) := by
  unfold field.Fe8.pack_limbs
  pack_limbs_proof [a, field.Fe8.pack_limbs_loop0, field.Fe8.pack_limbs_loop0.body,
    field.Fe8.pack_limbs_loop0_loop0, field.Fe8.pack_limbs_loop0_loop0.body,
    simd.Vec8.ZERO, simd.Vec8.splat, simd.Vec8.from_array, 8#usize]

private theorem transpose_read {w} (a : Array Limbs w) (lane i : Nat)
    (hl : lane < w.val) (hi : i < 8) : ((transpose a)[i]!)[lane]! = (a[lane]!)[i]! := by
  rw [transpose, lanes_read (w := 8#usize) i hi, column, lanes_read lane hl]

theorem fe4_pack_limbs (a : Array Limbs 4#usize) :
    ∃ r, field.Fe4.pack_limbs a = ok r ∧
      ∀ lane < 4, ∀ i < 8, (r[i]!)[lane]! = (a[lane]!)[i]! :=
  ⟨_, fe4_pack_limbs_eq a, fun lane hl i hi => transpose_read a lane i hl hi⟩

theorem fe8_pack_limbs (a : Array Limbs 8#usize) :
    ∃ r, field.Fe8.pack_limbs a = ok r ∧
      ∀ lane < 8, ∀ i < 8, (r[i]!)[lane]! = (a[lane]!)[i]! :=
  ⟨_, fe8_pack_limbs_eq a, fun lane hl i hi => transpose_read a lane i hl hi⟩

private def selectColumns (a b : Packed 8#usize) (m : simd.Vec8) : field.Fe8 :=
  simd.lanes 8#usize fun i => simd.zip3Lanes simd.selectLane a[i.val]! b[i.val]! m

private theorem fe8_select_eq (a b : field.Fe8) (m : simd.Vec8) :
    field.Fe8.select a b m = ok (selectColumns a b m) := by
  simp only [field.Fe8.select, simd.Vec8.ZERO, simd.Vec8.splat, bind_ok]
  have run :
      field.Fe8.select_loop a b m (Array.repeat 8#usize (Array.repeat 8#usize 0#u64))
        0#usize = ok (selectColumns a b m) := by
    unfold field.Fe8.select_loop selectColumns
    apply write_array (fun (a, b, out, i) => field.Fe8.select_loop.body m a b out i)
      (fun out i => (a, b, out, i))
    · intro out i hi
      refine ⟨next i hi, rfl, ?_⟩
      simp only [field.Fe8.select_loop.body, show i < 8#usize from hi, ite_true, index_ok _ i hi,
        simd.Vec8.select, bind_ok, update_ok _ i _ hi, next_ok i hi]
    · intro out i hi
      simp only [field.Fe8.select_loop.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]
  simp only [run, bind_ok]

private theorem selectLane_zero (a b : U64) : simd.selectLane a b 0#u64 = a := by
  apply UScalar.eq_of_val_eq
  change (a.bv &&& (0#64 ^^^ 18446744073709551615#64) ||| b.bv &&& 0#64).toNat = a.bv.toNat
  rw [BitVec.zero_xor, show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 by rfl,
    BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

private theorem selectLane_ones (a b : U64) :
    simd.selectLane a b 18446744073709551615#u64 = b := by
  apply UScalar.eq_of_val_eq
  change (a.bv &&& (18446744073709551615#64 ^^^ 18446744073709551615#64) |||
      b.bv &&& 18446744073709551615#64).toNat = b.bv.toNat
  rw [BitVec.xor_self, BitVec.and_zero, BitVec.zero_or,
    show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 by rfl, BitVec.and_allOnes]

theorem fe8_select (a b : field.Fe8) (m : simd.Vec8) :
    ∃ r, field.Fe8.select a b m = ok r ∧
      ∀ lane < 8, ∀ i < 8,
        (r[i]!)[lane]! = simd.selectLane (a[i]!)[lane]! (b[i]!)[lane]! m[lane]! := by
  refine ⟨_, fe8_select_eq a b m, fun lane hl i hi => ?_⟩
  rw [selectColumns, lanes_read (w := 8#usize) i hi, zip3_read (w := 8#usize) _ _ _ _ lane hl]

theorem fe8_conditional_swap (a b : field.Fe8) (m : simd.Vec8) :
    ∃ r s, field.Fe8.conditional_swap a b m = ok (r,s) ∧
      ∀ lane < 8, ∀ i < 8,
        (m[lane]! = 0#u64 → (r[i]!)[lane]! = (a[i]!)[lane]! ∧ (s[i]!)[lane]! = (b[i]!)[lane]!) ∧
        (m[lane]! = 18446744073709551615#u64 →
          (r[i]!)[lane]! = (b[i]!)[lane]! ∧ (s[i]!)[lane]! = (a[i]!)[lane]!) := by
  obtain ⟨r, er, hr⟩ := fe8_select a b m
  obtain ⟨s, es, hs⟩ := fe8_select b a m
  refine ⟨r, s, ?_, fun lane hl i hi => ?_⟩
  · simp only [field.Fe8.conditional_swap, er, es, bind_ok]
  · rw [hr lane hl i hi, hs lane hl i hi]
    exact ⟨fun h => by simp only [h, selectLane_zero, and_self],
      fun h => by simp only [h, selectLane_ones, and_self]⟩

/-! ### Carry propagation -/

private def zeros (w : Usize) : Array U64 w := Array.repeat w 0#u64

private def sumWords {w} (a b : Array U64 w) : Array U64 w :=
  simd.zipLanes U64.wrapping_add a b

private def lowWords {w} (a : Array U64 w) : Array U64 w :=
  simd.zipLanes (· &&& ·) a (Array.repeat w 4503599627370495#u64)

private def highWords {w} (a : Array U64 w) : Array U64 w :=
  simd.mapLanes simd.shift52 a

private theorem sumWords_read {w} (a b : Array U64 w) (l : Nat) (hl : l < w.val)
    (h : a[l]!.val + b[l]!.val < 2^64) :
    (sumWords a b)[l]!.val = a[l]!.val + b[l]!.val := by
  rw [sumWords, zip_read _ _ _ l hl]
  change (UScalar.wrapping_add a[l]! b[l]!).val = _
  rw [UScalar.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by simpa only [UScalar.size_def, UScalarTy.U64_numBits_eq] using h)

private theorem lowWords_read {w} (a : Array U64 w) (l : Nat) (hl : l < w.val) :
    (lowWords a)[l]!.val = a[l]!.val % B := by
  rw [lowWords, zip_read _ _ _ l hl, read_repeat _ l hl]
  exact low_digit _

private theorem highWords_read {w} (a : Array U64 w) (l : Nat) (hl : l < w.val) :
    (highWords a)[l]!.val = a[l]!.val / B := by
  rw [highWords, simd.mapLanes, lanes_read (w := w) l hl]
  exact Solidus416Core.FieldProofs.shifted_val _ 52

private def foldWords {w} (a : Packed w) (c : Array U64 w) : Packed w :=
  (a.set 0#usize (sumWords a[0]! c)).set 4#usize (sumWords a[4]! c)

private def clipTop {w} (a : Packed w) : Packed w :=
  a.set 7#usize (lowWords a[7]!)

private def preFoldWords {w} (a : Packed w) : Packed w :=
  foldWords (clipTop a) (highWords a[7]!)

private theorem foldWords_read {w} (a : Packed w) (c : Array U64 w)
    (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8)
    (h : ∀ j < 8, laneDigit a l j + c[l]!.val < 2^64) :
    laneDigit (foldWords a c) l i = FieldArithmetic.fold (laneDigit a l) c[l]!.val i := by
  unfold laneDigit foldWords FieldArithmetic.fold
  by_cases hz : i = 0
  · subst i
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (by decide), read_set _ 0#usize _ 0 rfl (by decide),
      sumWords_read _ _ l hl (h 0 (by decide)), ite_eq_left (Or.inl rfl)]
  · by_cases hf : i = 4
    · subst i
      rw [read_set _ 4#usize _ 4 rfl (by decide), sumWords_read _ _ l hl (h 4 (by decide)),
        ite_eq_left (Or.inr rfl)]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hf),
        Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hz), ite_eq_right (by simp [hz, hf]), Nat.add_zero]

private theorem clipTop_read {w} (a : Packed w) (l : Nat) (hl : l < w.val)
    (i : Nat) :
    laneDigit (clipTop a) l i =
      if i = 7 then laneDigit a l i % B else laneDigit a l i := by
  by_cases hi : i = 7
  · subst i
    unfold laneDigit clipTop
    rw [read_set _ 7#usize _ 7 rfl (by decide), lowWords_read _ l hl, ite_eq_left rfl]
  · unfold laneDigit clipTop
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hi), ite_eq_right hi]

private theorem preFoldWords_read {w} (a : Packed w)
    (ha : ∀ l < w.val, ∀ i < 8, laneDigit a l i < 2^60)
    (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
    laneDigit (preFoldWords a) l i = FieldArithmetic.preFold (laneDigit a l) i := by
  have ht := ha l hl 7 (by decide)
  have hshift : (highWords a[7]!)[l]!.val = laneDigit a l 7 / B := highWords_read _ l hl
  unfold preFoldWords
  rw [foldWords_read _ _ l hl i hi, hshift, FieldArithmetic.preFold, FieldArithmetic.fold,
    FieldArithmetic.fold, clipTop_read a l hl i]
  intro j hj
  rw [clipTop_read a l hl j, hshift]
  have h := ha l hl j hj
  have hq := Nat.div_le_self (laneDigit a l 7) B
  have hr := Nat.mod_le (laneDigit a l j) B
  split <;> omega

private theorem carry_scan {w : Usize} {R : Type} (a : Packed w)
    (body : Packed w × Array U64 w × Usize → Result (ControlFlow
      (Packed w × Array U64 w × Usize) R))
    (finish : Packed w → Array U64 w → R)
    (step : ∀ out c i (hi : i.val < 8),
      let wide := sumWords out[i.val]! c
      body (out, c, i) = ok (cont (out.set i (lowWords wide), highWords wide, next i hi)))
    (stop : ∀ out c i, 8 ≤ i.val → body (out,c,i) = ok (done (finish out c)))
    (ha : ∀ l < w.val, ∀ i < 8, laneDigit a l i < 2^61) :
    ∃ r c, loop body (a, zeros w, 0#usize) = ok (finish r c) ∧
      (∀ l < w.val, ∀ i < 8, laneDigit r l i = FieldArithmetic.digit (laneDigit a l) i) ∧
      ∀ l < w.val, c[l]!.val = FieldArithmetic.carry (laneDigit a l) 8 := by
  have run (out : Packed w) (c : Array U64 w) (i : Usize) (hi : i.val ≤ 8)
      (hc : ∀ l < w.val, c[l]!.val = FieldArithmetic.carry (laneDigit a l) i.val)
      (hb : ∀ l < w.val, c[l]!.val < 1025)
      (pre : ∀ l < w.val, ∀ j < i.val,
        laneDigit out l j = FieldArithmetic.digit (laneDigit a l) j)
      (suffix : ∀ j < 8, i.val ≤ j → out[j]! = a[j]!) :
      ∃ r c', loop body (out, c, i) = ok (finish r c') ∧
        (∀ l < w.val, ∀ j < 8, laneDigit r l j = FieldArithmetic.digit (laneDigit a l) j) ∧
        ∀ l < w.val, c'[l]!.val = FieldArithmetic.carry (laneDigit a l) 8 := by
    generalize he : 8 - i.val = fuel
    induction fuel generalizing out c i with
    | zero =>
      have e : i.val = 8 := by omega
      exact ⟨out, c, loop_last (stop out c i (by omega)),
        by simpa only [e] using pre, by simpa only [e] using hc⟩
    | succ fuel ih =>
      have ilt : i.val < 8 := by omega
      let wide := sumWords out[i.val]! c
      let digit := lowWords wide
      let top := highWords wide
      let advance := next i ilt
      have ea : advance.val = i.val + 1 := rfl
      have hwide (l : Nat) (hl : l < w.val) :
          wide[l]!.val = laneDigit a l i.val + c[l]!.val := by
        unfold wide
        rw [suffix i.val ilt (Nat.le_refl _)]
        exact sumWords_read _ _ l hl (by
          change laneDigit a l i.val + c[l]!.val < 2^64
          have := ha l hl i.val ilt
          have := hb l hl
          omega)
      have top_bound (l : Nat) (hl : l < w.val) : top[l]!.val < 1025 := by
        rw [show top = highWords wide from rfl, highWords_read _ l hl, hwide l hl,
          Nat.div_lt_iff_lt_mul (by decide : 0 < B)]
        have := ha l hl i.val ilt
        have := hb l hl
        simp only [B, Nat.reducePow, Nat.reduceMul]
        omega
      obtain ⟨r, c', er, hr, hc'⟩ := ih (out.set i digit) top advance (by omega)
        (fun l hl => by
          rw [show top = highWords wide from rfl, highWords_read _ l hl, hwide l hl,
            hc l hl, ea, FieldArithmetic.carry])
        top_bound
        (fun l hl j hj => by
          by_cases eq : i.val = j
          · unfold laneDigit
            rw [read_set out i digit j eq (show j < 8 by omega), show digit = lowWords wide from rfl,
              lowWords_read _ l hl, hwide l hl, hc l hl, ← eq]
            rfl
          · unfold laneDigit
            rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
            exact pre l hl j (by omega))
        (fun j hj hnext => by
          rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ j)]
          exact suffix j hj (by omega))
        (by omega)
      exact ⟨r, c', loop_next (step out c i ilt) er, hr, hc'⟩
  refine run a (zeros w) 0#usize (by decide) ?_ ?_ ?_ ?_
  · intro l hl
    rw [zeros, read_repeat _ l hl]
    rfl
  · intro l hl
    rw [zeros, read_repeat _ l hl]
    decide
  · exact fun _ _ j h => (Nat.not_lt_zero j h).elim
  · exact fun _ _ _ => rfl

private theorem reducer {w : Usize} (a : Packed w)
    (first : Packed w → Result (Packed w × Array U64 w))
    (second : Packed w → Result (Packed w))
    (runFirst : ∀ x, (∀ l < w.val, ∀ i < 8, laneDigit x l i < 2^61) →
      ∃ r c, first x = ok (r,c) ∧
        (∀ l < w.val, ∀ i < 8, laneDigit r l i = FieldArithmetic.digit (laneDigit x l) i) ∧
        ∀ l < w.val, c[l]!.val = FieldArithmetic.carry (laneDigit x l) 8)
    (runSecond : ∀ x, (∀ l < w.val, ∀ i < 8, laneDigit x l i < 2^61) →
      ∃ r, second x = ok r ∧
        ∀ l < w.val, ∀ i < 8, laneDigit r l i = FieldArithmetic.digit (laneDigit x l) i)
    (ha : ∀ l < w.val, ∀ i < 8, laneDigit a l i < 2^60) :
    ∃ r, (do
      let (mid, c) ← first (preFoldWords a)
      second (foldWords mid c)) = ok r ∧ Valid r ∧
      ∀ l < w.val, laneField r l = laneField a l := by
  have hp (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :=
    preFoldWords_read a ha l hl i hi
  obtain ⟨mid, c, em, hm, hc⟩ := runFirst (preFoldWords a)
    (fun l hl i hi => hp l hl i hi ▸ (FieldArithmetic.preFold_bound _ (ha l hl)).1 i hi)
  have md (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
      laneDigit mid l i = FieldArithmetic.digit (FieldArithmetic.preFold (laneDigit a l)) i := by
    rw [hm l hl i hi]
    exact FieldArithmetic.digit_congr (fun j hj => hp l hl j (by omega))
  have ct (l : Nat) (hl : l < w.val) :
      c[l]!.val = FieldArithmetic.carry (FieldArithmetic.preFold (laneDigit a l)) 8 := by
    rw [hc l hl]
    exact FieldArithmetic.carry_congr (hp l hl)
  have cb (l : Nat) (hl : l < w.val) : c[l]!.val ≤ 1 :=
    ct l hl ▸ FieldArithmetic.first_carry_le_one _ (ha l hl)
  have mb (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
      laneDigit mid l i < B :=
    md l hl i hi ▸ FieldArithmetic.digit_lt _ _
  have folded (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
      laneDigit (foldWords mid c) l i = FieldArithmetic.secondPass (laneDigit a l) i := by
    rw [foldWords_read _ _ l hl i hi, FieldArithmetic.fold, md l hl i hi, ct l hl]
    · rfl
    · intro j hj
      have := mb l hl j hj
      have := cb l hl
      simp only [B, Nat.reducePow] at *
      omega
  obtain ⟨r, er, hr⟩ := runSecond (foldWords mid c) (fun l hl i hi => by
    rw [folded l hl i hi, FieldArithmetic.secondPass, FieldArithmetic.fold]
    have := mb l hl i hi
    rw [md l hl i hi] at this
    have ht := FieldArithmetic.first_carry_le_one _ (ha l hl)
    simp only [B, Nat.reducePow] at *
    split <;> omega)
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [em, bind_ok]
    exact er
  · intro l hl i hi
    rw [hr l hl i hi]
    exact FieldArithmetic.digit_lt _ _
  · intro l hl
    unfold laneField
    rw [FieldArithmetic.value_congr (b := FieldArithmetic.digit (FieldArithmetic.secondPass
      (laneDigit a l))) (fun i hi => (hr l hl i hi).trans
        (FieldArithmetic.digit_congr (fun j hj => folded l hl j (by omega))))]
    exact FieldArithmetic.carry_reduce_residue _ (ha l hl)

private theorem index8_ok {T : Type} [Inhabited T] (a : Array T 8#usize)
    (i : Usize) (hi : i.val < 8) : a.index_usize i = ok a[i.val]! :=
  index_ok a i hi

private theorem update8_ok {T : Type} (a : Array T 8#usize) (i : Usize)
    (x : T) (hi : i.val < 8) : a.update i x = ok (a.set i x) :=
  update_ok a i x hi

private theorem get4_after0 {T : Type} [Inhabited T] (a : Array T 8#usize) (x : T) :
    (a.set 0#usize x)[(4#usize : Usize).val]! = a[(4#usize : Usize).val]! :=
  Array.getElem!_Nat_set_ne _ _ _ _ (by decide)

local macro "carry_step_proof" "[" body:ident "," add:ident "," andOp:ident "," shr:ident "]" :
    tactic =>
  `(tactic| (
    intro out c i hi
    unfold $body $add $andOp $shr sumWords lowWords highWords
    simp only [show i < 8#usize from hi, ite_true, index8_ok _ i hi, update8_ok _ i _ hi,
      next_ok i hi, bind_ok]
    rfl))

local macro "carry_reducer_proof" "[" input:term "," bound:term "," width:term "," run:ident ","
    first:ident "," firstBody:ident "," second:ident "," secondBody:ident ","
    add:ident "," andOp:ident "," shr:ident "," zero:ident "," splat:ident "]" : tactic =>
  `(tactic| (
    let mask := Array.repeat $width 4503599627370495#u64
    let carry0 := zeros $width
    have fst (x : Packed $width) (h : ∀ l < ($width : Usize).val, ∀ i < 8,
        laneDigit x l i < 2^61) :
        ∃ (r : Packed $width) (c : Array U64 $width), $first x mask carry0 0#usize = ok (r,c) ∧
          (∀ l < ($width : Usize).val, ∀ i < 8,
            laneDigit r l i = FieldArithmetic.digit (laneDigit x l) i) ∧
          ∀ l < ($width : Usize).val, c[l]!.val = FieldArithmetic.carry (laneDigit x l) 8 := by
      unfold $first
      apply carry_scan x (fun (out,c,i) => $firstBody mask out c i) Prod.mk
      · carry_step_proof [$firstBody, $add, $andOp, $shr]
      · intro out c i hi
        unfold $firstBody
        simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]
      · exact h
    have snd (x : Packed $width) (h : ∀ l < ($width : Usize).val, ∀ i < 8,
        laneDigit x l i < 2^61) :
        ∃ r, $second x mask carry0 0#usize = ok r ∧
          ∀ l < ($width : Usize).val, ∀ i < 8,
            laneDigit r l i = FieldArithmetic.digit (laneDigit x l) i := by
      have ex : ∃ (r : Packed $width) (c : Array U64 $width), $second x mask carry0 0#usize = ok r ∧
          (∀ l < ($width : Usize).val, ∀ i < 8,
            laneDigit r l i = FieldArithmetic.digit (laneDigit x l) i) ∧
          ∀ l < ($width : Usize).val, c[l]!.val = FieldArithmetic.carry (laneDigit x l) 8 := by
        unfold $second
        apply carry_scan x (fun (out,c,i) => $secondBody mask out c i) (fun out _ => out)
        · carry_step_proof [$secondBody, $add, $andOp, $shr]
        · intro out c i hi
          unfold $secondBody
          simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]
        · exact h
      obtain ⟨r, _, er, hr, _⟩ := ex
      exact ⟨r, er, hr⟩
    obtain ⟨r, er, hv, hr⟩ := reducer $input
      (fun x => $first x mask carry0 0#usize) (fun x => $second x mask carry0 0#usize) fst snd $bound
    refine ⟨r, ?_, hv, hr⟩
    unfold $run
    rw [mask_ok, bind_ok]
    unfold $zero $splat $add $andOp $shr
    simp only [index8_ok _ 7#usize (by decide), index8_ok _ 0#usize (by decide),
      index8_ok _ 4#usize (by decide), update8_ok _ 7#usize _ (by decide),
      update8_ok _ 0#usize _ (by decide), update8_ok _ 4#usize _ (by decide), bind_ok, get4_after0, Aeneas.Std.bind_pure]
    simp only [mask, carry0, zeros, preFoldWords, foldWords, clipTop, sumWords,
      lowWords, highWords] at er
    exact er))

set_option maxHeartbeats 60000 in
theorem fe4_carry_reduce (a : field.Fe4)
    (ha : ∀ l < 4, ∀ i < 8, laneDigit a l i < 2^60) :
    ∃ r, field.Fe4.carry_reduce_u64 a = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l := by
  carry_reducer_proof [a, ha, 4#usize, field.Fe4.carry_reduce_u64,
    field.Fe4.carry_reduce_u64_loop0, field.Fe4.carry_reduce_u64_loop0.body,
    field.Fe4.carry_reduce_u64_loop1, field.Fe4.carry_reduce_u64_loop1.body,
    simd.Vec4.add, simd.Vec4.and, simd.Vec4.shr52, simd.Vec4.ZERO, simd.Vec4.splat]

set_option maxHeartbeats 60000 in
theorem fe8_carry_reduce (a : field.Fe8)
    (ha : ∀ l < 8, ∀ i < 8, laneDigit a l i < 2^60) :
    ∃ r, field.Fe8.carry_reduce_u64 a = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l := by
  carry_reducer_proof [a, ha, 8#usize, field.Fe8.carry_reduce_u64,
    field.Fe8.carry_reduce_u64_loop0, field.Fe8.carry_reduce_u64_loop0.body,
    field.Fe8.carry_reduce_u64_loop1, field.Fe8.carry_reduce_u64_loop1.body,
    simd.Vec8.add, simd.Vec8.and, simd.Vec8.shr52, simd.Vec8.ZERO, simd.Vec8.splat]

/-! ### Addition and doubling -/

private def addColumns {w} (a b : Packed w) : Packed w :=
  simd.lanes 8#usize fun i => sumWords a[i.val]! b[i.val]!

private theorem addColumns_read {w} (a b : Packed w) (ha : Valid a) (hb : Valid b)
    (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
    laneDigit (addColumns a b) l i = laneDigit a l i + laneDigit b l i := by
  unfold addColumns laneDigit
  rw [lanes_read (w := 8#usize) i hi]
  apply sumWords_read
  · exact hl
  · have h₁ := ha l hl i hi
    have h₂ := hb l hl i hi
    change laneDigit a l i + laneDigit b l i < 2^64
    simp only [B, Nat.reducePow] at h₁ h₂
    omega

local macro "add_columns_proof" "[" lhs:term "," rhs:term "," body:ident "," add:ident "]" :
    tactic =>
  `(tactic| (
    unfold addColumns
    apply write_array (fun (a,b,out,i) => $body a b out i)
      (fun out i => ($lhs,$rhs,out,i))
    · intro out i hi
      refine ⟨next i hi, rfl, ?_⟩
      unfold $body $add sumWords
      simp only [show i < 8#usize from hi, ite_true, index8_ok _ i hi, update8_ok _ i _ hi,
        next_ok i hi, bind_ok]
    · intro out i hi
      unfold $body
      simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]))

private theorem add_refines {w} (a b : Packed w) (ha : Valid a) (hb : Valid b)
    (reduce : Packed w → Result (Packed w))
    (reduceSpec : ∀ x, (∀ l < w.val, ∀ i < 8, laneDigit x l i < 2^60) →
      ∃ r, reduce x = ok r ∧ Valid r ∧ ∀ l < w.val, laneField r l = laneField x l) :
    ∃ r, reduce (addColumns a b) = ok r ∧ Valid r ∧
      ∀ l < w.val, laneField r l = laneField a l + laneField b l := by
  obtain ⟨r, er, hr, hf⟩ := reduceSpec (addColumns a b) (fun l hl i hi => by
    rw [addColumns_read a b ha hb l hl i hi]
    have h₁ := ha l hl i hi
    have h₂ := hb l hl i hi
    simp only [B, Nat.reducePow] at h₁ h₂
    omega)
  refine ⟨r, er, hr, fun l hl => ?_⟩
  rw [hf l hl]
  unfold laneField
  rw [FieldArithmetic.value_congr (addColumns_read a b ha hb l hl),
    FieldArithmetic.value_add, Solidus416Math.PrimeP.res_add]

theorem fe4_add (a b : field.Fe4) (ha : Valid a) (hb : Valid b) :
    ∃ r, field.Fe4.add a b = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l + laneField b l := by
  obtain ⟨r, er, hv, hr⟩ := add_refines a b ha hb _ fe4_carry_reduce
  have h :
      field.Fe4.add_loop a b (Array.repeat 8#usize (zeros 4#usize)) 0#usize =
        ok (addColumns a b) := by
    unfold field.Fe4.add_loop
    add_columns_proof [a, b, field.Fe4.add_loop.body, simd.Vec4.add]
  refine ⟨r, ?_, hv, hr⟩
  simp only [zeros] at h
  simpa only [field.Fe4.add, simd.Vec4.ZERO, simd.Vec4.splat, h, bind_ok] using er

theorem fe8_add (a b : field.Fe8) (ha : Valid a) (hb : Valid b) :
    ∃ r, field.Fe8.add a b = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l + laneField b l := by
  obtain ⟨r, er, hv, hr⟩ := add_refines a b ha hb _ fe8_carry_reduce
  have h :
      field.Fe8.add_loop a b (Array.repeat 8#usize (zeros 8#usize)) 0#usize =
        ok (addColumns a b) := by
    unfold field.Fe8.add_loop
    add_columns_proof [a, b, field.Fe8.add_loop.body, simd.Vec8.add]
  refine ⟨r, ?_, hv, hr⟩
  simp only [zeros] at h
  simpa only [field.Fe8.add, simd.Vec8.ZERO, simd.Vec8.splat, h, bind_ok] using er

theorem fe4_double (a : field.Fe4) (ha : Valid a) :
    ∃ r, field.Fe4.double a = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l + laneField a l :=
  fe4_add a a ha ha

theorem fe8_double (a : field.Fe8) (ha : Valid a) :
    ∃ r, field.Fe8.double a = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l + laneField a l :=
  fe8_add a a ha ha

/-! ### In-place masking and transposition -/

private theorem inplace_array {T : Type} [Inhabited T] {n : Usize}
    (body : Array T n × Usize → Result (ControlFlow (Array T n × Usize) (Array T n)))
    (f : Nat → T → T)
    (step : ∀ out i, i.val < n.val →
      ∃ j, j.val = i.val + 1 ∧
        body (out, i) = ok (cont (out.set i (f i.val out[i.val]!), j)))
    (stop : ∀ out i, n.val ≤ i.val → body (out, i) = ok (done out))
    (a : Array T n) :
    ∃ r, loop body (a, 0#usize) = ok r ∧ ∀ j < n.val, r[j]! = f j a[j]! := by
  have run (out : Array T n) (i : Usize) (hi : i.val ≤ n.val)
      (pre : ∀ j < i.val, out[j]! = f j a[j]!)
      (after : ∀ j < n.val, i.val ≤ j → out[j]! = a[j]!) :
      ∃ r, loop body (out, i) = ok r ∧ ∀ j < n.val, r[j]! = f j a[j]! := by
    generalize hm : n.val - i.val = m
    induction m generalizing out i with
    | zero =>
      exact ⟨out, loop_last (stop out i (by omega)), fun j hj => pre j (by omega)⟩
    | succ m ih =>
      have ilt : i.val < n.val := by omega
      obtain ⟨k, hk, ek⟩ := step out i ilt
      obtain ⟨r, er, hr⟩ := ih (out.set i (f i.val out[i.val]!)) k (by omega)
        (fun j hj => by
          by_cases eq : i.val = j
          · rw [read_set out i _ j eq (by omega), eq, after j (by omega) (by omega)]
          · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
            exact pre j (by omega))
        (fun j hj hge => by
          rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ j)]
          exact after j hj (by omega))
        (by omega)
      exact ⟨r, loop_next ek er, hr⟩
  exact run a 0#usize (Nat.zero_le _) (fun j h => (Nat.not_lt_zero j h).elim)
    (fun _ _ _ => rfl)

local macro "mask_pack_proof" "[" input:term "," packLimbs:ident "," width:term ","
    pack:ident "," run:ident "," body:ident "," splat:ident "," andOp:ident "]" : tactic =>
  `(tactic| (
    have hrun : ∃ r,
        $run (transpose $input) (Array.repeat $width 4503599627370495#u64) 0#usize = ok r ∧
          ∀ i < 8, r[i]! = lowWords (transpose $input)[i]! := by
      unfold $run
      apply inplace_array (fun (a,i) => $body (Array.repeat $width 4503599627370495#u64) a i)
        (fun _ c => lowWords c)
      · intro out i hi
        have h8 : i.val < 8 := hi
        refine ⟨next i h8, rfl, ?_⟩
        unfold $body $andOp lowWords
        simp only [show i < 8#usize from h8, ite_true, index8_ok _ i h8, update8_ok _ i _ h8,
          next_ok i h8, bind_ok]
      · intro out i hi
        unfold $body
        simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]
    obtain ⟨r, er, hr⟩ := hrun
    refine ⟨r, ?_, fun l hl i hi => ?_⟩
    · unfold $pack
      have ep := $packLimbs $input
      rw [ep, bind_ok, mask_ok, bind_ok]
      unfold $splat
      rw [bind_ok]
      exact er
    · unfold laneDigit
      rw [hr i hi, lowWords_read (w := $width) _ l hl, transpose_read $input l i hl hi]))

theorem fe4_pack (a : Array Limbs 4#usize) :
    ∃ r, field.Fe4.pack a = ok r ∧
      ∀ l < 4, ∀ i < 8, laneDigit r l i = (a[l]!)[i]!.val % B := by
  mask_pack_proof [a, fe4_pack_limbs_eq, 4#usize, field.Fe4.pack,
    field.Fe4.pack_loop, field.Fe4.pack_loop.body, simd.Vec4.splat, simd.Vec4.and]

theorem fe8_pack (a : Array Limbs 8#usize) :
    ∃ r, field.Fe8.pack a = ok r ∧
      ∀ l < 8, ∀ i < 8, laneDigit r l i = (a[l]!)[i]!.val % B := by
  mask_pack_proof [a, fe8_pack_limbs_eq, 8#usize, field.Fe8.pack,
    field.Fe8.pack_loop, field.Fe8.pack_loop.body, simd.Vec8.splat, simd.Vec8.and]

theorem fe8_select_fields (a b : field.Fe8) (m : simd.Vec8)
    (ha : Valid a) (hb : Valid b)
    (hm : ∀ l < 8, m[l]! = 0#u64 ∨ m[l]! = 18446744073709551615#u64) :
    ∃ r, field.Fe8.select a b m = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = if m[l]! = 0#u64 then laneField a l else laneField b l := by
  obtain ⟨r, er, hr⟩ := fe8_select a b m
  have digits (l : Nat) (hl : l < 8) (i : Nat) (hi : i < 8) :
      laneDigit r l i = if m[l]! = 0#u64 then laneDigit a l i else laneDigit b l i := by
    unfold laneDigit
    rw [hr l hl i hi]
    rcases hm l hl with h | h
    · simp only [h, selectLane_zero, ite_true]
    · rw [h, selectLane_ones, ite_eq_right (by decide)]
  refine ⟨r, er, ?_, fun l hl => ?_⟩
  · intro l hl i hi
    rw [digits l hl i hi]
    split
    · exact ha l hl i hi
    · exact hb l hl i hi
  · split
    · rename_i h
      unfold laneField
      rw [FieldArithmetic.value_congr (fun i hi => (digits l hl i hi).trans (ite_eq_left h))]
    · rename_i h
      unfold laneField
      rw [FieldArithmetic.value_congr (fun i hi => (digits l hl i hi).trans (ite_eq_right h))]

theorem fe8_swap_fields (a b : field.Fe8) (m : simd.Vec8) (ha : Valid a) (hb : Valid b)
    (hm : ∀ l < 8, m[l]! = 0#u64 ∨ m[l]! = 18446744073709551615#u64) :
    ∃ r s, field.Fe8.conditional_swap a b m = ok (r,s) ∧ Valid r ∧ Valid s ∧
      ∀ l < 8,
        (laneField r l, laneField s l) =
          if m[l]! = 0#u64 then (laneField a l, laneField b l) else (laneField b l, laneField a l) := by
  obtain ⟨r, er, vr, lr⟩ := fe8_select_fields a b m ha hb hm
  obtain ⟨s, es, vs, ls⟩ := fe8_select_fields b a m hb ha hm
  refine ⟨r, s, by simp only [field.Fe8.conditional_swap, er, es, bind_ok], vr, vs, ?_⟩
  intro l hl
  rw [lr l hl, ls l hl]
  split <;> rfl

private theorem unpack_columns {w : Usize} (a : Packed w)
    (body : Packed w × Array Limbs w × Usize →
      Result (ControlFlow (Packed w × Array Limbs w × Usize) (Array Limbs w)))
    (step : ∀ out i (hi : i.val < 8), ∃ r,
      body (a,out,i) = ok (cont (a,r,next i hi)) ∧
        ∀ l < w.val, r[l]! = (out[l]!).set i (a[i.val]!)[l]!)
    (stop : ∀ out i, 8 ≤ i.val → body (a,out,i) = ok (done out))
    (initial : Array Limbs w) :
    ∃ r, loop body (a,initial,0#usize) = ok r ∧
      ∀ l < w.val, ∀ i < 8, (r[l]!)[i]! = (a[i]!)[l]! := by
  have run (out : Array Limbs w) (i : Usize) (hi : i.val ≤ 8)
      (pre : ∀ l < w.val, ∀ j < i.val, (out[l]!)[j]! = (a[j]!)[l]!) :
      ∃ r, loop body (a,out,i) = ok r ∧
        ∀ l < w.val, ∀ j < 8, (r[l]!)[j]! = (a[j]!)[l]! := by
    generalize hm : 8 - i.val = m
    induction m generalizing out i with
    | zero =>
      exact ⟨out, loop_last (stop out i (by omega)), fun l hl j hj => pre l hl j (by omega)⟩
    | succ m ih =>
      have ilt : i.val < 8 := by omega
      obtain ⟨s, es, hs⟩ := step out i ilt
      let k := next i ilt
      have hk : k.val = i.val + 1 := rfl
      obtain ⟨r, er, hr⟩ := ih s k (by omega) (fun l hl j hj => by
        rw [hs l hl]
        by_cases eq : i.val = j
        · rw [read_set (out[l]!) i _ j eq (show j < 8 by omega), eq]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
          exact pre l hl j (by omega)) (by omega)
      exact ⟨r, loop_next es er, hr⟩
  exact run initial 0#usize (by decide) (fun _ _ j h => (Nat.not_lt_zero j h).elim)

local macro "unpack_proof" "[" input:term "," width:term "," run:ident "," outer:ident ","
    outerBody:ident "," inner:ident "," innerBody:ident "," toArray:ident "]" : tactic =>
  `(tactic| (
    have column_spec (i : Usize) (hi : i.val < 8) (col : Array U64 $width)
        (a : Array Limbs $width) :
        ∃ r, $inner a i col 0#usize = ok r ∧
          ∀ l < ($width : Usize).val, r[l]! = (a[l]!).set i col[l]! := by
      unfold $inner
      apply inplace_array (fun (a,j) => $innerBody i col a j)
        (fun l row => row.set i col[l]!)
      · intro out j hj
        have hl : j.val < 8 := Nat.lt_of_lt_of_le hj (by decide)
        refine ⟨next j hl, rfl, ?_⟩
        unfold $innerBody Array.index_mut_usize
        simp only [show j < $width from hj, ite_true, index_ok _ j hj,
          update8_ok _ i _ hi, next_ok j hl, bind_ok, bind_tc_eq, Aeneas.Std.bind_assoc]
        rfl
      · intro out j hj
        unfold $innerBody
        simp only [show ¬ j < $width from Nat.not_lt.mpr hj, ite_false]
    unfold $run $outer
    apply unpack_columns $input (fun (a,out,i) => $outerBody a out i)
    · intro out i hi
      obtain ⟨r, er, hr⟩ := column_spec i hi ($input)[i.val]! out
      refine ⟨r, ?_, hr⟩
      unfold $outerBody $toArray
      simp only [show i < 8#usize from hi, ite_true, index8_ok _ i hi, er, next_ok i hi, bind_ok]
    · intro out i hi
      unfold $outerBody
      simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]))

theorem fe4_unpack (a : field.Fe4) :
    ∃ r, field.Fe4.unpack a = ok r ∧ ∀ l < 4, ∀ i < 8, (r[l]!)[i]! = (a[i]!)[l]! := by
  unpack_proof [a, 4#usize, field.Fe4.unpack, field.Fe4.unpack_loop0, field.Fe4.unpack_loop0.body,
    field.Fe4.unpack_loop0_loop0, field.Fe4.unpack_loop0_loop0.body, simd.Vec4.to_array]

theorem fe8_unpack (a : field.Fe8) :
    ∃ r, field.Fe8.unpack a = ok r ∧ ∀ l < 8, ∀ i < 8, (r[l]!)[i]! = (a[i]!)[l]! := by
  unpack_proof [a, 8#usize, field.Fe8.unpack, field.Fe8.unpack_loop0, field.Fe8.unpack_loop0.body,
    field.Fe8.unpack_loop0_loop0, field.Fe8.unpack_loop0_loop0.body, simd.Vec8.to_array]

/-! ### Subtraction and negation -/

def modulusWords : Limbs :=
  Array.make 8#usize [4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64,
    4503599627370495#u64, 4503599627370494#u64, 4503599627370495#u64,
    4503599627370495#u64, 4503599627370495#u64]

theorem modulus_ok : field.MODULUS = ok modulusWords := by
  rw [field.MODULUS.eq_def, mask_ok, bind_ok]
  change Std.bind (ok 4503599627370494#u64) _ = _
  rw [bind_ok]
  rfl

theorem modulus_read (i : Nat) (hi : i < 8) :
    modulusWords[i]!.val = FieldArithmetic.modulusDigit i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def twiceModulus (i : Nat) : U64 :=
  UScalar.wrapping_mul 2#u64 modulusWords[i]!

private theorem twice_fits (i : Nat) (hi : i < 8) :
    (2#u64 : U64).val * modulusWords[i]!.val < 2^UScalarTy.U64.numBits := by
  rw [modulus_read i hi]
  change 2 * FieldArithmetic.modulusDigit i < 2^64
  unfold FieldArithmetic.modulusDigit
  split <;> decide

private theorem twiceModulus_ok (i : Usize) (hi : i.val < 8) :
    2#u64 * modulusWords[i.val]! = ok (twiceModulus i.val) := by
  have h := twice_fits i.val hi
  rw [Solidus416Core.FieldProofs.mul_ok _ _ h, twiceModulus,
    Solidus416Core.FieldProofs.wrapping_mul_exact _ _ h]

private theorem twiceModulus_value (i : Nat) (hi : i < 8) :
    (twiceModulus i).val = 2 * FieldArithmetic.modulusDigit i := by
  unfold twiceModulus
  rw [Solidus416Core.FieldProofs.wrapping_mul_exact _ _ (twice_fits i hi)]
  change 2 * modulusWords[i]!.val = _
  rw [modulus_read i hi]

private def subColumns {w} (a b : Packed w) : Packed w :=
  simd.lanes 8#usize fun i =>
    simd.zipLanes U64.wrapping_sub
      (sumWords a[i.val]! (Array.repeat w (twiceModulus i.val))) b[i.val]!

private theorem subColumns_read {w} (a b : Packed w) (ha : Valid a) (hb : Valid b)
    (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
    laneDigit (subColumns a b) l i =
      laneDigit a l i + 2 * FieldArithmetic.modulusDigit i - laneDigit b l i := by
  let v := sumWords a[i]! (Array.repeat w (twiceModulus i))
  have h₁ := ha l hl i hi
  have h₂ := hb l hl i hi
  have hv : v[l]!.val = laneDigit a l i + 2 * FieldArithmetic.modulusDigit i := by
    unfold v
    rw [sumWords_read _ _ l hl]
    · rw [read_repeat _ l hl, twiceModulus_value i hi]
      rfl
    · rw [read_repeat _ l hl, twiceModulus_value i hi]
      change laneDigit a l i + 2 * FieldArithmetic.modulusDigit i < 2^64
      unfold FieldArithmetic.modulusDigit
      simp only [B, Nat.reducePow] at h₁
      split <;> simp only [B, Nat.reducePow, Nat.reduceSub] <;> omega
  have hs : (b[i]!)[l]!.val ≤ v[l]!.val := by
    rw [hv]
    change laneDigit b l i ≤ _
    unfold FieldArithmetic.modulusDigit
    simp only [B, Nat.reducePow] at h₂
    split <;> simp only [B, Nat.reducePow, Nat.reduceSub] <;> omega
  unfold laneDigit subColumns
  rw [lanes_read (w := 8#usize) i hi, zip_read _ _ _ l hl]
  change (UScalar.wrapping_sub v[l]! (b[i]!)[l]!).val = _
  rw [Solidus416Core.FieldProofs.wrapping_sub_exact _ _ hs, hv]
  rfl

local macro "sub_columns_proof" "[" lhs:term "," rhs:term "," body:ident ","
    splat:ident "," add:ident "," sub:ident "]" : tactic =>
  `(tactic| (
    unfold subColumns
    apply write_array (fun (a,b,out,i) => $body a b out i)
      (fun out i => ($lhs,$rhs,out,i))
    · intro out i hi
      refine ⟨next i hi, rfl, ?_⟩
      unfold $body $splat $add $sub sumWords
      simp only [show i < 8#usize from hi, ite_true, index8_ok _ i hi, modulus_ok, bind_ok,
        twiceModulus_ok i hi, update8_ok _ i _ hi, next_ok i hi]
    · intro out i hi
      unfold $body
      simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]))

private theorem sub_refines {w} (a b : Packed w) (ha : Valid a) (hb : Valid b)
    (reduce : Packed w → Result (Packed w))
    (reduceSpec : ∀ x, (∀ l < w.val, ∀ i < 8, laneDigit x l i < 2^60) →
      ∃ r, reduce x = ok r ∧ Valid r ∧ ∀ l < w.val, laneField r l = laneField x l) :
    ∃ r, reduce (subColumns a b) = ok r ∧ Valid r ∧
      ∀ l < w.val, laneField r l = laneField a l - laneField b l := by
  obtain ⟨r, er, hr, hf⟩ := reduceSpec (subColumns a b) (fun l hl i hi => by
    rw [subColumns_read a b ha hb l hl i hi]
    have h := ha l hl i hi
    simp only [B, Nat.reducePow] at h
    unfold FieldArithmetic.modulusDigit
    split <;> simp only [B, Nat.reducePow, Nat.reduceSub] <;> omega)
  refine ⟨r, er, hr, fun l hl => ?_⟩
  rw [hf l hl]
  unfold laneField
  rw [FieldArithmetic.value_congr (subColumns_read a b ha hb l hl)]
  exact FieldArithmetic.subtraction_residue _ _ (hb l hl)

theorem fe4_sub (a b : field.Fe4) (ha : Valid a) (hb : Valid b) :
    ∃ r, field.Fe4.sub a b = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l - laneField b l := by
  obtain ⟨r, er, hv, hr⟩ := sub_refines a b ha hb _ fe4_carry_reduce
  have h :
      field.Fe4.sub_loop a b (Array.repeat 8#usize (Array.repeat 4#usize 0#u64)) 0#usize =
        ok (subColumns a b) := by
    unfold field.Fe4.sub_loop
    sub_columns_proof [a, b, field.Fe4.sub_loop.body, simd.Vec4.splat, simd.Vec4.add, simd.Vec4.sub]
  refine ⟨r, ?_, hv, hr⟩
  simpa only [field.Fe4.sub, simd.Vec4.ZERO, simd.Vec4.splat, h, bind_ok] using er

theorem fe8_sub (a b : field.Fe8) (ha : Valid a) (hb : Valid b) :
    ∃ r, field.Fe8.sub a b = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l - laneField b l := by
  obtain ⟨r, er, hv, hr⟩ := sub_refines a b ha hb _ fe8_carry_reduce
  have h :
      field.Fe8.sub_loop a b (Array.repeat 8#usize (Array.repeat 8#usize 0#u64)) 0#usize =
        ok (subColumns a b) := by
    unfold field.Fe8.sub_loop
    sub_columns_proof [a, b, field.Fe8.sub_loop.body, simd.Vec8.splat, simd.Vec8.add, simd.Vec8.sub]
  refine ⟨r, ?_, hv, hr⟩
  simpa only [field.Fe8.sub, simd.Vec8.ZERO, simd.Vec8.splat, h, bind_ok] using er

private def packedZero (w : Usize) : Packed w :=
  Array.repeat 8#usize (Array.repeat w 0#u64)

private theorem packedZero_digit (w : Usize) (l : Nat) (hl : l < w.val)
    (i : Nat) (hi : i < 8) : laneDigit (packedZero w) l i = 0 := by
  unfold laneDigit packedZero
  rw [read_repeat _ i (show i < (8#usize : Usize).val from hi), read_repeat _ l hl]
  rfl

private theorem packedZero_valid (w : Usize) : Valid (packedZero w) := by
  intro l hl i hi
  rw [packedZero_digit w l hl i hi]
  decide

private theorem packedZero_field (w : Usize) (l : Nat) (hl : l < w.val) :
    laneField (packedZero w) l = 0 := by
  unfold laneField
  rw [FieldArithmetic.value_congr (fun i hi => packedZero_digit w l hl i hi)]
  rfl

theorem fe8_zero : ∃ r, field.Fe8.ZERO = ok r ∧ Valid r ∧ ∀ l < 8, laneField r l = 0 := by
  exact ⟨packedZero 8#usize, by
    simp only [field.Fe8.ZERO.eq_def, simd.Vec8.ZERO, simd.Vec8.splat, bind_ok, packedZero],
    packedZero_valid _, fun l hl => packedZero_field 8#usize l hl⟩

theorem fe4_neg (a : field.Fe4) (ha : Valid a) :
    ∃ r, field.Fe4.neg a = ok r ∧ Valid r ∧ ∀ l < 4, laneField r l = -laneField a l := by
  obtain ⟨r, er, hv, hf⟩ := fe4_sub (packedZero 4#usize) a (packedZero_valid _) ha
  refine ⟨r, ?_, hv, fun l hl => ?_⟩
  · simpa only [field.Fe4.neg, simd.Vec4.ZERO, simd.Vec4.splat, bind_ok, packedZero] using er
  · rw [hf l hl, packedZero_field 4#usize l hl]
    rw [Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommMonoid.zero_add]

theorem fe8_neg (a : field.Fe8) (ha : Valid a) :
    ∃ r, field.Fe8.neg a = ok r ∧ Valid r ∧ ∀ l < 8, laneField r l = -laneField a l := by
  obtain ⟨r, er, hv, hf⟩ := fe8_sub (packedZero 8#usize) a (packedZero_valid _) ha
  refine ⟨r, ?_, hv, fun l hl => ?_⟩
  · simpa only [field.Fe8.neg, simd.Vec8.ZERO, simd.Vec8.splat, bind_ok, packedZero] using er
  · rw [hf l hl, packedZero_field 8#usize l hl]
    rw [Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommMonoid.zero_add]

/-! ### Multiplication by a 32-bit word -/

private def splatU32 (w : Usize) (k : U32) : Array U64 w :=
  Array.repeat w (core.convert.num.FromU64U32.from k)

private def mulSmallLow {w} (c a : Array U64 w) (k : U32) : Array U64 w :=
  simd.zip3Lanes simd.madd52Low c a (splatU32 w k)

private def mulSmallHigh {w} (a : Array U64 w) (k : U32) : Array U64 w :=
  simd.zip3Lanes simd.madd52High (zeros w) a (splatU32 w k)

private theorem lowSmall_read {w} (a c : Array U64 w) (k : U32) (l : Nat)
    (hl : l < w.val) (ha : a[l]!.val < B) (hc : c[l]!.val < 2^32) :
    (mulSmallLow c a k)[l]!.val = a[l]!.val * k.val % B + c[l]!.val := by
  have hk : k.val < 2^32 := k.bv.isLt
  have hk' : k.val < B := by simp only [B, Nat.reducePow] at *; omega
  rw [mulSmallLow, zip3_read _ _ _ _ l hl, splatU32, read_repeat _ l hl]
  change (c[l]!.val + ((a[l]!.val % B) *
      ((core.convert.num.FromU64U32.from k).val % B)) % B) % 2^64 = _
  rw [core.convert.num.FromU64U32.from_val_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk']
  have hm := Nat.mod_lt (a[l]!.val * k.val) (show 0 < B by decide)
  rw [Nat.mod_eq_of_lt (by simp only [B, Nat.reducePow] at *; omega), Nat.add_comm]

private theorem highSmall_read {w} (a : Array U64 w) (k : U32) (l : Nat)
    (hl : l < w.val) (ha : a[l]!.val < B) :
    (mulSmallHigh a k)[l]!.val = a[l]!.val * k.val / B ∧
      (mulSmallHigh a k)[l]!.val < 2^32 := by
  have hk : k.val < 2^32 := k.bv.isLt
  have hk' : k.val < B := by simp only [B, Nat.reducePow] at *; omega
  have hm : a[l]!.val * k.val / B < 2^32 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B)]
    have h' : (B - 1) * (2^32 - 1) < 2^32 * B := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) h'
  have eq : (mulSmallHigh a k)[l]!.val = a[l]!.val * k.val / B := by
    rw [mulSmallHigh, zip3_read _ _ _ _ l hl, zeros, splatU32, read_repeat _ l hl,
      read_repeat _ l hl]
    change (0 + ((a[l]!.val % B) *
        ((core.convert.num.FromU64U32.from k).val % B)) / B) % 2^64 = _
    rw [core.convert.num.FromU64U32.from_val_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk',
      Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨eq, eq ▸ hm⟩

private theorem mulSmallLoop {w} (a : Packed w) (k : U32) (ha : Valid a)
    (body : Packed w × Packed w × Array U64 w × Usize →
      Result (ControlFlow (Packed w × Packed w × Array U64 w × Usize) (Packed w × Array U64 w)))
    (step : ∀ out c i (hi : i.val < 8),
      body (a,out,c,i) = ok (cont (a, out.set i (mulSmallLow c a[i.val]! k),
        mulSmallHigh a[i.val]! k, next i hi)))
    (stop : ∀ out c i, 8 ≤ i.val → body (a,out,c,i) = ok (done (out,c))) :
    ∃ r c, loop body (a,packedZero w,zeros w,0#usize) = ok (r,c) ∧
      (∀ l < w.val, ∀ i < 8, laneDigit r l i =
        FieldArithmetic.productDigit (fun j => laneDigit a l j * k.val) i) ∧
      ∀ l < w.val, c[l]!.val = FieldArithmetic.productCarry (fun j => laneDigit a l j * k.val) 8 ∧
        c[l]!.val < 2^32 := by
  have run (out : Packed w) (c : Array U64 w) (i : Usize) (hi : i.val ≤ 8)
      (hc : ∀ l < w.val, c[l]!.val =
        FieldArithmetic.productCarry (fun j => laneDigit a l j * k.val) i.val ∧ c[l]!.val < 2^32)
      (pre : ∀ l < w.val, ∀ j < i.val,
        laneDigit out l j = FieldArithmetic.productDigit (fun j => laneDigit a l j * k.val) j) :
      ∃ r c', loop body (a,out,c,i) = ok (r,c') ∧
        (∀ l < w.val, ∀ j < 8, laneDigit r l j =
          FieldArithmetic.productDigit (fun j => laneDigit a l j * k.val) j) ∧
        ∀ l < w.val, c'[l]!.val =
          FieldArithmetic.productCarry (fun j => laneDigit a l j * k.val) 8 ∧ c'[l]!.val < 2^32 := by
    generalize hm : 8 - i.val = m
    induction m generalizing out c i with
    | zero =>
      have e : i.val = 8 := by omega
      exact ⟨out, c, loop_last (stop out c i (by omega)),
        by simpa only [e] using pre, by simpa only [e] using hc⟩
    | succ m ih =>
      have ilt : i.val < 8 := by omega
      let j := next i ilt
      have ej : j.val = i.val + 1 := rfl
      let low := mulSmallLow c a[i.val]! k
      let high := mulSmallHigh a[i.val]! k
      obtain ⟨r, c', er, hr, hcarry⟩ := ih (out.set i low) high j (by omega)
        (fun l hl => by
          rw [ej, FieldArithmetic.productCarry]
          exact highSmall_read _ k l hl (ha l hl i.val ilt))
        (fun l hl n hn => by
          by_cases eq : i.val = n
          · unfold laneDigit
            rw [read_set out i low n eq (show n < 8 by omega), ← eq]
            change (mulSmallLow c a[i.val]! k)[l]!.val = _
            rw [lowSmall_read _ _ k l hl (ha l hl i.val ilt) (hc l hl).2, (hc l hl).1]
            rfl
          · unfold laneDigit
            rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
            exact pre l hl n (by omega))
        (by omega)
      exact ⟨r, c', loop_next (step out c i ilt) er, hr, hcarry⟩
  refine run _ _ 0#usize (by decide) ?_ ?_
  · intro l hl
    rw [zeros, read_repeat _ l hl]
    exact ⟨rfl, by decide⟩
  · exact fun _ _ i hi => (Nat.not_lt_zero i hi).elim

private theorem mulSmall_refines {w} (a : Packed w) (k : U32) (ha : Valid a) (r : Packed w) (c : Array U64 w)
    (hd : ∀ l < w.val, ∀ i < 8, laneDigit r l i =
      FieldArithmetic.productDigit (fun j => laneDigit a l j * k.val) i)
    (hc : ∀ l < w.val, c[l]!.val = FieldArithmetic.productCarry
        (fun j => laneDigit a l j * k.val) 8 ∧ c[l]!.val < 2^32)
    (reduce : Packed w → Result (Packed w))
    (reduceSpec : ∀ x, (∀ l < w.val, ∀ i < 8, laneDigit x l i < 2^60) →
      ∃ out, reduce x = ok out ∧ Valid out ∧ ∀ l < w.val, laneField out l = laneField x l) :
    ∃ out, reduce (foldWords r c) = ok out ∧ Valid out ∧
      ∀ l < w.val, laneField out l = laneField a l * residue k.val := by
  have digits_bound (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
      laneDigit r l i < B + 2^32 := by
    rw [hd l hl i hi, FieldArithmetic.productDigit]
    have hm := Nat.mod_lt (laneDigit a l i * k.val) (show 0 < B by decide)
    cases i with
    | zero => simp only [FieldArithmetic.productCarry, Nat.add_zero]; omega
    | succ i =>
      rw [FieldArithmetic.productCarry]
      have hk : k.val < 2^32 := k.bv.isLt
      have hb : laneDigit a l i * k.val / B < 2^32 := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B)]
        have hx := ha l hl i (by omega)
        have bound : (B-1)*(2^32-1) < 2^32*B := by decide
        exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) bound
      omega
  have fold (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8) :
      laneDigit (foldWords r c) l i = FieldArithmetic.fold
        (FieldArithmetic.productDigit (fun j => laneDigit a l j * k.val))
        (FieldArithmetic.productCarry (fun j => laneDigit a l j * k.val) 8) i := by
    rw [foldWords_read r c l hl i hi, FieldArithmetic.fold, FieldArithmetic.fold,
      hd l hl i hi, (hc l hl).1]
    intro j hj
    have hx := digits_bound l hl j hj
    have hy := (hc l hl).2
    simp only [B, Nat.reducePow] at hx hy
    omega
  obtain ⟨out, eo, ho, hf⟩ := reduceSpec (foldWords r c) (fun l hl i hi => by
    rw [foldWords_read r c l hl i hi]
    · have hx := digits_bound l hl i hi
      have hy := (hc l hl).2
      unfold FieldArithmetic.fold
      simp only [B, Nat.reducePow] at hx hy
      split <;> omega
    · intro j hj
      have hx := digits_bound l hl j hj
      have hy := (hc l hl).2
      simp only [B, Nat.reducePow] at hx hy
      omega)
  refine ⟨out, eo, ho, fun l hl => ?_⟩
  rw [hf l hl]
  unfold laneField
  rw [FieldArithmetic.value_congr (fold l hl), FieldArithmetic.product_fold_residue,
    FieldArithmetic.value_mul, Solidus416Math.PrimeP.res_mul]

local macro "mul_small_proof" "[" input:term "," factor:term "," valid:term "," width:term ","
    run:ident "," scan:ident "," body:ident "," reduce:term "," reduceSpec:term ","
    splat:ident "," zero:ident "," lo:ident "," hiOp:ident "," add:ident "]" : tactic =>
  `(tactic| (
    have hloop : ∃ (r : Packed $width) (c : Array U64 $width),
        $scan (zeros $width) $input (splatU32 $width $factor)
          (packedZero $width) (zeros $width) 0#usize = ok (r,c) ∧
        (∀ l < ($width : Usize).val, ∀ i < 8, laneDigit r l i =
          FieldArithmetic.productDigit (fun j => laneDigit $input l j * ($factor).val) i) ∧
        ∀ l < ($width : Usize).val, c[l]!.val = FieldArithmetic.productCarry
          (fun j => laneDigit $input l j * ($factor).val) 8 ∧ c[l]!.val < 2^32 := by
      unfold $scan
      apply mulSmallLoop $input $factor $valid
        (fun (a,out,c,i) => $body (zeros $width) (splatU32 $width $factor) a out c i)
      · intro out c i hi
        unfold $body $lo $hiOp mulSmallLow mulSmallHigh
        simp only [show i < 8#usize from hi, ite_true, index8_ok _ i hi, update8_ok _ i _ hi,
          bind_ok, next_ok i hi]
      · intro out c i hi
        unfold $body
        simp only [show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]
    obtain ⟨r, c, er, hd, hc⟩ := hloop
    obtain ⟨out, eo, hv, hf⟩ :=
      mulSmall_refines $input $factor $valid r c hd hc $reduce $reduceSpec
    refine ⟨out, ?_, hv, hf⟩
    unfold $run $zero $splat $add
    simp only [zeros, splatU32, packedZero] at er
    simp only [lift, bind_ok, er]
    change (do
      let v ← Array.index_usize r 0#usize
      let a ← Array.update r 0#usize (sumWords v c)
      let u ← Array.index_usize a 4#usize
      let b ← Array.update a 4#usize (sumWords u c)
      ($reduce) b) = ok out
    simp only [index8_ok _ 0#usize (by decide), index8_ok _ 4#usize (by decide),
      update8_ok _ 0#usize _ (by decide), update8_ok _ 4#usize _ (by decide), bind_ok, get4_after0]
    unfold foldWords at eo
    exact eo))

theorem fe4_mul_small (a : field.Fe4) (k : U32) (ha : Valid a) :
    ∃ r, field.Fe4.mul_small a k = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l * residue k.val := by
  mul_small_proof [a, k, ha, 4#usize, field.Fe4.mul_small, field.Fe4.mul_small_loop,
    field.Fe4.mul_small_loop.body, field.Fe4.carry_reduce_u64, fe4_carry_reduce,
    simd.Vec4.splat, simd.Vec4.ZERO, simd.Vec4.madd52lo, simd.Vec4.madd52hi, simd.Vec4.add]

theorem fe8_mul_small (a : field.Fe8) (k : U32) (ha : Valid a) :
    ∃ r, field.Fe8.mul_small a k = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l * residue k.val := by
  mul_small_proof [a, k, ha, 8#usize, field.Fe8.mul_small, field.Fe8.mul_small_loop,
    field.Fe8.mul_small_loop.body, field.Fe8.carry_reduce_u64, fe8_carry_reduce,
    simd.Vec8.splat, simd.Vec8.ZERO, simd.Vec8.madd52lo, simd.Vec8.madd52hi, simd.Vec8.add]

end Solidus416IfmaCore.FieldProofs
