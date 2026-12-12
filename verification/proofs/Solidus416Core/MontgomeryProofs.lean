import Solidus416Core.EdwardsBaseProofs
import Solidus416Core.MathlibBridge
import Solidus416Math.Montgomery

/-! Refinement of the MIR extracted from `montgomery.rs`. -/

open Aeneas Aeneas.Std Result ControlFlow
open Solidus416Math (p n)
open Solidus416Math.PrimeP (F residue toLEBytes_leBytes)
open solidus416 solidus416.field

namespace Solidus416Core.MontgomeryProofs

open Solidus416Core.FieldProofs Solidus416Core.FieldCompleteProofs
open Solidus416Math.Montgomery (MPoint mU mMul clamp416 ladder_step LadderState ladderRound
  ladderRounds finishLadder invF x416 x416_spec)

export Solidus416Core.FieldProofs (toByteVector vector_byte)

set_option exponentiation.threshold 512

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem rust_ladder_step_spec (x1 x2 z2 x3 z3 : FieldElement)
    (hx1 : ValidRust x1) (hx2 : ValidRust x2) (hz2 : ValidRust z2)
    (hx3 : ValidRust x3) (hz3 : ValidRust z3) :
    ∃ r, montgomery.ladder_step x1 x2 z2 x3 z3 = ok r ∧
      ValidRust r.1 ∧ ValidRust r.2.1 ∧ ValidRust r.2.2.1 ∧ ValidRust r.2.2.2 ∧
      (toField r.1, toField r.2.1, toField r.2.2.1, toField r.2.2.2) =
        ladder_step (toField x1) (toField x2) (toField z2) (toField x3) (toField z3) := by
  obtain ⟨a, ea, ha, la⟩ := rust_add_spec x2 z2 hx2 hz2
  obtain ⟨aa, eaa, haa, laa⟩ := rust_square_spec a ha
  obtain ⟨b, eb, hb, lb⟩ := rust_sub_spec x2 z2 hx2 hz2
  obtain ⟨bb, ebb, hbb, lbb⟩ := rust_square_spec b hb
  obtain ⟨e, ee, he, le⟩ := rust_sub_spec aa bb haa hbb
  obtain ⟨c, ec, hc, lc⟩ := rust_add_spec x3 z3 hx3 hz3
  obtain ⟨d, ed, hd, ld⟩ := rust_sub_spec x3 z3 hx3 hz3
  obtain ⟨da, eda, hda, lda⟩ := rust_mul_spec d a hd ha
  obtain ⟨cb, ecb, hcb, lcb⟩ := rust_mul_spec c b hc hb
  obtain ⟨sum, esum, hsum, lsum⟩ := rust_add_spec da cb hda hcb
  obtain ⟨x3', ex3', hx3', lx3'⟩ := rust_square_spec sum hsum
  obtain ⟨diff, ediff, hdiff, ldiff⟩ := rust_sub_spec da cb hda hcb
  obtain ⟨ds, eds, hds, lds⟩ := rust_square_spec diff hdiff
  obtain ⟨z3', ez3', hz3', lz3'⟩ := rust_mul_spec x1 ds hx1 hds
  obtain ⟨x2', ex2', hx2', lx2'⟩ := rust_mul_spec aa bb haa hbb
  obtain ⟨a24e, ea24e, ha24e, la24e⟩ := rust_mul_small_spec e he 44875#u32
  obtain ⟨total, etotal, htotal, ltotal⟩ := rust_add_spec aa a24e haa ha24e
  obtain ⟨z2', ez2', hz2', lz2'⟩ := rust_mul_spec e total he htotal
  refine ⟨(x2', z2', x3', z3'), ?_, hx2', hz2', hx3', hz3', ?_⟩
  · simp only [montgomery.ladder_step, rust_add_ref_trait, rust_sub_ref_trait, rust_mul_ref_trait,
      rust_add_trait, rust_sub_trait, rust_mul_trait, ea, eaa, eb, ebb, ee, ec, ed, eda, ecb,
      esum, ex3', ediff, eds, ez3', ex2', ea24e, etotal, ez2', bind_ok]
  · have a24 (x : F) : x * residue (44875#u32).val = 44875*x :=
      Lean.Grind.CommSemiring.mul_comm x 44875
    simp only [ladder_step, Solidus416Math.Montgomery.a24, lx2', lz2', lx3', lz3', ltotal, la24e, a24, lds, ldiff, lsum,
      lda, lcb, le, laa, lbb, la, lb, lc, ld]

def clampArray (a : Array U8 52#usize) : Array U8 52#usize :=
  let low := a.set 0#usize (a[0]! &&& 252#u8)
  low.set 51#usize (low[51]! ||| 128#u8)

private theorem bytes_split (a : Array U8 52#usize) :
    bytesToNat a =
      a[0]!.val + 256 * leDigits 256 50 (fun i => a[i+1]!.val) + 2^408 * a[51]!.val := by
  change a[0]!.val + 256 * leDigits 256 (50+1) (fun i => a[i+1]!.val) = _
  rw [leDigits_append 256 50 1]
  change a[0]!.val + 256 * (leDigits 256 50 (fun i => a[i+1]!.val) +
    256^50 * (a[51]!.val + 256*0)) = _
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]
  rfl

private theorem clamp_byte_values (x : Fin 256) :
    x.val &&& 252 = 4*(x.val/4) ∧ x.val ||| 128 = 128 + x.val % 128 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (4 : Nat) = 2^2 by decide, Nat.testBit_two_pow_mul,
      Nat.testBit_div_two_pow,
      show (252 : Nat) = 2^2*(2^6-1) by decide, Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow_sub_one]
    by_cases hlo : 2 ≤ i
    · rw [decide_eq_true hlo, Bool.true_and, Nat.sub_add_cancel hlo, Bool.true_and]
      by_cases hhi : i < 8
      · simp only [decide_eq_true (by omega : i - 2 < 6), Bool.and_true]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))]
        rfl
    · simp only [decide_eq_false hlo, Bool.false_and, Bool.and_false]
  · apply Nat.eq_of_testBit_eq
    intro i
    have hm := Nat.mod_lt x.val (by decide : 0 < 2^7)
    rw [show (128 : Nat) = 2^7 by decide, Nat.testBit_or, Nat.testBit_two_pow]
    conv_rhs => rw [show 2^7 + x.val % 2^7 = 2^7 * 1 + x.val % 2^7 by omega]
    rw [Nat.testBit_two_pow_mul_add 1 hm]
    by_cases h : i < 7
    · simp only [ite_eq_left h, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and,
        decide_eq_false (show 7 ≠ i by omega), Bool.or_false]
    · rw [ite_eq_right h]
      by_cases he : 7 = i
      · subst i
        simp only [Nat.sub_self, Nat.testBit_one_zero, decide_true, Bool.or_true]
      · have hhi : 8 ≤ i := by omega
        have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (by decide : 0 < 2) hhi))
        have h1 := Nat.testBit_lt_two_pow
          (Nat.one_lt_two_pow (by omega : i - 7 ≠ 0))
        rw [hz, h1, decide_eq_false he]
        rfl

theorem clamp_array (a : Array U8 52#usize) :
    bytesToNat (clampArray a) = clamp416 (bytesToNat a) := by
  have interior : ∀ i < 50, (clampArray a)[i+1]!.val = a[i+1]!.val := by
    intro i hi
    unfold clampArray
    rw [Array.getElem!_Nat_set_ne _ 51#usize (i+1) _ (by change 51 ≠ i+1; omega),
      Array.getElem!_Nat_set_ne _ 0#usize (i+1) _ (by change 0 ≠ i+1; omega)]
  have low : (clampArray a)[0]!.val = 4*(a[0]!.val/4) := by
    unfold clampArray
    rw [Array.getElem!_Nat_set_ne _ 51#usize 0 _ (by decide), read_set _ 0#usize _ 0 rfl (by decide)]
    exact (clamp_byte_values ⟨a[0]!.val,a[0]!.bv.isLt⟩).1
  have high : (clampArray a)[51]!.val = 128 + a[51]!.val % 128 := by
    unfold clampArray
    rw [read_set _ 51#usize _ 51 rfl (by decide), Array.getElem!_Nat_set_ne _ 0#usize 51 _ (by decide)]
    exact (clamp_byte_values ⟨a[51]!.val,a[51]!.bv.isLt⟩).2
  rw [bytes_split (clampArray a), leDigits_congr 256 50 interior, low, high, bytes_split a]
  have hm := leDigits_lt 256 50 (fun i => a[i+1]!.val) (by decide) (fun i _ => a[i+1]!.bv.isLt)
  have h0 : a[0]!.val < 256 := a[0]!.bv.isLt
  unfold clamp416
  simp only [Nat.reducePow, Nat.mul_add, Nat.reduceMul] at *
  omega

theorem clamp_bits (scalar : Array U8 52#usize) (i : Nat) (hi : i < 416) :
    (bytesToNat (clampArray scalar)).testBit i =
      if i < 2 then false else if i = 415 then true else (bytesToNat scalar).testBit i := by
  rw [clamp_array, clamp416]
  by_cases e : i = 415
  · subst i
    have hlow : 4 * ((bytesToNat scalar % 2^415)/4) < 2^415 :=
      (Nat.mul_div_le _ _).trans_lt (Nat.mod_lt _ (by decide))
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlow]
    rfl
  · have hlt : i < 415 := by omega
    rw [Nat.testBit_two_pow_add_gt hlt]
    change ((2^2) * ((bytesToNat scalar % 2^415)/2^2)).testBit i = _
    rw [Nat.testBit_two_pow_mul]
    by_cases low : i < 2
    · simp only [low, ite_true, decide_eq_false (Nat.not_le.mpr low), Bool.false_and]
    · have hi₂ : 2 ≤ i := Nat.le_of_not_lt low
      rw [decide_eq_true hi₂, Bool.true_and, Nat.testBit_div_two_pow,
        Nat.sub_add_cancel hi₂, Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and,
        ite_eq_right low, ite_eq_right e]

private theorem scalar_bit (k : Array U8 52#usize) (t : Nat) (ht : t < 416) :
    (bytesToNat k).testBit t = k[t/8]!.val.testBit (t%8) := by
  let j := t/8
  let rem := t%8
  let read := fun i : Nat => k[i]!.val
  have hj : j < 52 := by dsimp [j]; omega
  have rem_lt : rem < 8 := Nat.mod_lt _ (by decide)
  have exponent : t = rem + 8*j := by dsimp [rem,j]; omega
  have prefix_lt := leDigits_lt 256 j read (by decide) (fun i _ => k[i]!.bv.isLt)
  have split : bytesToNat k = leDigits 256 j read +
      256^j * leDigits 256 (52-j) (fun i => read (j+i)) := by
    exact (congrArg (fun n => leDigits 256 n read) (show 52 = j+(52-j) by omega)).trans
      (leDigits_append 256 j (52-j) read)
  have get : (bytesToNat k / 2^(8*j)) % 256 = k[j]!.val := by
    rw [Nat.pow_mul, show 2^8 = 256 by decide, split,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 256)),
      Nat.div_eq_of_lt prefix_lt, Nat.zero_add, show 52-j = (51-j)+1 by omega, leDigits,
      Nat.add_mul_mod_self_left, Nat.add_zero, Nat.mod_eq_of_lt (show k[j]!.val < 256 from k[j]!.bv.isLt)]
  calc
    (bytesToNat k).testBit t = (bytesToNat k / 2^(8*j)).testBit rem := by rw [Nat.testBit_div_two_pow, ← exponent]
    _ = ((bytesToNat k / 2^(8*j)) % 256).testBit rem := by
      rw [show 256 = 2^8 by decide, Nat.testBit_mod_two_pow, decide_eq_true rem_lt, Bool.true_and]
    _ = _ := by rw [get]

def choiceOf (bit : Bool) : U8 := if bit then 1#u8 else 0#u8

private theorem xor_choice (a b : Bool) :
    choiceOf a ^^^ choiceOf b = choiceOf (a != b) := by cases a <;> cases b <;> rfl

private theorem swap_choice (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) (c : Bool) :
    subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable a b (choiceOf c) =
      ok (if c then (b, a) else (a, b)) := by
  obtain ⟨r, er, _, _, h0, h1⟩ := rust_conditional_swap_spec a b (choiceOf c) ha hb
  cases c
  · exact er.trans (congrArg ok (h0 rfl))
  · exact er.trans (congrArg ok (h1 rfl))

private theorem bit_choice (k : Array U8 52#usize) (t : Usize) (ht : t.val < 416) :
    ∃ shifted, k[t.val / 8]! >>> (Usize.ofNat (t.val % 8) (by
        exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))) (by decide))) =
        ok shifted ∧
      (shifted &&& 1#u8) = choiceOf ((bytesToNat k).testBit t.val) := by
  let sh := Usize.ofNat (t.val % 8) (by
    exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))) (by decide))
  have hsh : sh.val < 8 := Nat.mod_lt _ (by decide)
  let byte := k[t.val/8]!
  let shifted : U8 := ⟨byte.bv >>> sh.val⟩
  have es : byte >>> sh = ok shifted := by
    change UScalar.shiftRight byte sh.val = _
    simp only [UScalar.shiftRight, show sh.val < UScalarTy.U8.numBits from hsh, ite_true]
    rfl
  refine ⟨shifted, es, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [scalar_bit k _ ht, choiceOf, Nat.testBit_eq_decide_div_mod_eq]
  change (shifted.val &&& 1) = (if decide (byte.val / 2^sh.val % 2 = 1) then 1#u8 else 0#u8).val
  rw [Nat.and_one_is_mod, show shifted.val = byte.val / 2^sh.val from shifted_val byte sh.val]
  by_cases h : byte.val / 2^sh.val % 2 = 1
  · simp only [h, decide_true, ite_true]
    rfl
  · simp only [Nat.mod_two_ne_one.mp h]
    rfl

private abbrev Coordinates := FieldElement × FieldElement × FieldElement × FieldElement

private def validCoordinates (s : Coordinates) : Prop :=
  ValidRust s.1 ∧ ValidRust s.2.1 ∧ ValidRust s.2.2.1 ∧ ValidRust s.2.2.2

private def modelState (s : Coordinates) (b : Bool) : LadderState :=
  ⟨toField s.1, toField s.2.1, toField s.2.2.1, toField s.2.2.2, b⟩

private theorem rust_ladder_loop (k : Array U8 52#usize) (x1 : FieldElement) (hx1 : ValidRust x1)
    (remaining : Nat) (t : Usize) (ht : remaining ≤ 416) (he : t.val = remaining)
    (s : Coordinates) (hs : validCoordinates s) (b : Bool) :
    ∃ r : Coordinates, ∃ bit : Bool,
      montgomery.ladder_loop k x1 ⟨s.1⟩ ⟨s.2.1⟩ ⟨s.2.2.1⟩ ⟨s.2.2.2⟩ (choiceOf b) t =
        ok (⟨r.1⟩, ⟨r.2.1⟩, ⟨r.2.2.1⟩, ⟨r.2.2.2⟩, choiceOf bit) ∧
      validCoordinates r ∧
      modelState r bit = ladderRounds (bytesToNat k) (toField x1) remaining (modelState s b) := by
  induction remaining generalizing t s b with
  | zero =>
    have hz : t = 0#usize := UScalar.eq_of_val_eq he
    refine ⟨s, b, ?_, hs, rfl⟩
    unfold montgomery.ladder_loop
    apply loop_last
    simp +zetaHave only [montgomery.ladder_loop.body, hz, bne_self_eq_false, Bool.false_eq_true, ite_false]
  | succ n ih =>
    have ht0 : t ≠ 0#usize := fun h => Nat.noConfusion (he.symm.trans (congrArg UScalar.val h))
    let j : Usize := UScalar.ofNatCore (t.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) t.bv.isLt)
    have jv : j.val = n := by change t.val - 1 = n; omega
    have et : t - 1#usize = ok j := sub_ok t 1#usize (by change 1 ≤ t.val; omega)
    have hj : j.val < 416 := by omega
    let idx := Usize.ofNat (j.val / 8) (by exact Nat.le_trans (by omega : j.val / 8 ≤ 52) (by decide))
    let rem := Usize.ofNat (j.val % 8) (by
      exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))) (by decide))
    have idxv : idx.val = j.val / 8 := rfl
    have ediv : j >>> 3#i32 = ok idx := by
      change UScalar.shiftRight_IScalar .. = _
      simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight,
        show (3#i32).val ≥ 0 by decide, show (3#i32).toNat = 3 by decide,
        show 3 < UScalarTy.Usize.numBits by
          change 3 < System.Platform.numBits
          have := System.Platform.le_numBits
          omega, ite_true]
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      exact shifted_val j 3
    have erem : (j &&& 7#usize) = rem := by
      apply UScalar.eq_of_val_eq
      exact Nat.and_two_pow_sub_one_eq_mod j.val 3
    obtain ⟨shifted, es, bs⟩ := bit_choice k j hj
    let bit := (bytesToNat k).testBit j.val
    let sw := b != bit
    let sx := if sw then (s.2.2.1, s.1) else (s.1, s.2.2.1)
    let sz := if sw then (s.2.2.2, s.2.1) else (s.2.1, s.2.2.2)
    have ex : subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.1 s.2.2.1 (choiceOf sw) = ok sx :=
      swap_choice s.1 s.2.2.1 hs.1 hs.2.2.1 sw
    have ez : subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.2.1 s.2.2.2 (choiceOf sw) = ok sz :=
      swap_choice s.2.1 s.2.2.2 hs.2.1 hs.2.2.2 sw
    have vs : ValidRust sx.1 ∧ ValidRust sz.1 ∧ ValidRust sx.2 ∧ ValidRust sz.2 := by
      cases h : sw
      · simpa only [sx, sz, h, Bool.false_eq_true, ite_false, validCoordinates] using hs
      · exact (by simpa only [sx, sz, h, ite_true] using
          (show ValidRust s.2.2.1 ∧ ValidRust s.2.2.2 ∧ ValidRust s.1 ∧ ValidRust s.2.1 from
          ⟨hs.2.2.1, hs.2.2.2, hs.1, hs.2.1⟩))
    obtain ⟨s', e', h2, hz2, h3, hz3, limbs⟩ :=
      rust_ladder_step_spec x1 sx.1 sz.1 sx.2 sz.2 hx1 vs.1 vs.2.1 vs.2.2.1 vs.2.2.2
    obtain ⟨r, rb, er, vr, mr⟩ := ih j (by omega) jv s' ⟨h2, hz2, h3, hz3⟩ bit
    have swap_model :
        modelState s' bit = ladderRound (toField x1) (modelState s b) bit := by
      unfold ladderRound
      have h := congrArg
        (fun r : F × F × F × F =>
          (⟨r.1, r.2.1, r.2.2.1, r.2.2.2, bit⟩ : LadderState)) limbs
      cases e : b != bit <;> simpa only [modelState, LadderState.cswap,
        sx, sz, sw, e, Bool.false_eq_true, ite_false, ite_true] using h
    refine ⟨r, rb, ?_, vr, ?_⟩
    · unfold montgomery.ladder_loop at er ⊢
      apply loop_next (y := (⟨s'.1⟩, ⟨s'.2.1⟩, ⟨s'.2.2.1⟩, ⟨s'.2.2.2⟩, choiceOf bit, j)) _ er
      have hread : idx.val < 52 := by omega
      have hs' : k[idx.val]! >>> rem = ok shifted := by simpa only [idxv, rem] using es
      have bs' : (shifted &&& 1#u8) = choiceOf bit := bs
      have xor : choiceOf b ^^^ choiceOf bit = choiceOf sw := xor_choice b bit
      have cond : (t != 0#usize) = true := bne_iff_ne.mpr ht0
      simp +zetaHave only [montgomery.ladder_loop.body, ite_eq_left cond, et, ediv, index_ok k idx hread,
        erem, hs', lift, bind_ok, bs', xor, subtle.Choice.Insts.CoreConvertFromU8.from,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      change (do
        let x ← subtle.ConditionallySelectable.conditional_swap.default
          FieldElement.Insts.SubtleConditionallySelectable s.1 s.2.2.1 (choiceOf sw)
        let z ← subtle.ConditionallySelectable.conditional_swap.default
          FieldElement.Insts.SubtleConditionallySelectable s.2.1 s.2.2.2 (choiceOf sw)
        let next ← montgomery.ladder_step x1 x.1 z.1 x.2 z.2
        ok (cont (zeroize.Zeroizing.mk next.1, zeroize.Zeroizing.mk next.2.1,
          zeroize.Zeroizing.mk next.2.2.1, zeroize.Zeroizing.mk next.2.2.2, choiceOf bit, j))) = _
      simp only [bind_tc_eq, ex, bind_ok, ez, e']
    · have bit_eq : bit = (bytesToNat k).testBit n := congrArg (bytesToNat k).testBit jv
      rw [ladderRounds, ← bit_eq, ← swap_model]
      exact mr

theorem rust_clamp_spec (scalar : Array U8 52#usize) :
    montgomery.clamp scalar = ok ⟨clampArray scalar⟩ ∧
      bytesToNat (clampArray scalar) = clamp416 (bytesToNat scalar) := by
  let low := scalar.set 0#usize (scalar[0]! &&& 252#u8)
  have elow : Array.update scalar 0#usize (scalar[0]! &&& 252#u8) = ok low :=
    update_ok scalar 0#usize _ (by decide)
  have ek : Array.update low 51#usize (low[51]! ||| 128#u8) = ok (clampArray scalar) :=
    update_ok low 51#usize _ (by decide)
  refine ⟨?_, clamp_array scalar⟩
  simp only [montgomery.clamp, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, lift]
  change (do
    let b ← Array.index_usize scalar 0#usize
    let l ← Array.update scalar 0#usize (b &&& 252#u8)
    let b' ← Array.index_usize l 51#usize
    let k ← Array.update l 51#usize (b' ||| 128#u8)
    ok (zeroize.Zeroizing.mk k)) = _
  simp only [bind_tc_eq, index_ok scalar 0#usize (by decide), bind_ok,
    show (0#usize).val = 0 from rfl, elow, index_ok low 51#usize (by decide),
    show (51#usize).val = 51 from rfl, ek]

/-- The fixed-length ladder with the scalar bytes supplied unchanged. -/
def ladderValue (k u : Nat) : F :=
  let x := residue u
  finishLadder (ladderRounds k x 416 ⟨1, 0, x, 1, false⟩)

theorem rust_ladder_spec (k u : Array U8 52#usize) :
    ∃ out, montgomery.ladder k u = ok out ∧
      bytesToNat out = (ladderValue (bytesToNat k) (bytesToNat u)).val ∧
      bytesToNat out < p := by
  obtain ⟨x1, ex1, hx1, lx1⟩ := rust_from_bytes_mod_p_spec u
  obtain ⟨one, eone, hone, lone⟩ := rust_one_spec
  obtain ⟨s, b, erun, hs, mrun⟩ :=
    rust_ladder_loop k x1 hx1 416 416#usize (by decide) rfl (one, FieldElement.ZERO, x1, one)
      ⟨hone, rust_zero_valid, hx1, hone⟩ false
  have eladder : montgomery.ladder_loop k x1 ⟨one⟩ ⟨FieldElement.ZERO⟩ ⟨x1⟩ ⟨one⟩ 0#u8 416#usize =
      ok (⟨s.1⟩, ⟨s.2.1⟩, ⟨s.2.2.1⟩, ⟨s.2.2.2⟩, choiceOf b) := erun
  let sx := if b then (s.2.2.1, s.1) else (s.1, s.2.2.1)
  let sz := if b then (s.2.2.2, s.2.1) else (s.2.1, s.2.2.2)
  have ex : subtle.ConditionallySelectable.conditional_swap.default
      FieldElement.Insts.SubtleConditionallySelectable s.1 s.2.2.1 (choiceOf b) = ok sx :=
    swap_choice s.1 s.2.2.1 hs.1 hs.2.2.1 b
  have ez : subtle.ConditionallySelectable.conditional_swap.default
      FieldElement.Insts.SubtleConditionallySelectable s.2.1 s.2.2.2 (choiceOf b) = ok sz :=
    swap_choice s.2.1 s.2.2.2 hs.2.1 hs.2.2.2 b
  have hx : ValidRust sx.1 := by
    cases b
    · exact hs.1
    · exact hs.2.2.1
  have hz : ValidRust sz.1 := by
    cases b
    · exact hs.2.1
    · exact hs.2.2.2
  obtain ⟨inv, ei, hi, li, _, _⟩ := rust_invert_spec sz.1 hz
  obtain ⟨final, ef, hf, lf⟩ := rust_mul_spec sx.1 inv hx hi
  obtain ⟨out, eo, lo⟩ := rust_to_bytes_spec final hf
  have xz :
      (modelState s b).cswap (modelState s b).swap =
        ⟨toField sx.1, toField sz.1, toField sx.2, toField sz.2, b⟩ := by
    cases b <;> rfl
  have model : bytesToNat out = (ladderValue (bytesToNat k) (bytesToNat u)).val := by
    rw [lo, lf, li]
    have lx1' : toField x1 = residue (bytesToNat u) := congrArg residue lx1
    have state : modelState s b =
        ladderRounds (bytesToNat k) (residue (bytesToNat u)) 416
          ⟨1, 0, residue (bytesToNat u), 1, false⟩ := by
      simpa only [modelState, lone, rust_zero_field, lx1'] using mrun
    unfold ladderValue finishLadder invF
    dsimp only
    rw [← state, xz]
  refine ⟨out, ?_, model, ?_⟩
  · simp only [montgomery.ladder, ex1, eone, eladder, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok]
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      subtle.Choice.Insts.CoreConvertFromU8.from, zeroize.Zeroize.Blanket.zeroize,
      core.default.DefaultU8.default, bind_ok]
    change (do
      let x ← subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.1 s.2.2.1 (choiceOf b)
      let z ← subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.2.1 s.2.2.2 (choiceOf b)
      let inv ← FieldElement.invert z.1
      let product ← FieldElement.mul x.1 inv
      FieldElement.to_bytes product) = _
    simp only [bind_tc_eq, ex, ez, ei, ef, eo, bind_ok]
  · rw [lo]
    exact (toField final).isLt

theorem rust_x416_spec (scalar u : Array U8 52#usize) :
    ∃ out, montgomery.x416 scalar u = ok out ∧
      bytesToNat out = x416 (bytesToNat scalar) (bytesToNat u) ∧ bytesToNat out < p := by
  obtain ⟨out, er, hr, hp⟩ := rust_ladder_spec (clampArray scalar) u
  refine ⟨out, ?_, ?_, hp⟩
  · simp +zetaHave only [montgomery.x416, (rust_clamp_spec scalar).1, bind_ok,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, er]
  · rw [hr, clamp_array]
    rfl

theorem rust_x416_bytes_spec (scalar u : Array U8 52#usize) :
    ∃ out, montgomery.x416 scalar u = ok out ∧
      toByteVector out = Solidus416Math.Montgomery.x416Bytes (toByteVector scalar) (toByteVector u) := by
  obtain ⟨out, er, hr, _⟩ := rust_x416_spec scalar u
  refine ⟨out, er, ?_⟩
  unfold Solidus416Math.Montgomery.x416Bytes
  rw [leBytes_toByteVector scalar, leBytes_toByteVector u, ← hr, ← leBytes_toByteVector out,
    toLEBytes_leBytes]

theorem x416_main_curve_spec (scalar u out : Array U8 52#usize)
    (h : montgomery.x416 scalar u = ok out) (P : MPoint)
    (hu : mU P = residue (bytesToNat u)) :
    residue (bytesToNat out) = mU (mMul (clamp416 (bytesToNat scalar)) P) := by
  obtain ⟨r, er, hr, _⟩ := rust_x416_spec scalar u
  have e : r = out := Result.ok_injective (er.symm.trans h)
  subst r
  rw [hr, x416_spec _ _ P hu]
  exact Fin.ext (Nat.mod_eq_of_lt (mU (mMul (clamp416 (bytesToNat scalar)) P)).isLt)

/-- The RFC 7748 basepoint encoding, with low byte 2 and all other bytes zero. -/
def x416BasepointBytes : Array U8 52#usize := (Array.repeat 52#usize 0#u8).set 0#usize 2#u8

private theorem zero_digits (n : Nat) : leDigits 256 n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [leDigits, ih, Nat.mul_zero, Nat.add_zero]

theorem x416_basepoint_value : bytesToNat x416BasepointBytes = 2 := by
  rw [bytes_split]
  have low : x416BasepointBytes[0]!.val = 2 := by
    unfold x416BasepointBytes
    rw [read_set _ 0#usize _ 0 rfl (by decide)]
    rfl
  have zero (i : Nat) (hi : i < 52) (h0 : i ≠ 0) : x416BasepointBytes[i]!.val = 0 := by
    unfold x416BasepointBytes
    rw [Array.getElem!_Nat_set_ne _ 0#usize i _ (Ne.symm h0), read_repeat (n := 52#usize) _ i hi]
    rfl
  rw [low, zero 51 (by decide) (by decide),
    leDigits_congr 256 50 (g := fun _ => 0) (fun i hi => zero (i+1) (by omega) (by omega)), zero_digits]
  rfl

theorem rust_montgomery_point_mul_clamped_spec
    (point : montgomery.MontgomeryPoint) (scalar : Array U8 52#usize) :
    ∃ out, montgomery.MontgomeryPoint.mul_clamped point scalar = ok out ∧
      montgomery.x416 scalar point = ok out ∧
      bytesToNat out = x416 (bytesToNat scalar) (bytesToNat point) ∧
      bytesToNat out < p := by
  obtain ⟨out, er, hr, hp⟩ := rust_x416_spec scalar point
  exact ⟨out, by simp +zetaHave only [montgomery.MontgomeryPoint.mul_clamped, er, bind_ok], er, hr, hp⟩

theorem rust_montgomery_point_mul_unclamped_spec
    (point : montgomery.MontgomeryPoint) (scalar : Array U8 52#usize) :
    ∃ out, montgomery.MontgomeryPoint.mul_unclamped point scalar = ok out ∧
      bytesToNat out = (ladderValue (bytesToNat scalar) (bytesToNat point)).val ∧
      bytesToNat out < p := by
  obtain ⟨out, er, hr, hp⟩ := rust_ladder_spec scalar point
  exact ⟨out, by simp +zetaHave only [montgomery.MontgomeryPoint.mul_unclamped, er, bind_ok], hr, hp⟩

private theorem byte_array_ct_eq (a b : Array U8 52#usize) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq solidus416.U8.Insts.SubtleConstantTimeEq
        a.to_slice b.to_slice =
      ok (if a = b then 1#u8 else 0#u8) := by
  apply array_ct_eq_spec
  intro x y
  simp [_root_.U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]

theorem rust_montgomery_point_ct_eq_spec (a b : montgomery.MontgomeryPoint) :
    montgomery.MontgomeryPoint.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simp +zetaHave only [montgomery.MontgomeryPoint.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok,
    byte_array_ct_eq]

theorem rust_shared_secret_ct_eq_spec (a b : montgomery.SharedSecret) :
    montgomery.SharedSecret.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simp +zetaHave only [montgomery.SharedSecret.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok,
    byte_array_ct_eq]

private def selectByte (a b c : U8) : U8 :=
  a ^^^ (U8.wrapping_sub 0#u8 c &&& (a ^^^ b))

private theorem select_byte_zero (a b : U8) : selectByte a b 0#u8 = a := by
  apply UScalar.eq_of_val_eq
  change (a.val ^^^ (0 &&& (a.val ^^^ b.val))) = a.val
  simp

private theorem select_byte_one (a b : U8) : selectByte a b 1#u8 = b := by
  apply UScalar.eq_of_val_eq
  change (a.val ^^^ (255 &&& (a.val ^^^ b.val))) = b.val
  have hh : a.val ^^^ b.val < 2^8 := Nat.xor_lt_two_pow a.bv.isLt b.bv.isLt
  rw [Nat.and_comm 255, show (255 : Nat) = 2^8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hh, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem select_bytes_loop (a b : Array U8 52#usize) (c : U8) :
    ∃ r, montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select
        a b c = ok r ∧ ∀ i < 52, r[i]! = selectByte a[i]! b[i]! c := by
  let body (s : Array U8 52#usize × Array U8 52#usize × Array U8 52#usize × Usize) :=
    montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body
      c s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (a, b, out, i))
    (fun i => selectByte a[i]! b[i]! c)
    (fun out i h => by
      have hlt : i.val < 52 := h
      let j := Usize.ofNat (i.val + 1) (Nat.le_trans (by omega : i.val + 1 ≤ 52) (by decide))
      have ej : i + 1#usize = ok j := next_index _ _ _
      exact ⟨j, rfl, by
        simp only [body, montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
          show i < 52#usize from h, ite_true, index_ok _ i h,
          _root_.U8.Insts.SubtleConditionallySelectable.conditional_select, bind_ok, update_ok _ i _ h, ej]
        rfl⟩)
    (fun out i h => by simp only [body,
      montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
      show ¬ i < 52#usize from Nat.not_lt.mpr h, ite_false])
    (Array.repeat 52#usize 0#u8) 0#usize (by decide)
    (fun _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨r, ?_, hr⟩
  unfold montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select
    montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop
  exact (congrArg (fun x => Std.bind x ok) er).trans (bind_ok r ok)

theorem rust_montgomery_point_conditional_select_spec (a b : montgomery.MontgomeryPoint) (c : U8) :
    ∃ r, montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select a b c = ok r ∧
      (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) := by
  obtain ⟨r, er, hr⟩ := select_bytes_loop a b c
  refine ⟨r, er, ?_, ?_⟩
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi, h, select_byte_zero]
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi, h, select_byte_one]

theorem rust_shared_secret_conditional_select_spec (a b : montgomery.SharedSecret) (c : U8) :
    ∃ r, montgomery.SharedSecret.Insts.SubtleConditionallySelectable.conditional_select a b c = ok r ∧
      (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) :=
  rust_montgomery_point_conditional_select_spec a b c

/-- The extracted `SharedSecret` is represented by its stored byte array. -/
theorem rust_diffie_hellman_spec (secret : Array U8 52#usize) (peer : montgomery.MontgomeryPoint) :
    ∃ opt out, montgomery.diffie_hellman secret peer = ok opt ∧
      montgomery.x416 secret peer = ok out ∧ opt.value = out ∧
      bytesToNat out = x416 (bytesToNat secret) (bytesToNat peer) ∧ bytesToNat out < p ∧
      (opt.flag = 1#u8 ↔ out ≠ Array.repeat 52#usize 0#u8) ∧
      (opt.flag = 0#u8 ↔ out = Array.repeat 52#usize 0#u8) := by
  obtain ⟨out, er, hr, hp⟩ := rust_x416_spec secret peer
  let zeros := Array.repeat 52#usize 0#u8
  let flag : U8 := if out = zeros then 0#u8 else 1#u8
  have neq : (0#u8 : U8) ≠ 1#u8 := by decide
  refine ⟨⟨out, flag⟩, out, ?_, er, rfl, hr, hp, ?_, ?_⟩
  · simp +zetaHave only [montgomery.diffie_hellman, er, bind_ok, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, byte_array_ct_eq,
      subtle.Choice.Insts.CoreOpsBitNotChoice.not, subtle.CtOption.new, flag, zeros]
    split <;> rfl
  · simp [flag, zeros, neq]
  · simp [flag, zeros, Ne.symm neq]

private theorem montgomery_a :
    ∃ a, montgomery.A = ok a ∧ ValidRust a ∧ toField a = Solidus416Math.Montgomery.A := by
  obtain ⟨a, e, h, l⟩ := rust_from_u64_spec 179502#u64
  exact ⟨a, by simpa only [montgomery.A] using e, h, by rw [toField, l]; rfl⟩

private theorem select_choice (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b)
    (c : Bool) :
    let r := if c then b else a
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b (choiceOf c) =
      ok r ∧ ValidRust r := by
  obtain ⟨r, er, hr, h0, h1⟩ := rust_conditional_select_spec a b (choiceOf c) ha hb
  cases c
  · rw [h0 rfl] at er
    exact ⟨er, ha⟩
  · rw [h1 rfl] at er
    exact ⟨er, hb⟩

private theorem choice_and (a b : Bool) :
    choiceOf a &&& choiceOf b = choiceOf (a && b) := by cases a <;> cases b <;> rfl

private theorem choice_not (a : Bool) :
    (1#u8 ^^^ (choiceOf a &&& 1#u8)) = choiceOf (!a) := by cases a <;> rfl

attribute [local irreducible] Solidus416Math.PrimeP.sqrt_ratio_m1 Solidus416Math.PrimeP.sqrtRatioM1

private theorem sqrt_ratio_choice (u v : FieldElement) (hu : ValidRust u) (hv : ValidRust v) :
    ∃ r, FieldElement.sqrt_ratio_m1 u v =
      ok (choiceOf (Solidus416Math.PrimeP.sqrt_ratio_m1 (toField u) (toField v)).1, r) ∧
      ValidRust r ∧ toField r = (Solidus416Math.PrimeP.sqrt_ratio_m1 (toField u) (toField v)).2 := by
  obtain ⟨c, r, e, hr, l, hc⟩ := rust_sqrt_ratio_m1_spec u v hu hv
  have lc : (c == 1#u8) = (Solidus416Math.PrimeP.sqrt_ratio_m1 (toField u) (toField v)).1 :=
    congrArg Prod.fst l
  have bit : choiceOf (c == 1#u8) = c := by rcases hc with rfl | rfl <;> rfl
  have ec := bit.symm.trans (congrArg choiceOf lc)
  exact ⟨r, e.trans (congrArg (fun b => ok (b, r)) ec), hr, congrArg Prod.snd l⟩

private theorem residue_val (x : F) : residue x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem rust_ell2_decode_spec (rep : Array U8 52#usize) :
    ∃ out, montgomery.ell2_decode rep = ok out ∧ bytesToNat out < p ∧
      bytesToNat out = (Solidus416Math.Montgomery.ell2_decode (residue (bytesToNat rep))).val ∧
      ∃ v, Solidus416Math.Montgomery.OnMontgomery (residue (bytesToNat out)) v := by
  obtain ⟨r, er, hr, lr⟩ := rust_from_bytes_mod_p_spec rep
  obtain ⟨r2, er2, hr2, lr2⟩ := rust_square_spec r hr
  obtain ⟨one, eone, hone, lone⟩ := rust_one_spec
  obtain ⟨d, ed, hd, ld⟩ := rust_sub_spec one r2 hone hr2
  obtain ⟨a, ea, ha, la⟩ := montgomery_a
  obtain ⟨na, ena, hna, lna⟩ := rust_neg_spec a ha
  obtain ⟨inv, ei, hi, li, _, _⟩ := rust_invert_spec d hd
  obtain ⟨u, eu, hu, lu⟩ := rust_mul_spec na inv hna hi
  obtain ⟨u2, eu2, hu2, lu2⟩ := rust_square_spec u hu
  obtain ⟨au, eau, hau, lau⟩ := rust_mul_spec a u ha hu
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec u2 au hu2 hau
  obtain ⟨t, et, ht, lt⟩ := rust_add_spec s one hs hone
  obtain ⟨rhs, eh, hh, lh⟩ := rust_mul_spec u t hu ht
  obtain ⟨_, eroot, _, _⟩ := sqrt_ratio_choice rhs one hh hone
  obtain ⟨nu, enu, hnu, lnu⟩ := rust_neg_spec u hu
  obtain ⟨alt, ealt, halt, lalt⟩ := rust_sub_spec nu a hnu ha
  let square := (Solidus416Math.PrimeP.sqrt_ratio_m1 (toField rhs) (toField one)).1
  let result := if square then u else alt
  obtain ⟨esel, hsel⟩ := select_choice alt u halt hu square
  obtain ⟨out, eo, lo⟩ := rust_to_bytes_spec result hsel
  have heq : toField result = Solidus416Math.Montgomery.ell2_decode (residue (bytesToNat rep)) := by
    have hOne : (1 : F) ≠ 0 := by decide
    have rmodel : toField r = residue (bytesToNat rep) := congrArg residue lr
    have umodel : toField u = -Solidus416Math.Montgomery.A *
        invF (1 - (residue (bytesToNat rep))^2) := by
      rw [lu, lna, la, li, ld, lone, lr2, rmodel]
      rfl
    unfold result
    rw [show toField (if square then u else alt) =
      (if square then toField u else toField alt) by cases square <;> rfl]
    unfold square
    rw [lone, Solidus416Math.PrimeP.sqrt_ratio_m1_ne_zero _ hOne, lh, lt, ls, lu2, lau, la,
      lone, lalt, lnu, la, umodel]
    rfl
  have hout := lo.trans (congrArg Fin.val heq)
  refine ⟨out, ?_, hout ▸ (Solidus416Math.Montgomery.ell2_decode
    (residue (bytesToNat rep))).isLt, hout, ?_⟩
  · simp only [montgomery.ell2_decode, er, er2, eone, ed, ea, ena, ei, eu, eu2, eau, es, et,
      eh, eroot, enu, ealt, bind_ok, rust_add_trait, rust_sub_trait, rust_mul_trait, rust_neg_trait]
    change (do
      let field ← FieldElement.Insts.SubtleConditionallySelectable.conditional_select alt u (choiceOf square)
      let bytes ← FieldElement.to_bytes field
      ok bytes) = _
    simp only [bind_tc_eq, esel, bind_ok]
    change (do let bytes ← FieldElement.to_bytes result; ok bytes) = _
    simp only [bind_tc_eq, eo, bind_ok]
  · rw [hout, residue_val]
    exact Solidus416Math.Montgomery.ell2_decode_onCurve _

private theorem zero_choice (a : FieldElement) (ha : ValidRust a) :
    FieldElement.is_zero a = ok (choiceOf (decide (toField a = 0))) := by
  rw [rust_is_zero_spec a ha, choiceOf]
  simp only [decide_eq_true_eq]

def fieldOption (flag : U8) (r : F) : Option F :=
  if flag = 1#u8 then some r else none

theorem rust_ell2_encode_field_spec (u : FieldElement) (hu : ValidRust u) (negative : Bool) :
    ∃ flag r, montgomery.ell2_encode_field u (choiceOf negative) = ok (flag, r) ∧
      ValidRust r ∧ (flag = 0#u8 ∨ flag = 1#u8) ∧
      fieldOption flag (toField r) = Solidus416Math.Montgomery.ell2_encode (toField u) negative ∧
      (flag = 0#u8 → r = FieldElement.ZERO) := by
  obtain ⟨a, ea, ha, la⟩ := montgomery_a
  obtain ⟨sum, es, hs, ls⟩ := rust_add_spec u a hu ha
  let num := if negative then u else sum
  let den := if negative then sum else u
  obtain ⟨enum, hnum⟩ := select_choice sum u hs hu negative
  obtain ⟨eden, hden⟩ := select_choice u sum hu hs negative
  obtain ⟨r, er, hr, lr⟩ := sqrt_ratio_choice num den hnum hden
  let root := Solidus416Math.PrimeP.sqrt_ratio_m1 (toField num) (toField den)
  let valid := root.1 && !decide (toField u = 0) && !decide (toField sum = 0)
  let out := if !valid then FieldElement.ZERO else r
  obtain ⟨eselect, hselect⟩ := select_choice r FieldElement.ZERO hr rust_zero_valid (!valid)
  have eassign : subtle.ConditionallySelectable.conditional_assign.default
      FieldElement.Insts.SubtleConditionallySelectable r FieldElement.ZERO (choiceOf (!valid)) =
      ok out := eselect
  refine ⟨choiceOf valid, out, ?_, hselect, ?_, ?_, ?_⟩
  · simp only [montgomery.ell2_encode_field, ea, rust_add_trait, es, enum, eden, bind_ok,
      show (if negative then u else sum).sqrt_ratio_m1 (if negative then sum else u) =
        ok (choiceOf root.1, r) from er,
      zero_choice u hu, zero_choice sum hs, subtle.Choice.Insts.CoreOpsBitNotChoice.not,
      subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand, choice_not]
    let flag := (choiceOf root.1 &&& choiceOf (!decide (toField u = 0))) &&&
      choiceOf (!decide (toField sum = 0))
    change (do
      let field ← subtle.ConditionallySelectable.conditional_assign.default
        FieldElement.Insts.SubtleConditionallySelectable r FieldElement.ZERO
          (1#u8 ^^^ (flag &&& 1#u8))
      ok (flag, field)) = _
    simp only [flag, choice_and, choice_not]
    change Std.bind
      (subtle.ConditionallySelectable.conditional_assign.default
        FieldElement.Insts.SubtleConditionallySelectable r FieldElement.ZERO (choiceOf (!valid)))
      (fun field => ok (choiceOf valid, field)) = _
    rw [eassign, bind_ok]
  · cases valid <;> first | exact Or.inl rfl | exact Or.inr rfl
  · have lsum : toField sum = toField u + Solidus416Math.Montgomery.A :=
      ls.trans (congrArg (fun x : F => toField u + x) la)
    by_cases hz : toField u = 0 ∨ toField sum = 0
    · have hz' : toField u = 0 ∨ toField u + Solidus416Math.Montgomery.A = 0 := by
        simpa only [lsum] using hz
      have hv : valid = false := by
        rcases hz with h | h
        · simp only [valid, h, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
        · simp only [valid, h, decide_true, Bool.not_true, Bool.and_false]
      rw [hv, Solidus416Math.Montgomery.ell2_encode, ite_eq_left hz']
      rfl
    · have hu₀ : toField u ≠ 0 := fun h => hz (Or.inl h)
      have hs₀ : toField sum ≠ 0 := fun h => hz (Or.inr h)
      have hd₀ : toField den ≠ 0 := by
        cases negative
        · exact hu₀
        · exact hs₀
      have hv : valid = root.1 := by
        simp only [valid, decide_eq_false hu₀, decide_eq_false hs₀, Bool.not_false, Bool.and_true]
      have hroot : root = Solidus416Math.PrimeP.sqrtRatioM1 (toField num) (toField den) :=
        Solidus416Math.PrimeP.sqrt_ratio_m1_ne_zero _ hd₀
      have hz' : ¬(toField u = 0 ∨ toField u + Solidus416Math.Montgomery.A = 0) := by
        simpa only [lsum] using hz
      have hnd : (if negative then (toField u, toField u + Solidus416Math.Montgomery.A)
          else (toField u + Solidus416Math.Montgomery.A, toField u)) =
          (toField num, toField den) := by
        rw [← lsum]
        cases negative <;> rfl
      have hm : Solidus416Math.Montgomery.ell2_encode (toField u) negative =
          (if root.1 then some root.2 else none) := by
        unfold Solidus416Math.Montgomery.ell2_encode
        rw [ite_eq_right hz', hnd]
        change (match Solidus416Math.PrimeP.sqrtRatioM1 (toField num) (toField den) with
          | (b, r) => if b then some r else none) = _
        rw [← hroot]
      rw [hm]
      by_cases hb : root.1 = true
      · have hv' := hv.trans hb
        have lout : toField out = root.2 := by
          change toField (if !valid then FieldElement.ZERO else r) = root.2
          rw [hv']
          exact lr
        rw [hb, lout]
        rw [hv']
        rfl
      · have hf := Bool.eq_false_iff.mpr hb
        rw [hf]
        have hv' := hv.trans hf
        rw [hv']
        rfl
  · intro h
    have hv : valid = false := by
      cases he : valid
      · rfl
      · rw [he] at h
        exact ((by decide : (1#u8 : U8) ≠ 0#u8) h).elim
    change (if !valid then FieldElement.ZERO else r) = FieldElement.ZERO
    rw [hv]
    rfl

theorem rust_ell2_encode_spec (u : FieldElement) (hu : ValidRust u) (negative : Bool) :
    ∃ opt, montgomery.ell2_encode u (choiceOf negative) = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧ bytesToNat opt.value < p ∧
      fieldOption opt.flag (residue (bytesToNat opt.value)) =
        Solidus416Math.Montgomery.ell2_encode (toField u) negative ∧
      (∀ v, Solidus416Math.Montgomery.OnMontgomery (toField u) v → opt.flag = 1#u8 →
        ∃ decoded, montgomery.ell2_decode opt.value = ok decoded ∧ bytesToNat decoded = (toField u).val) := by
  obtain ⟨flag, r, er, hr, bit, model, _⟩ := rust_ell2_encode_field_spec u hu negative
  obtain ⟨out, eo, lo⟩ := rust_to_bytes_spec r hr
  have hModel : fieldOption flag (residue (bytesToNat out)) =
      Solidus416Math.Montgomery.ell2_encode (toField u) negative := by rw [lo, residue_val, model]
  refine ⟨⟨out, flag⟩, ?_, bit, lo ▸ (toField r).isLt, hModel, ?_⟩
  · rw [montgomery.ell2_encode, er, bind_ok]
    change Std.bind (FieldElement.to_bytes r) (fun bytes => subtle.CtOption.new bytes flag) = _
    rw [eo, bind_ok, subtle.CtOption.new]
  · intro v hv hc
    obtain ⟨decoded, ed, _, hd, _⟩ := rust_ell2_decode_spec out
    have he : Solidus416Math.Montgomery.ell2_encode (toField u) negative =
        some (residue (bytesToNat out)) := by
      change flag = 1#u8 at hc
      rw [← hModel, fieldOption, ite_eq_left hc]
    exact ⟨decoded, ed, hd.trans (congrArg Fin.val
      (Solidus416Math.Montgomery.ell2_encode_round_trip hv he))⟩

open Solidus416Math.Montgomery (A OnMontgomery Q_4 mAdd mDouble mNeg origin)

private theorem q4_u :
    ∃ q, montgomery.Q4_U = ok q ∧ ValidRust q ∧ toField q = -1 := by
  obtain ⟨q, e, h, _, l⟩ := rust_minus_one_spec
  exact ⟨q, by simpa only [montgomery.Q4_U] using e, h, l⟩

private theorem q4_v_valid : ValidRust montgomery.Q4_V := by
  rw [montgomery.Q4_V]
  intro i hi
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem q4_v_value : toField montgomery.Q4_V = Solidus416Math.Montgomery.Q4_V := by
  rw [montgomery.Q4_V]
  decide +kernel

def shiftQ4 (u v inv qv : F) (infinity : Bool) : F × F :=
  let slope := (v - qv) * inv
  let x := slope^2 - A - u - (-1)
  if infinity then (-1, qv) else (x, slope * (u - x) - v)

theorem rust_add_q4_spec (u v inv qv : FieldElement) (infinity : Bool)
    (hu : ValidRust u) (hv : ValidRust v) (hi : ValidRust inv) (hq : ValidRust qv) :
    ∃ out, montgomery.add_q4 u v inv qv (choiceOf infinity) = ok out ∧
      ValidRust out[0]! ∧ ValidRust out[1]! ∧
      (toField out[0]!, toField out[1]!) =
        shiftQ4 (toField u) (toField v) (toField inv) (toField qv) infinity := by
  obtain ⟨d, ed, hd, ld⟩ := rust_sub_spec v qv hv hq
  obtain ⟨s, es, hs, ls⟩ := rust_mul_spec d inv hd hi
  obtain ⟨s2, es2, hs2, ls2⟩ := rust_square_spec s hs
  obtain ⟨a, ea, ha, la⟩ := montgomery_a
  obtain ⟨b, eb, hb, lb⟩ := rust_sub_spec s2 a hs2 ha
  obtain ⟨c, ec, hc, lc⟩ := rust_sub_spec b u hb hu
  obtain ⟨q, eq, hq', lq⟩ := q4_u
  obtain ⟨x, ex, hx, lx⟩ := rust_sub_spec c q hc hq'
  obtain ⟨sub, esub, hsub, lsub⟩ := rust_sub_spec u x hu hx
  obtain ⟨product, ep, hp, lp⟩ := rust_mul_spec s sub hs hsub
  obtain ⟨y, ey, hy, ly⟩ := rust_sub_spec product v hp hv
  let x' := if infinity then q else x
  let y' := if infinity then qv else y
  obtain ⟨ex', hx'⟩ := select_choice x q hx hq' infinity
  obtain ⟨ey', hy'⟩ := select_choice y qv hy hq infinity
  refine ⟨Array.make 2#usize [x', y'], ?_, ?_, ?_, ?_⟩
  · simp +zetaHave only [montgomery.add_q4, rust_sub_ref_trait, rust_mul_rhs_ref_trait, rust_sub_trait,
      rust_mul_trait, rust_sub_rhs_ref_trait,
      rust_sub_lhs_ref_trait,
      ed, es, es2, ea, eb, ec, eq, ex, esub, ep, ey,
      ex', ey',
      bind_ok]
    rfl
  · exact hx'
  · exact hy'
  · change (toField x', toField y') = _
    cases infinity
    · change (toField x, toField y) = _
      rw [ly, lp, lsub, lx, lc, lb, ls2, ls, ld, la, lq]
      rfl
    · change (toField q, toField qv) = _
      rw [lq]
      rfl

def pointCoords : MPoint → F × F
  | .inf => (0, 0)
  | .affine u v _ => (u, v)

private theorem affine_add_coords {x y u v : F} (h : OnMontgomery x y) (j : OnMontgomery u v)
    (hne : u ≠ x) :
    let slope := (v-y) * invF (u-x)
    let nx := slope^2-A-x-u
    ∃ e, mAdd (.affine x y h) (.affine u v j) = .affine nx (slope*(x-nx)-y) e := by
  rw [mAdd, dite_eq_right hne]
  exact ⟨_, rfl⟩

private theorem affine_double_coords {x y : F} (h : OnMontgomery x y) (hy : y ≠ 0) :
    let slope := (3*x^2 + 2*A*x + 1) * invF (2*y)
    let nx := slope^2-A-x-x
    ∃ e, mDouble (.affine x y h) = .affine nx (slope*(x-nx)-y) e := by
  rw [mDouble, dite_eq_right hy]
  exact ⟨_, rfl⟩

private theorem shiftQ4_coords {x y qv : F} (h : OnMontgomery x y)
    (hq : OnMontgomery (-1) qv) (hx : x ≠ -1) :
    shiftQ4 x y (invF (x+1)) qv false =
      pointCoords (mAdd (.affine x y h) (.affine (-1) qv hq)) := by
  obtain ⟨_, he⟩ := affine_add_coords h hq (Ne.symm hx)
  have hx' : x+1 ≠ 0 := by intro e; apply hx; clear * - e; grobner
  have hx'' : (-1 : F) - x ≠ 0 := by intro e; apply hx; clear * - e; grobner
  have hi := Solidus416Math.PrimeP.inv_mul hx'
  have hi' := Solidus416Math.PrimeP.inv_mul hx''
  change (x+1)*invF (x+1) = 1 at hi
  change (-1-x)*invF (-1-x) = 1 at hi'
  have hinv : invF (-1-x) = -invF (x+1) := by
    clear * - hi hi'
    grobner
  rw [he, pointCoords]
  simp only [shiftQ4, Bool.false_eq_true, ite_false, hinv]
  apply Prod.ext <;> (clear * -; grobner)

theorem rust_add_q4_curve_spec (u v inv qv : FieldElement)
    (hu : ValidRust u) (hv : ValidRust v) (hi : ValidRust inv) (hq : ValidRust qv)
    (hP : OnMontgomery (toField u) (toField v)) (hQ : OnMontgomery (-1) (toField qv))
    (hx : toField u ≠ -1) (hInv : toField inv = invF (toField u + 1)) :
    ∃ out, montgomery.add_q4 u v inv qv 0#u8 = ok out ∧
      ValidRust out[0]! ∧ ValidRust out[1]! ∧
      (toField out[0]!, toField out[1]!) =
        pointCoords (mAdd (.affine (toField u) (toField v) hP) (.affine (-1) (toField qv) hQ)) := by
  obtain ⟨out, eo, hx', hy', hm⟩ := rust_add_q4_spec u v inv qv false hu hv hi hq
  rw [hInv] at hm
  exact ⟨out, eo, hx', hy', hm.trans (shiftQ4_coords hP hQ hx)⟩

private theorem add_origin_coords {x y : F} (h : OnMontgomery x y) (hx : x ≠ 0) :
    pointCoords (mAdd (.affine x y h) origin) = (invF x, -y * (invF x)^2) := by
  obtain ⟨_, he⟩ := affine_add_coords h (show OnMontgomery 0 0 by unfold OnMontgomery; decide) (Ne.symm hx)
  change (mAdd (.affine x y h) origin) = _ at he
  rw [he, pointCoords]
  have hi := Solidus416Math.PrimeP.inv_mul hx
  have hn : (0 : F)-x ≠ 0 := by intro e; apply hx; clear * - e; grobner
  have hni := Solidus416Math.PrimeP.inv_mul hn
  change x * invF x = 1 at hi
  change (0-x) * invF (0-x) = 1 at hni
  have hneg : invF (0-x) = -invF x := by clear * - hi hni; grobner
  rw [hneg]
  change y^2 = x^3 + A*x^2 + x at h
  have hy := congrArg (· * (invF x)^2) h
  have hX : ((0-y) * -invF x)^2 - A - x - 0 = invF x := by clear * - hi hy; grobner
  rw [hX]
  apply Prod.ext
  · rfl
  · clear * - hi; grobner

private theorem tweak_bit (t : U8) (i : I32) (hn : 0 ≤ i.val) (hi : i.toNat < 8) :
    ∃ x, t >>> i = ok x ∧ (x &&& 1#u8) = choiceOf (t.val.testBit i.toNat) := by
  let x : U8 := ⟨t.bv >>> i.toNat⟩
  refine ⟨x, ?_, ?_⟩
  · change UScalar.shiftRight_IScalar .. = _
    simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight, hn, UScalarTy.U8_numBits_eq,
      hi, ite_true]
    rfl
  · apply UScalar.eq_of_val_eq
    change (x.val &&& 1) = (choiceOf (t.val.testBit i.toNat)).val
    rw [Nat.and_one_is_mod, show x.val = t.val / 2^i.toNat from shifted_val t i.toNat,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases hb : t.val / 2^i.toNat % 2 = 1
    · simp only [hb, decide_true, choiceOf, ite_true]
      rfl
    · rw [Nat.mod_two_ne_one.mp hb, decide_eq_false (by decide : ¬ (0 : Nat) = 1)]
      rfl

private theorem byte_choice_eq (a b : U8) :
    solidus416.U8.Insts.SubtleConstantTimeEq.ct_eq a b = ok (choiceOf (decide (a = b))) := by
  change _root_.U8.Insts.SubtleConstantTimeEq.ct_eq a b = _
  unfold _root_.U8.Insts.SubtleConstantTimeEq.ct_eq choiceOf
  rw [show (a == b) = decide (a = b) from beq_eq_decide a b]

private def editPair (c : Bool) (a b : FieldElement × FieldElement) :=
  if c then b else a

private theorem stealth_step (shifts : Array (Array FieldElement 2#usize) 3#usize)
    (coset : U8) (x y : FieldElement) (hx : ValidRust x) (hy : ValidRust y)
    (i j : Usize) (digit : U8) (hi : i.val < 3)
    (ei : i + 1#usize = ok j) (ec : UScalar.cast .U8 i + 1#u8 = ok digit)
    (hf : ValidRust (shifts[i.val]!)[0]! ∧ ValidRust (shifts[i.val]!)[1]!) :
    let q := editPair (decide (coset = digit)) (x, y) ((shifts[i.val]!)[0]!, (shifts[i.val]!)[1]!)
    montgomery.ell2_encode_stealth_loop.body shifts coset x y i =
      ok (cont (q.1, q.2, j)) ∧ ValidRust q.1 ∧ ValidRust q.2 := by
  let b := decide (coset = digit)
  let sx := if b then (shifts[i.val]!)[0]! else x
  let sy := if b then (shifts[i.val]!)[1]! else y
  obtain ⟨ex, hx'⟩ := select_choice x (shifts[i.val]!)[0]! hx hf.1 b
  obtain ⟨ey, hy'⟩ := select_choice y (shifts[i.val]!)[1]! hy hf.2 b
  have he : editPair b (x, y) ((shifts[i.val]!)[0]!, (shifts[i.val]!)[1]!) = (sx, sy) := by
    by_cases hb : b = true
    · simp only [editPair, sx, sy, hb, ite_true]
    · simp only [editPair, sx, sy, hb, Bool.false_eq_true, ite_false]
  dsimp only
  rw [he]
  refine ⟨?_, hx', hy'⟩
  have hlen : Slice.len shifts.to_slice = 3#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    exact Array.length_to_slice shifts
  have hit : i < Slice.len shifts.to_slice := by rw [hlen]; exact hi
  simp only [montgomery.ell2_encode_stealth_loop.body, lift, bind_ok, ite_eq_left hit, ec,
    index_ok shifts i hi,
    index_ok shifts[i.val]! 0#usize (by decide), index_ok shifts[i.val]! 1#usize (by decide), ei]
  have eb : _root_.U8.Insts.SubtleConstantTimeEq.ct_eq coset digit = ok (choiceOf b) :=
    byte_choice_eq coset digit
  change Std.bind (_root_.U8.Insts.SubtleConstantTimeEq.ct_eq coset digit) (fun c =>
    Std.bind (FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      x (shifts[i.val]!)[0]! c) (fun a =>
    Std.bind (FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      y (shifts[i.val]!)[1]! c) (fun next =>
    ok (cont (a, next, j))))) = _
  rw [eb, bind_ok, ex, bind_ok, ey, bind_ok]

private theorem increment_cast (i : Usize) (j : U8) (h : i.val + 1 = j.val) :
    UScalar.cast .U8 i + 1#u8 = ok j := by
  have hj : j.val < 256 := j.bv.isLt
  have hv : (UScalar.cast .U8 i).val = i.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change i.val < 256; omega)
  have hh : (UScalar.cast .U8 i).val + (1#u8).val < 2^UScalarTy.U8.numBits := by
    rw [hv]
    change i.val + 1 < 256
    omega
  refine (add_ok _ _ hh).trans (congrArg ok ?_)
  apply UScalar.eq_of_val_eq
  change (UScalar.cast .U8 i).val + 1 = j.val
  rw [hv, h]

private theorem stealth_select (shifts : Array (Array FieldElement 2#usize) 3#usize)
    (coset : U8) (x y : FieldElement) (hx : ValidRust x) (hy : ValidRust y)
    (hf : ∀ i < 3, ValidRust (shifts[i]!)[0]! ∧ ValidRust (shifts[i]!)[1]!) :
    let sel := if coset = 3#u8 then ((shifts[2]!)[0]!, (shifts[2]!)[1]!)
      else if coset = 2#u8 then ((shifts[1]!)[0]!, (shifts[1]!)[1]!)
      else if coset = 1#u8 then ((shifts[0]!)[0]!, (shifts[0]!)[1]!) else (x, y)
    montgomery.ell2_encode_stealth_loop x y shifts coset 0#usize =
      ok (sel.1, sel.2) ∧ ValidRust sel.1 ∧ ValidRust sel.2 := by
  obtain ⟨e₀, h₀x, h₀y⟩ := stealth_step shifts coset x y hx hy 0#usize 1#usize 1#u8
    (by decide) (next_index _ _ (by decide)) (increment_cast _ _ rfl) (hf 0 (by decide))
  obtain ⟨e₁, h₁x, h₁y⟩ := stealth_step shifts coset _ _ h₀x h₀y 1#usize 2#usize 2#u8
    (by decide) (next_index _ _ (by decide)) (increment_cast _ _ rfl) (hf 1 (by decide))
  obtain ⟨e₂, h₂x, h₂y⟩ := stealth_step shifts coset _ _ h₁x h₁y 2#usize 3#usize 3#u8
    (by decide) (next_index _ _ (by decide)) (increment_cast _ _ rfl) (hf 2 (by decide))
  have endIndex : ¬ 3#usize < Slice.len shifts.to_slice := by
    change ¬ 3 < (Slice.len shifts.to_slice).val
    rw [Slice.len_val]
    rw [Array.length_to_slice]
    exact Nat.lt_irrefl _
  refine ⟨?_, ?_, ?_⟩
  · unfold montgomery.ell2_encode_stealth_loop
    apply loop_next e₀
    apply loop_next e₁
    apply loop_next e₂
    apply loop_last
    simp only [montgomery.ell2_encode_stealth_loop.body,
      lift, bind_ok, ite_eq_right endIndex, editPair, decide_eq_true_eq]
    rfl
  · simpa only [editPair, decide_eq_true_eq, Prod.eta,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl] using h₂x
  · simpa only [editPair, decide_eq_true_eq, Prod.eta,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl] using h₂y

private theorem split_inverse (u : F) (hu : u ≠ 0) (hu' : u ≠ -1) :
    (u+1)*invF (u*(u+1)) = invF u ∧ u*invF (u*(u+1)) = invF (u+1) := by
  have h : u+1 ≠ 0 := by intro e; apply hu'; grobner
  have hi := Solidus416Math.PrimeP.inv_mul hu
  have hi' := Solidus416Math.PrimeP.inv_mul h
  have hp := Solidus416Math.PrimeP.inv_mul (Solidus416Math.PrimeP.mul_ne hu h)
  change u * invF u = 1 at hi
  change (u+1) * invF (u+1) = 1 at hi'
  change u*(u+1)*invF (u*(u+1)) = 1 at hp
  exact ⟨by grobner, by grobner⟩

open Solidus416Core.EdwardsCoreProofs (affineChart montgomeryIsogeny montgomeryIsogeny_zero)
open Solidus416Math.Edwards (Coords scalarAction basepoint)

/-- The affine coordinates used by the Rust encoder. At the Edwards identity
the isogeny formula returns the placeholder pair (0, 0). -/
def stealthBaseCoords (secret : Array U8 52#usize) : F × F :=
  let P := affineChart (scalarAction (clamp416 (bytesToNat secret) % n) basepoint)
  montgomeryIsogeny P.1 P.2

def stealthCoset (tweak : U8) : U8 := tweak &&& 3#u8

def stealthCoordinates (u v : F) (infinity : Bool) (tweak : U8) : F × F :=
  let y := if tweak.val.testBit 3 then -v else v
  let c := stealthCoset tweak
  let product := invF (u * (u+1))
  let invU := (u+1) * product
  let invU1 := u * product
  if c = 3#u8 then shiftQ4 u y invU1 (-Solidus416Math.Montgomery.Q4_V) infinity
  else if c = 2#u8 then (invU, -y * invU ^ 2)
  else if c = 1#u8 then shiftQ4 u y invU1 Solidus416Math.Montgomery.Q4_V infinity
  else (u, y)

theorem affine_chart_congr {P Q : Coords} (hP : Solidus416Math.Edwards.OnCurve P)
    (hQ : Solidus416Math.Edwards.OnCurve Q) (h : Solidus416Math.Edwards.ProjEq P Q) :
    affineChart P = affineChart Q := by
  have iP := Solidus416Math.PrimeP.inv_mul hP.1
  have iQ := Solidus416Math.PrimeP.inv_mul hQ.1
  unfold affineChart
  exact Prod.ext (by have := h.1; grobner) (by have := h.2; grobner)

private theorem scalar_digits (b count : Nat) (f : Nat → Nat) :
    Solidus416Core.ScalarCompleteProofs.digits b f count = leDigits b count f := by
  induction count with
  | zero => rfl
  | succ i ih =>
    rw [Solidus416Core.ScalarCompleteProofs.digits, ih, leDigits_append b i 1]
    simp only [leDigits, Nat.mul_zero, Nat.add_zero]

private theorem scalar_bytes (a : Array U8 52#usize) :
    Solidus416Core.ScalarCompleteProofs.bytesToNat a = bytesToNat a := by
  unfold Solidus416Core.ScalarCompleteProofs.bytesToNat bytesToNat
  rw [scalar_digits]
  apply leDigits_congr
  intro i _
  rw [Array.getElem!_Nat_eq]

theorem scalar_model (secret : Array U8 52#usize) :
    ∃ k, scalar.Scalar.from_bytes_mod_order (clampArray secret) = ok k ∧
      Solidus416Core.ScalarProofs.ValidRust k ∧
      Solidus416Core.ScalarProofs.toNatRust k = clamp416 (bytesToNat secret) % n := by
  obtain ⟨k, ek, hk, lk⟩ :=
    Solidus416Core.ScalarCompleteProofs.rust_scalar_from_bytes_mod_order_spec (clampArray secret)
  refine ⟨k, ek, hk, ?_⟩
  rw [lk, scalar_bytes, clamp_array]

section FixedBaseLadder

open Solidus416Math.Edwards
open Solidus416Math.Montgomery (dblX dblZ sumX sumZ step_values)
open Solidus416Math.PrimeP (inv_mul inv_zero mul_ne sq_ne)
open Solidus416Core.EdwardsCoreProofs (pointClass pointClass_eq pointClass_add pointClass_neg
  pointClass_scalarAction pointClass_eq_of_eq)

-- The ladder represents the isogeny's u-coordinate by (Y² : X²).
-- A nonzero scale preserves this representation even when X = 0.
private def SquareChart (x z : F) (P : Coords) : Prop :=
  ∃ a : F, a ≠ 0 ∧ x = a * P.y^2 ∧ z = a * P.x^2

private theorem squareChart_congr {x z : F} {P Q : Coords}
    (hP : OnCurve P) (hQ : OnCurve Q) (h : ProjEq P Q) (c : SquareChart x z P) :
    SquareChart x z Q := by
  obtain ⟨a, ha, rfl, rfl⟩ := c
  let b := P.z * invF Q.z
  have hi : Q.z * invF Q.z = 1 := inv_mul hQ.1
  have hb : b ≠ 0 := mul_ne hP.1 (fun e => by
    rw [e, Lean.Grind.Semiring.mul_zero] at hi
    exact (by decide : (0 : F) ≠ 1) hi)
  obtain ⟨hx, hy⟩ := h
  have ex : P.x = b * Q.x := by unfold b; grobner
  have ey : P.y = b * Q.y := by unfold b; grobner
  exact ⟨a*b^2, mul_ne ha (sq_ne hb), by rw [ey]; grobner, by rw [ex]; grobner⟩

private theorem base_square_ratio : basepoint.y^2 = (2 : F)*basepoint.x^2 ∧ basepoint.x ≠ 0 := by
  decide +kernel

attribute [local irreducible] basepoint

private theorem squareChart_double {x z : F} {P : Coords}
    (hP : OnCurve P) (h : SquareChart x z P) : SquareChart (dblX x z) (dblZ x z) (double P) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  have curve := hP.2
  unfold Curve Solidus416Math.PrimeP.d at curve
  have eq : P.y^4 + Solidus416Math.Montgomery.A * P.y^2 * P.x^2 + P.x^4 =
      (P.x^2 + P.y^2 - P.z^2*2)^2 := by
    unfold Solidus416Math.Montgomery.A
    grobner
  refine ⟨a^4, by simpa only [← pow_add] using mul_ne (sq_ne ha) (sq_ne ha), ?_, ?_⟩
  · simp only [dblX, double]
    grobner
  · have lhs : dblZ (a * P.y^2) (a * P.x^2) =
        a^4 * (4 * P.y^2 * P.x^2) *
        (P.y^4 + Solidus416Math.Montgomery.A * P.y^2 * P.x^2 + P.x^4) := by
      unfold dblZ
      grobner
    rw [lhs, eq]
    simp only [double]
    grobner

private theorem squareChart_sum {x z u w : F} {P Q : Coords}
    (hP : OnCurve P) (hQ : OnCurve Q) (h : SquareChart x z P) (j : SquareChart u w Q)
    (hd : (add P (neg Q)).y^2 = (2 : F)*(add P (neg Q)).x^2)
    (hn : (add P (neg Q)).x ≠ 0) :
    SquareChart (sumX x z u w) (sumZ 2 x z u w) (add P Q) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := j
  let R := add P Q
  let D := add P (neg Q)
  let H := (P.z*Q.z)^2 * R.z
  have hH : H ≠ 0 := mul_ne (sq_ne (mul_ne hP.1 hQ.1)) (add_complete hP hQ).1
  have iH : H * invF H = 1 := inv_mul hH
  have iH' : invF H ≠ 0 := fun e => by
    rw [e, Lean.Grind.Semiring.mul_zero] at iH
    exact (by decide : (0 : F) ≠ 1) iH
  have hy : R.y*D.y = H*(P.y^2*Q.y^2-P.x^2*Q.x^2) := by
    simp only [R, D, H, add, neg]
    grobner
  have hx : R.x*D.x = H*(P.x^2*Q.y^2-P.y^2*Q.x^2) := by
    simp only [R, D, H, add, neg]
    grobner
  have ey : P.y^2*Q.y^2-P.x^2*Q.x^2 = R.y*D.y*invF H := by
    clear * - hy iH
    grobner
  have ex : P.y^2*Q.x^2-P.x^2*Q.y^2 = -(R.x*D.x*invF H) := by
    clear * - hx iH
    grobner
  change D.y^2 = (2 : F)*D.x^2 at hd
  have hDx : D.x ≠ 0 := hn
  have hDy : D.y ≠ 0 := fun e => by
    rw [e] at hd
    exact (mul_ne (by decide : (2 : F) ≠ 0) (sq_ne hDx)) (by simpa only [show (0 : F)^2 = 0 by decide] using hd.symm)
  refine ⟨(2*a*b*invF H*D.y)^2,
    sq_ne (mul_ne (mul_ne (mul_ne (mul_ne (by decide) ha) hb) iH') hDy), ?_, ?_⟩
  · have e : sumX (a*P.y^2) (a*P.x^2) (b*Q.y^2) (b*Q.x^2) =
        4*(a*b)^2*(P.y^2*Q.y^2-P.x^2*Q.x^2)^2 := by unfold sumX; grobner
    rw [e, ey]
    grobner
  · have e : sumZ 2 (a*P.y^2) (a*P.x^2) (b*Q.y^2) (b*Q.x^2) =
        8*(a*b)^2*(P.y^2*Q.x^2-P.x^2*Q.y^2)^2 := by unfold sumZ; grobner
    rw [e, ex]
    have f : (2*a*b*invF H*D.y)^2 * R.x^2 =
        4*(a*b)^2*(invF H)^2*R.x^2*D.y^2 := by grobner
    rw [f, hd]
    grobner

private def baseMultiple (n : Nat) := scalarAction n basepoint

private theorem baseMultiple_onCurve (n : Nat) : OnCurve (baseMultiple n) :=
  scalarAction_onCurve n basepoint_onCurve

private theorem baseMultiple_class (n : Nat) :
    pointClass (baseMultiple n) (baseMultiple_onCurve n) = n • pointClass basepoint basepoint_onCurve :=
  pointClass_scalarAction n basepoint_onCurve

private theorem baseMultiple_double (m : Nat) :
    ProjEq (double (baseMultiple m)) (baseMultiple (2*m)) := by
  apply (pointClass_eq (hp := double_complete (baseMultiple_onCurve m))
    (hq := baseMultiple_onCurve _)).mp
  rw [Solidus416Core.EdwardsCoreProofs.pointClass_double (baseMultiple_onCurve m), baseMultiple_class, baseMultiple_class, smul_smul]

private theorem baseMultiple_add (m n : Nat) :
    ProjEq (add (baseMultiple m) (baseMultiple n)) (baseMultiple (m+n)) :=
  projEq_symm (scalarAction_add m n basepoint_onCurve)

private theorem baseMultiple_difference (m n : Nat) (h : m = n+1 ∨ n = m+1) :
    let D := add (baseMultiple m) (neg (baseMultiple n))
    D.y^2 = (2 : F)*D.x^2 ∧ D.x ≠ 0 := by
  let D := add (baseMultiple m) (neg (baseMultiple n))
  have hD := add_complete (baseMultiple_onCurve m) (neg_onCurve (baseMultiple_onCurve n))
  have classD : pointClass D hD =
      ((m : Int) - n) • pointClass basepoint basepoint_onCurve := by
    rw [pointClass_add (baseMultiple_onCurve m) (neg_onCurve (baseMultiple_onCurve n)),
      pointClass_neg (baseMultiple_onCurve n), baseMultiple_class, baseMultiple_class,
      ← natCast_zsmul, ← natCast_zsmul, sub_zsmul]
  let B := if m = n+1 then basepoint else neg basepoint
  have hB : OnCurve B := by
    unfold B
    split
    · exact basepoint_onCurve
    · exact neg_onCurve basepoint_onCurve
  have eq : ProjEq B D := by
    apply (pointClass_eq (hp := hB) (hq := hD)).mp
    rw [classD]
    rcases h with hm | hn
    · have e : B = basepoint := ite_eq_left hm
      rw [pointClass_eq_of_eq e hB basepoint_onCurve, show (m : Int) - n = 1 by omega, one_zsmul]
    · have e : B = neg basepoint := ite_eq_right (by omega)
      rw [pointClass_eq_of_eq e hB (neg_onCurve basepoint_onCurve), pointClass_neg basepoint_onCurve,
        show (m : Int) - n = -1 by omega, neg_one_zsmul]
  have bs : B.y^2 = (2 : F)*B.x^2 ∧ B.x ≠ 0 := by
    unfold B
    split
    · exact base_square_ratio
    · exact ⟨by
        change basepoint.y^2 = 2 * (-basepoint.x)^2
        have ratio := base_square_ratio.1
        clear * - ratio
        grobner,
        fun e => base_square_ratio.2 (by change -basepoint.x = 0 at e; grobner)⟩
  obtain ⟨a, ha, ay, ax⟩ := squareChart_congr hB hD eq
    (show SquareChart (B.y^2) (B.x^2) B from ⟨1, by decide, by grobner, by grobner⟩)
  change D.y^2 = (2 : F)*D.x^2 ∧ D.x ≠ 0
  have e : a * D.y^2 = (2 : F) * (a * D.x^2) := by
    rw [← ay, ← ax]
    exact bs.1
  have ai := inv_mul ha
  refine ⟨?_, fun e => sq_ne bs.2 (by rw [ax, e]; grobner)⟩
  clear * - e ai
  grobner

private def EdwardsLadderInvariant (s : LadderState) (m : Nat) : Prop :=
  let a := s.cswap s.swap
  SquareChart a.x2 a.z2 (baseMultiple m) ∧ SquareChart a.x3 a.z3 (baseMultiple (m+1))

private theorem edwards_ladder_step {x z u w : F} {m n : Nat}
    (h : SquareChart x z (baseMultiple m)) (j : SquareChart u w (baseMultiple n))
    (diff : m = n+1 ∨ n = m+1) :
    let r := ladder_step 2 x z u w
    SquareChart r.1 r.2.1 (baseMultiple (2*m)) ∧
      SquareChart r.2.2.1 r.2.2.2 (baseMultiple (m+n)) := by
  obtain ⟨e1,e2,e3,e4⟩ := step_values 2 x z u w
  have hP := baseMultiple_onCurve m
  have hQ := baseMultiple_onCurve n
  have ⟨hr, hn⟩ := baseMultiple_difference m n diff
  constructor
  · rw [e1, e2]
    exact squareChart_congr (double_complete hP) (baseMultiple_onCurve _)
      (baseMultiple_double m) (squareChart_double hP h)
  · rw [e3, e4]
    exact squareChart_congr (add_complete hP hQ) (baseMultiple_onCurve _)
      (baseMultiple_add m n) (squareChart_sum hP hQ h j hr hn)

private theorem edwards_ladder_round {s : LadderState} {m : Nat}
    (h : EdwardsLadderInvariant s m) (b : Bool) :
    EdwardsLadderInvariant (ladderRound 2 s b) (2*m+b.toNat) := by
  obtain ⟨lo, hi⟩ := h
  cases b
  · have next := edwards_ladder_step lo hi (Or.inr rfl)
    simp only [Bool.toNat_false, Nat.add_zero, EdwardsLadderInvariant]
    rw [show 2*m+1 = m+(m+1) by omega]
    cases s with | mk x z u w sw => cases sw <;> exact next
  · obtain ⟨dbl, sum⟩ := edwards_ladder_step hi lo (Or.inl rfl)
    simp only [Bool.toNat_true, EdwardsLadderInvariant]
    rw [show 2*m+1+1 = 2*(m+1) by omega, show 2*m+1 = (m+1)+m by omega]
    cases s with | mk x z u w sw => cases sw <;> exact ⟨sum,dbl⟩

private theorem edwards_ladder_rounds (k t : Nat) (s : LadderState) (m : Nat)
    (h : EdwardsLadderInvariant s m) :
    EdwardsLadderInvariant (ladderRounds k 2 t s) (m*2^t + k % 2^t) := by
  induction t generalizing m s with
  | zero =>
    simpa only [ladderRounds, Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero] using h
  | succ t ih =>
    have append : m*2^(t+1) + k % 2^(t+1) =
        (2*m+(k.testBit t).toNat)*2^t + k%2^t := by
      rw [Nat.mod_pow_succ, Nat.pow_succ, Nat.toNat_testBit]
      ring
    rw [ladderRounds, append]
    exact ih _ _ (edwards_ladder_round h _)

private theorem squareChart_output {x z : F} {P : Coords} (h : SquareChart x z P) :
    x * invF z = (montgomeryIsogeny P.x P.y).1 := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  by_cases h0 : P.x = 0
  · rw [h0, montgomeryIsogeny_zero]
    simp only [invF, show (0 : F)^2 = 0 by decide, Fin.mul_zero, inv_zero]
  · have hInv := inv_mul (mul_ne ha (sq_ne h0))
    have hX := inv_mul h0
    change a*P.y^2 * invF (a*P.x^2) = P.y^2 * (invF P.x)^2
    change a*P.x^2 * invF (a*P.x^2) = 1 at hInv
    change P.x * invF P.x = 1 at hX
    clear * - hInv hX
    grobner

attribute [local irreducible] ladderRounds montgomeryIsogeny

theorem x416_edwards_base (k : Nat) :
    x416 k 2 =
      let P := affineChart (scalarAction (clamp416 k % n) basepoint)
      (montgomeryIsogeny P.1 P.2).1.val := by
  let s : LadderState := ⟨1,0,2,1,false⟩
  have start : EdwardsLadderInvariant s 0 := by
    change SquareChart 1 0 identity ∧ SquareChart 2 1 (baseMultiple 1)
    refine ⟨⟨1, by decide, by decide, by decide⟩, ?_⟩
    have startG : SquareChart 2 1 basepoint := by
      refine ⟨invF (basepoint.x^2), ?_, ?_, ?_⟩
      · have h := inv_mul (sq_ne base_square_ratio.2)
        intro e
        change invF (basepoint.x^2) = 0 at e
        change basepoint.x^2 * invF (basepoint.x^2) = 1 at h
        rw [e, Lean.Grind.Semiring.mul_zero] at h
        exact (by decide : (0 : F) ≠ 1) h
      · rw [base_square_ratio.1]
        have h : basepoint.x^2 * invF (basepoint.x^2) = 1 := inv_mul (sq_ne base_square_ratio.2)
        clear * - h
        grobner
      · have h : basepoint.x^2 * invF (basepoint.x^2) = 1 := inv_mul (sq_ne base_square_ratio.2)
        exact (Fin.mul_comm _ _ |>.trans h).symm
    exact squareChart_congr basepoint_onCurve (baseMultiple_onCurve 1)
      (projEq_symm (add_identity_left basepoint_onCurve)) startG
  have finish := edwards_ladder_rounds (clamp416 k) 416 s 0 start
  rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (Solidus416Math.Montgomery.clamp_spec k).2.2] at finish
  let P := baseMultiple (clamp416 k % n)
  have hP := baseMultiple_onCurve (clamp416 k % n)
  have ⟨hc, he⟩ := Solidus416Core.EdwardsCoreProofs.affineChart_spec P hP
  have chart := squareChart_congr (baseMultiple_onCurve (clamp416 k)) hP
    (projEq_symm (basepoint_reduce (clamp416 k))) finish.1
  have normalized := squareChart_congr hP (affine_onCurve hc) (projEq_symm he) chart
  change (finishLadder (ladderRounds (clamp416 k) 2 416 s)).val = _
  unfold finishLadder
  exact congrArg Fin.val (squareChart_output normalized)

theorem bytes_value_injective : Function.Injective (@bytesToNat 52#usize) := by
  intro a b e
  have h : toByteVector a = toByteVector b := by
    rw [← toLEBytes_leBytes (toByteVector a), leBytes_toByteVector, e, ← leBytes_toByteVector,
      toLEBytes_leBytes]
  apply array_ext_of_reads
  intro i hi
  have hv := congrArg (fun (v : Vector UInt8 52) => v[i]'hi) h
  rw [vector_byte a i hi, vector_byte b i hi] at hv
  exact UScalar.eq_of_val_eq (congrArg UInt8.toNat hv)

theorem rust_x416_base_spec (scalar : Array U8 52#usize) :
    ∃ out, montgomery.x416_base scalar = ok out ∧
      montgomery.x416 scalar x416BasepointBytes = ok out ∧
      bytesToNat out = x416 (bytesToNat scalar) 2 ∧ bytesToNat out < p := by
  obtain ⟨k, ek, hk, lk⟩ := scalar_model scalar
  obtain ⟨P, eP, hP, lP⟩ := Solidus416Core.EdwardsBaseProofs.rust_edwards_mul_base_spec k hk
  obtain ⟨u, v, euv, hu, _, luv, _⟩ :=
    Solidus416Core.EdwardsCoreProofs.rust_edwards_to_montgomery_affine_spec P hP
  obtain ⟨out, eo, lo⟩ := rust_to_bytes_spec u hu
  have output : bytesToNat out = x416 (bytesToNat scalar) 2 := by
    rw [lo, x416_edwards_base]
    rw [lk] at lP
    have e := affine_chart_congr hP.2 (baseMultiple_onCurve _) lP
    exact congrArg (fun C : F × F => C.1.val) (luv.trans (congrArg (fun C : F × F => montgomeryIsogeny C.1 C.2) e))
  obtain ⟨ladder, el, ll, _⟩ := rust_x416_spec scalar x416BasepointBytes
  have eq : ladder = out := bytes_value_injective (by rw [ll, x416_basepoint_value, output])
  refine ⟨out, ?_, eq ▸ el, output, by rw [lo]; exact (toField u).isLt⟩
  simp +zetaHave only [montgomery.x416_base, (rust_clamp_spec scalar).1, ek, eP, euv,
    zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok]
  exact eo

end FixedBaseLadder

private theorem choice_of_binary (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    choiceOf (c == 1#u8) = c := by rcases hc with rfl | rfl <;> rfl

open Solidus416Math.Edwards in
private theorem affine_axis_torsion (x y : F) (h : AffineCurve x y)
    (e : x = 0 ∨ y = 0) : ProjEq (double (double (affine x y))) identity := by
  unfold ProjEq double affine identity AffineCurve at *
  dsimp only at *
  rcases e with rfl | rfl <;> exact ⟨by grobner, by grobner⟩

open Solidus416Math.Edwards in
open Solidus416Core.EdwardsCoreProofs (pointClass pointClass_eq pointClass_identity
  pointClass_scalarAction pointClass_double generator_prime_order affineChart_spec) in
private theorem base_chart_axes_aux (order k : Nat)
    (period : ProjEq (scalarAction order basepoint) identity)
    (minimal : ¬ ProjEq (scalarAction k basepoint) identity)
    (odd : order = order/4 * 4 + 1) :
    (affineChart (scalarAction k basepoint)).1 ≠ 0 ∧
      (affineChart (scalarAction k basepoint)).2 ≠ 0 := by
  let P := scalarAction k basepoint
  have hP : OnCurve P := scalarAction_onCurve k basepoint_onCurve
  let x := (affineChart P).1
  let y := (affineChart P).2
  have hxy : AffineCurve x y := (affineChart_spec P hP).1
  have hC := affine_onCurve hxy
  let g := pointClass basepoint basepoint_onCurve
  let C := pointClass (affine x y) hC
  have hc : C = k • g :=
    (pointClass_eq.mpr (affineChart_spec P hP).2).trans (pointClass_scalarAction k basepoint_onCurve)
  have hg : order • g = 0 :=
    (pointClass_scalarAction order basepoint_onCurve).symm.trans
      ((pointClass_eq.mpr period).trans pointClass_identity)
  have hnC : order • C = 0 := by
    rw [hc, smul_comm order k g, hg, smul_zero]
  have hne : C ≠ 0 := by
    intro he
    have e : pointClass P hP = pointClass identity identity_onCurve :=
      (pointClass_eq.mpr (affineChart_spec P hP).2).symm.trans (he.trans pointClass_identity.symm)
    exact minimal (pointClass_eq.mp e)
  have ht (e : x = 0 ∨ y = 0) : (4 : Nat) • C = 0 := by
    have axis := affine_axis_torsion x y hxy e
    have hp₁ := double_complete hC
    have l₁ := pointClass_double hC
    have l₂ := pointClass_double hp₁
    rw [l₁] at l₂
    have eq : pointClass (double (double (affine x y))) (double_complete hp₁) = 0 :=
      (pointClass_eq.mpr axis).trans pointClass_identity
    change (4 : Nat) • pointClass (affine x y) hC = 0
    rw [show (4 : Nat) = 2*2 by decide, mul_nsmul, ← l₂]
    exact eq
  have contradiction (e : x = 0 ∨ y = 0) : False := by
    have h := hnC
    conv at h => lhs; rw [odd]
    rw [add_nsmul, Nat.mul_comm (order/4) 4, mul_nsmul, ht e, smul_zero, zero_add, one_nsmul] at h
    exact hne h
  exact ⟨fun h => contradiction (.inl h), fun h => contradiction (.inr h)⟩

private theorem base_chart_axes (k : Nat) (hk : k < n) (h0 : k ≠ 0) :
    (affineChart (scalarAction k basepoint)).1 ≠ 0 ∧
      (affineChart (scalarAction k basepoint)).2 ≠ 0 :=
  base_chart_axes_aux n k Solidus416Math.Edwards.basepoint_period
    (Solidus416Core.EdwardsCoreProofs.generator_prime_order.2 k (Nat.pos_of_ne_zero h0) hk)
    (by decide)

private theorem base_coords_onCurve (secret : Array U8 52#usize) :
    OnMontgomery (stealthBaseCoords secret).1 (stealthBaseCoords secret).2 := by
  unfold stealthBaseCoords
  exact Solidus416Core.EdwardsCoreProofs.montgomeryIsogeny_onCurve
    (Solidus416Core.EdwardsCoreProofs.affineChart_spec _
      (Solidus416Math.Edwards.scalarAction_onCurve _ Solidus416Math.Edwards.basepoint_onCurve)).1

private theorem base_coords_zero (secret : Array U8 52#usize)
    (h : clamp416 (bytesToNat secret) % n = 0) : stealthBaseCoords secret = (0,0) := by
  unfold stealthBaseCoords
  rw [h, Solidus416Math.Edwards.scalarAction]
  change montgomeryIsogeny (affineChart Solidus416Math.Edwards.identity).1
    (affineChart Solidus416Math.Edwards.identity).2 = _
  have he : (affineChart Solidus416Math.Edwards.identity).1 = 0 := by
    change 0 * ((1 : F) ^ (p-2)) = 0
    exact Lean.Grind.Semiring.zero_mul _
  rw [he, Solidus416Core.EdwardsCoreProofs.montgomeryIsogeny_zero]

private theorem base_coords_nonexceptional (secret : Array U8 52#usize)
    (h : clamp416 (bytesToNat secret) % n ≠ 0) :
    (stealthBaseCoords secret).1 ≠ 0 ∧ (stealthBaseCoords secret).1 ≠ -1 := by
  have ⟨hx, hy⟩ := base_chart_axes _ (Nat.mod_lt _ Solidus416Math.n_pos) h
  let C := affineChart (scalarAction (clamp416 (bytesToNat secret) % n) basepoint)
  have hinv : C.1 ^ (p-2) ≠ 0 := by
    have hi := Solidus416Math.PrimeP.inv_mul hx
    intro ez
    change C.1 * (C.1 ^ (p-2)) = 1 at hi
    rw [ez] at hi
    have h01 : (0 : F) ≠ 1 := by decide
    apply h01
    calc
      0 = C.1 * 0 := by grobner
      _ = 1 := hi
  let w := C.2 * C.1 ^ (p-2)
  have hw : w ≠ 0 := Solidus416Math.PrimeP.mul_ne hy hinv
  have hp : (stealthBaseCoords secret).1 = w^2 := by
    change C.2^2 * (C.1 ^ (p-2))^2 = _
    unfold w
    grobner
  rw [hp]
  exact ⟨by
    have h := Solidus416Math.PrimeP.mul_ne hw hw
    intro z
    apply h
    rw [← z]
    grobner,
    Solidus416Math.PrimeP.minus_one_nonsquare w⟩

/-! The chord formulas agree with mathlib's affine Weierstrass group law.
This lets the torsion argument use the group law for the binary recursion
in the mathematical specification. -/

local instance : Fact (Nat.Prime p) :=
  ⟨Nat.prime_def_lt'.mpr ⟨by decide, Solidus416Math.PrimeP.p_prime⟩⟩

open scoped Fin.CommRing

private abbrev MField := ZMod p

private abbrev toM := ZMod.finEquiv p

private def W : WeierstrassCurve.Affine MField := ⟨0, toM A, 0, 1, 0⟩

private theorem montgomery_nonsingular {x y : F} (h : OnMontgomery x y) :
    W.Nonsingular (toM x) (toM y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  have eq : (toM y)^2 = (toM x)^3 + toM A*(toM x)^2 + toM x := by
    have e := congrArg toM (show y^2 = x^3 + A*x^2 + x from h)
    simpa only [map_pow, map_add, map_mul] using e
  change (toM y)^2 + 0*(toM x)*(toM y) + 0*(toM y) =
      (toM x)^3 + toM A*(toM x)^2 + 1*(toM x) + 0 ∧
    (0*(toM y) ≠ 3*(toM x)^2 + 2*toM A*(toM x) + 1 ∨
      toM y ≠ -(toM y) - 0*(toM x) - 0)
  constructor
  · simpa only [zero_mul, add_zero, one_mul] using eq
  · by_cases hy : y = 0
    · have hx : x = 0 := congrArg mU (Solidus416Math.Montgomery.affine_zero_ordinate (hy ▸ h))
      subst x
      subst y
      left
      simp only [map_zero, zero_pow (by decide : (2 : Nat) ≠ 0),
        mul_zero, zero_add]
      exact zero_ne_one
    · apply Or.inr
      intro e
      have hh : (2 : MField) * toM y ≠ 0 := mul_ne_zero (by decide) (fun z =>
        hy (toM.injective (z.trans (map_zero toM).symm)))
      apply hh
      clear * - e
      grobner

private def montGroup : MPoint → W.Point
  | .inf => 0
  | .affine x y h => .some (toM x) (toM y) (montgomery_nonsingular h)

private theorem montGroup_injective : Function.Injective montGroup := by
  intro P Q h
  cases P <;> cases Q
  · rfl
  · cases h
  · cases h
  · simp only [montGroup, WeierstrassCurve.Affine.Point.some.injEq, MPoint.affine.injEq] at h ⊢
    exact ⟨toM.injective h.1, toM.injective h.2⟩

private theorem invF_eq_inv (x : F) : toM (invF x) = (toM x)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    rw [invF, Solidus416Math.PrimeP.inv_zero, map_zero, inv_zero]
  · have h := congrArg toM (Solidus416Math.PrimeP.inv_mul hx)
    change toM (x * invF x) = toM 1 at h
    rw [map_mul, map_one] at h
    exact (inv_eq_of_mul_eq_one_right h).symm

private theorem montGroup_double (P : MPoint) : montGroup (mDouble P) = montGroup P + montGroup P := by
  cases P with
  | inf => exact (zero_add _).symm
  | affine x y h =>
    by_cases hy : y = 0
    · subst y
      rw [mDouble, dite_eq_left rfl]
      exact (WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
        change toM 0 = -(toM 0) - 0*(toM x) - 0
        simp only [map_zero, neg_zero, zero_mul, sub_zero])).symm
    · obtain ⟨_, e⟩ := affine_double_coords h hy
      rw [e]
      change _ = WeierstrassCurve.Affine.Point.some (toM x) (toM y) (montgomery_nonsingular h) +
        WeierstrassCurve.Affine.Point.some (toM x) (toM y) (montgomery_nonsingular h)
      have hn : toM y ≠ W.negY (toM x) (toM y) := by
        change toM y ≠ -(toM y) - 0*(toM x) - 0
        intro e
        have h2 : (2 : MField) ≠ 0 := by decide
        have hy' : toM y ≠ 0 := fun z => hy (toM.injective (z.trans (map_zero toM).symm))
        apply mul_ne_zero h2 hy'
        clear * - e
        grobner
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn]
      simp only [montGroup, WeierstrassCurve.Affine.Point.some.injEq]
      have hs : W.slope (toM x) (toM x) (toM y) (toM y) =
          toM ((3*x^2+2*A*x+1)*invF (2*y)) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn]
        change _ / (toM y - (-(toM y) - 0*(toM x) - 0)) = _
        simp only [W, map_mul, map_add, map_pow, map_ofNat, map_one, zero_mul, sub_zero]
        have e₂ : toM y - (-(toM y)) = 2*toM y := by ring
        rw [e₂, div_eq_mul_inv, invF_eq_inv, map_mul, map_ofNat]
      rw [hs]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, W,
        map_sub, map_mul, map_pow, zero_mul, add_zero, sub_zero]
      constructor <;> first | trivial | ring

private theorem montGroup_add (P Q : MPoint) :
    montGroup (mAdd P Q) = montGroup P + montGroup Q := by
  cases P with
  | inf => exact (zero_add _).symm
  | affine x y h =>
    cases Q with
    | inf => exact (add_zero _).symm
    | affine u v j =>
      by_cases hx : u = x
      · subst u
        by_cases hv : v = y
        · subst v
          rw [mAdd, dite_eq_left rfl, ite_eq_left rfl]
          exact montGroup_double _
        · have hneg : v = -y := by
            have hh : (v-y)*(v+y) = 0 := by unfold OnMontgomery at h j; grobner
            rcases Solidus416Math.PrimeP.zero_product hh with he | he
            · exact (hv (by clear * - he; grobner)).elim
            · clear * - he
              grobner
          rw [mAdd, dite_eq_left rfl, ite_eq_right hv]
          exact (WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
            change toM y = -(toM v) - 0*(toM x) - 0
            rw [hneg, map_neg, neg_neg, zero_mul, sub_zero, sub_zero])).symm
      · obtain ⟨_, e⟩ := affine_add_coords h j hx
        rw [e]
        change _ = WeierstrassCurve.Affine.Point.some (toM x) (toM y) (montgomery_nonsingular h) +
          WeierstrassCurve.Affine.Point.some (toM u) (toM v) (montgomery_nonsingular j)
        have hxu : toM x ≠ toM u := fun he => hx (toM.injective he.symm)
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxu]
        simp only [montGroup, WeierstrassCurve.Affine.Point.some.injEq]
        have hs : W.slope (toM x) (toM u) (toM y) (toM v) = toM ((v-y)*invF (u-x)) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hxu, map_mul, map_sub, invF_eq_inv, map_sub]
          have e₁ : toM y - toM v = -(toM v - toM y) := by ring
          have e₂ : toM x - toM u = -(toM u - toM x) := by ring
          rw [e₁, e₂, neg_div_neg_eq, div_eq_mul_inv]
        rw [hs]
        simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, W,
          map_sub, map_mul, map_pow, zero_mul, add_zero, sub_zero]
        constructor <;> first | trivial | ring

private theorem montGroup_neg (P : MPoint) : montGroup (mNeg P) = -montGroup P := by
  cases P with
  | inf => exact (neg_zero : -(0 : W.Point) = 0).symm
  | affine x y h =>
    rw [mNeg]
    change _ = -WeierstrassCurve.Affine.Point.some (toM x) (toM y) (montgomery_nonsingular h)
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [montGroup, WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨True.intro, ?_⟩
    change toM (-y) = -(toM y) - 0*(toM x) - 0
    rw [map_neg, zero_mul, sub_zero, sub_zero]

private theorem montGroup_mul (k : Nat) (P : MPoint) : montGroup (mMul k P) = k • montGroup P := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst k
      rw [mMul]
      simp only [ite_true, montGroup, zero_nsmul]
    by_cases h1 : k = 1
    · subst k
      rw [mMul]
      simp only [Nat.one_ne_zero, ite_true, ite_false, one_nsmul]
    rw [mMul, ite_eq_right h0, ite_eq_right h1]
    by_cases he : k % 2 = 0
    · rw [ite_eq_left he, montGroup_double, ih (k/2) (by omega), ← add_nsmul]
      congr 1
      omega
    · rw [ite_eq_right he, montGroup_add, ih (k/2) (by omega), ih (k/2+1) (by omega),
        ← add_nsmul]
      congr 1
      omega

private theorem q4_mul_three : mMul 3 Q_4 = mNeg Q_4 := by
  apply montGroup_injective
  rw [montGroup_mul, montGroup_neg]
  have h := congrArg montGroup (Solidus416Math.Montgomery.mMul_four_q4 1)
  rw [montGroup_mul] at h
  change (4 : Nat) • montGroup Q_4 = 0 at h
  rw [show (4 : Nat) = 3+1 by decide, add_nsmul, one_nsmul] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem clamped_coset_mul (k c : Nat) (P : MPoint) :
    mMul (clamp416 k) (mAdd P (mMul c Q_4)) = mMul (clamp416 k) P := by
  have h := (Solidus416Math.Montgomery.clamp_spec k).1
  have hq : clamp416 k • montGroup Q_4 = 0 := by
    rw [← montGroup_mul, show clamp416 k = 4*(clamp416 k/4) by omega,
      Solidus416Math.Montgomery.mMul_four_q4]
    rfl
  apply montGroup_injective
  simp only [montGroup_mul, montGroup_add, nsmul_add,
    smul_comm (clamp416 k) c (montGroup Q_4), hq, nsmul_zero, add_zero]

private theorem coset_val (tweak : U8) :
    (stealthCoset tweak).val = tweak.val % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2

private theorem eq_coset_val (tweak : U8) (c : U8) :
    stealthCoset tweak = c ↔ (stealthCoset tweak).val = c.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem neg_square_quotient (s r : F) (h : r^2 = -(s^2)) (hi : s*invF s = 1) :
    (r * invF s)^2 = -1 := by
  have h1 := congrArg (fun t : F => t * (invF s)^2) h
  have h2 := congrArg (fun t : F => t^2) hi
  grobner

private theorem encode_q4_x (negative : Bool) :
    Solidus416Math.Montgomery.ell2_encode (-1) negative = none := by
  let s : F :=
    149305799401912033469489008172588766106495924322153036952119910133655208660467166375010312207966695140987883142914650209994284
  have hs : s^2 = A-1 := by decide
  have hi := Solidus416Math.PrimeP.inv_mul (show s ≠ 0 by decide)
  change s*invF s = 1 at hi
  have hnonsq (r : F) : r^2 ≠ 1-A := by
    intro hr
    apply Solidus416Math.PrimeP.minus_one_nonsquare (r * invF s)
    exact neg_square_quotient s r (by rw [hs, hr]; clear * -; grobner) hi
  cases negative
  · unfold Solidus416Math.Montgomery.ell2_encode
    rw [ite_eq_right (by decide : ¬ ((-1 : F) = 0 ∨ -1+A = 0))]
    change (if (Solidus416Math.PrimeP.sqrtRatioM1 (-1+A) (-1)).1 then
      some (Solidus416Math.PrimeP.sqrtRatioM1 (-1+A) (-1)).2 else none) = _
    split
    · rename_i h
      have he := (Solidus416Math.PrimeP.ratio_ok _ _).mp h
      exact (hnonsq (Solidus416Math.PrimeP.sqrtRatioM1 (-1+A) (-1)).2
        (by clear * - he; grobner)).elim
    · rfl
  · unfold Solidus416Math.Montgomery.ell2_encode
    rw [ite_eq_right (by decide : ¬ ((-1 : F) = 0 ∨ -1+A = 0))]
    change (if (Solidus416Math.PrimeP.sqrtRatioM1 (-1) (-1+A)).1 then
      some (Solidus416Math.PrimeP.sqrtRatioM1 (-1) (-1+A)).2 else none) = _
    split
    · rename_i h
      have he := (Solidus416Math.PrimeP.ratio_ok _ _).mp h
      exact (hnonsq ((-1+A) * (Solidus416Math.PrimeP.sqrtRatioM1 (-1) (-1+A)).2)
        (by clear * - he; grobner)).elim
    · rfl

private theorem encode_zero_x (negative : Bool) :
    Solidus416Math.Montgomery.ell2_encode 0 negative = none := by
  unfold Solidus416Math.Montgomery.ell2_encode
  rw [ite_eq_left (Or.inl rfl)]

private theorem zero_scalar_rep (tweak : U8) :
    let shifted := stealthCoordinates 0 0 true tweak
    Solidus416Math.Montgomery.ell2_encode shifted.1 (decide (shifted.2.val % 2 = 1)) = none := by
  unfold stealthCoordinates
  dsimp only
  split
  · exact encode_q4_x _
  · split
    · have h : ((0 : F)+1) * invF (0*(0+1)) = 0 := by
        rw [Lean.Grind.Semiring.zero_mul, invF, Solidus416Math.PrimeP.inv_zero,
          Lean.Grind.Semiring.mul_zero]
      rw [h]
      exact encode_zero_x _
    · split
      · exact encode_q4_x _
      · exact encode_zero_x _

/-- The Montgomery affine lift of the Edwards basepoint multiple specified by the
clamped and reduced secret. -/
def stealthBasePoint (secret : Array U8 52#usize) : MPoint :=
  .affine (stealthBaseCoords secret).1 (stealthBaseCoords secret).2 (base_coords_onCurve secret)

def stealthShiftedPoint (secret : Array U8 52#usize) (tweak : U8) : MPoint :=
  let P := stealthBasePoint secret
  mAdd (if tweak.val.testBit 3 then mNeg P else P) (mMul (stealthCoset tweak).val Q_4)

private theorem pointCoords_onCurve (P : MPoint) : OnMontgomery (pointCoords P).1 (pointCoords P).2 := by
  cases P with
  | inf => change OnMontgomery 0 0; unfold OnMontgomery; decide
  | affine x y h => exact h

private theorem pointCoords_mU (P : MPoint) : (pointCoords P).1 = mU P := by cases P <;> rfl

private theorem stealth_point_coords (secret : Array U8 52#usize) (tweak : U8)
    (h : clamp416 (bytesToNat secret) % n ≠ 0) :
    stealthCoordinates (stealthBaseCoords secret).1 (stealthBaseCoords secret).2 false tweak =
      pointCoords (stealthShiftedPoint secret tweak) := by
  obtain ⟨h0, h1⟩ := base_coords_nonexceptional secret h
  let u := (stealthBaseCoords secret).1
  let v := (stealthBaseCoords secret).2
  let y := if tweak.val.testBit 3 then -v else v
  have hy : OnMontgomery u y := by
    have hv := base_coords_onCurve secret
    unfold y
    split
    · change v^2 = u^3+A*u^2+u at hv
      unfold OnMontgomery
      grobner
    · exact hv
  have hp : (if tweak.val.testBit 3 then mNeg (stealthBasePoint secret) else stealthBasePoint secret) =
      .affine u y hy := by
    unfold y
    split <;> rfl
  obtain ⟨iu, iu1⟩ := split_inverse u h0 h1
  unfold stealthShiftedPoint stealthCoordinates
  dsimp only
  change _ = pointCoords (mAdd (if tweak.val.testBit 3 then mNeg (stealthBasePoint secret)
    else stealthBasePoint secret) (mMul (stealthCoset tweak).val Q_4))
  rw [hp]
  split
  · rename_i e
    have ec : (stealthCoset tweak).val = 3 := congrArg UScalar.val e
    change shiftQ4 u y (u*invF (u*(u+1))) (-Solidus416Math.Montgomery.Q4_V) false = _
    rw [ec, q4_mul_three, iu1]
    exact shiftQ4_coords hy (by
      have hv := Solidus416Math.Montgomery.Q_4_onCurve
      unfold OnMontgomery at *
      grobner) h1
  · split
    · rename_i e
      have ec : (stealthCoset tweak).val = 2 := congrArg UScalar.val e
      change ((u+1)*invF (u*(u+1)), -y*((u+1)*invF (u*(u+1)))^2) = _
      rw [ec, Solidus416Math.Montgomery.q4_mul_two, iu]
      exact (add_origin_coords hy h0).symm
    · split
      · rename_i e
        have ec : (stealthCoset tweak).val = 1 := congrArg UScalar.val e
        change shiftQ4 u y (u*invF (u*(u+1))) Solidus416Math.Montgomery.Q4_V false = _
        rw [ec, show mMul 1 Q_4 = Q_4 by rw [mMul]; rfl, iu1]
        exact shiftQ4_coords hy Solidus416Math.Montgomery.Q_4_onCurve h1
      · rename_i h3 h2 h1'
        have hb := Nat.mod_lt tweak.val (by decide : 0 < 4)
        rw [← coset_val tweak] at hb
        have z : (stealthCoset tweak).val = 0 := by
          have e3 := fun e => h3 ((eq_coset_val tweak 3#u8).mpr e)
          have e2 := fun e => h2 ((eq_coset_val tweak 2#u8).mpr e)
          have e1 := fun e => h1' ((eq_coset_val tweak 1#u8).mpr e)
          change (stealthCoset tweak).val ≠ 3 at e3
          change (stealthCoset tweak).val ≠ 2 at e2
          change (stealthCoset tweak).val ≠ 1 at e1
          omega
        rw [z, show mMul 0 Q_4 = .inf by rw [mMul]; rfl]
        rfl

private theorem fieldOption_sign (c : U8) (r : F) (deny sign : Bool)
    (hc : c = 0#u8 ∨ c = 1#u8) :
    fieldOption (choiceOf ((c == 1#u8) && !deny)) (if sign then -r else r) =
      (if deny then none else (fieldOption c r).map (fun r => if sign then -r else r)) := by
  rcases hc with rfl | rfl <;> cases deny <;> cases sign <;> rfl

theorem rust_ell2_encode_stealth_raw_spec (secret : Array U8 52#usize) (tweak : U8) :
    ∃ opt, montgomery.ell2_encode_stealth secret tweak = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧ bytesToNat opt.value < p ∧
      let P := stealthBaseCoords secret
      let infinity := decide (clamp416 (bytesToNat secret) % n = 0)
      let shifted := stealthCoordinates P.1 P.2 infinity tweak
      let rep := Solidus416Math.Montgomery.ell2_encode shifted.1 (decide (shifted.2.val % 2 = 1))
      fieldOption opt.flag (residue (bytesToNat opt.value)) =
        (if infinity && decide (stealthCoset tweak = 0#u8) then none
          else rep.map (fun r => if tweak.val.testBit 2 then -r else r)) := by
  obtain ⟨k, ek, hk, lk⟩ := scalar_model secret
  obtain ⟨ep, eep, hep, lep⟩ := Solidus416Core.EdwardsBaseProofs.rust_edwards_mul_base_spec k hk
  obtain ⟨u, v, euv, hu, hv, luv, _⟩ :=
    Solidus416Core.EdwardsCoreProofs.rust_edwards_to_montgomery_affine_spec ep hep
  have lbase : (toField u, toField v) = stealthBaseCoords secret := by
    rw [lk] at lep
    have h := affine_chart_congr hep.2
      (Solidus416Math.Edwards.scalarAction_onCurve _ Solidus416Math.Edwards.basepoint_onCurve) lep
    rw [luv, h]
    rfl
  let infinity := decide (Solidus416Core.ScalarProofs.toNatRust k = 0)
  let coset := stealthCoset tweak
  let negP := tweak.val.testBit 3
  let sign := tweak.val.testBit 2
  have einf : scalar.Scalar.is_zero k = ok (choiceOf infinity) := by
    rw [Solidus416Core.ScalarCompleteProofs.rust_scalar_is_zero_spec]
    simp only [infinity, choiceOf, decide_eq_true_eq]
  obtain ⟨nv, env, hnv, lnv⟩ := rust_neg_spec v hv
  obtain ⟨b3, eb3, lb3⟩ := tweak_bit tweak 3#i32 (by decide) (by decide)
  obtain ⟨b2, eb2, lb2⟩ := tweak_bit tweak 2#i32 (by decide) (by decide)
  let y := if negP then nv else v
  obtain ⟨ey, hy⟩ := select_choice v nv hv hnv negP
  have ly : toField y = if negP then -toField v else toField v := by
    change toField (if negP then nv else v) = _
    by_cases hb : negP = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      exact lnv
    · rw [ite_eq_right hb, ite_eq_right hb]
  obtain ⟨one, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨u1, eu1, hu1, lu1⟩ := rust_add_spec u one hu ho
  obtain ⟨prod, eprod, hprod, lprod⟩ := rust_mul_spec u u1 hu hu1
  obtain ⟨inv, ei, hi, li, _, _⟩ := rust_invert_spec prod hprod
  obtain ⟨invU, eiu, hiu, liu⟩ := rust_mul_spec u1 inv hu1 hi
  obtain ⟨invU1, eiu1, hiu1, liu1⟩ := rust_mul_spec u inv hu hi
  obtain ⟨q1, eq1, hq1x, hq1y, lq1⟩ :=
    rust_add_q4_spec u y invU1 montgomery.Q4_V infinity hu hy hiu1 q4_v_valid
  obtain ⟨ny, eny, hny, lny⟩ := rust_neg_spec y hy
  obtain ⟨invU2, eiu2, hiu2, liu2⟩ := rust_square_spec invU hiu
  obtain ⟨y2, ey2, hy2, ly2⟩ := rust_mul_spec ny invU2 hny hiu2
  obtain ⟨nq, enq, hnq, lnq⟩ := rust_neg_spec montgomery.Q4_V q4_v_valid
  obtain ⟨q3, eq3, hq3x, hq3y, lq3⟩ :=
    rust_add_q4_spec u y invU1 nq infinity hu hy hiu1 hnq
  let shifts : Array (Array FieldElement 2#usize) 3#usize :=
    Array.make 3#usize [q1, Array.make 2#usize [invU, y2], q3]
  have hs : ∀ i < 3, ValidRust (shifts[i]!)[0]! ∧ ValidRust (shifts[i]!)[1]! := by
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact ⟨hq1x, hq1y⟩
    · exact ⟨hiu, hy2⟩
    · exact ⟨hq3x, hq3y⟩
  let sel := if coset = 3#u8 then ((shifts[2]!)[0]!, (shifts[2]!)[1]!)
    else if coset = 2#u8 then ((shifts[1]!)[0]!, (shifts[1]!)[1]!)
    else if coset = 1#u8 then ((shifts[0]!)[0]!, (shifts[0]!)[1]!) else (u, y)
  obtain ⟨es, hsx, hsy⟩ := stealth_select shifts coset u y hu hy hs
  have lsel : (toField sel.1, toField sel.2) =
      stealthCoordinates (toField u) (toField v) infinity tweak := by
    have invModel : toField inv = invF (toField u * (toField u+1)) := by
      rw [li, lprod, lu1, lo]
      rfl
    have im : toField invU = (toField u+1) * invF (toField u * (toField u+1)) := by
      rw [liu, lu1, lo, invModel]
    have im1 : toField invU1 = toField u * invF (toField u * (toField u+1)) := by
      rw [liu1, invModel]
    change (toField sel.1, toField sel.2) = _
    unfold sel stealthCoordinates
    simp only
    change _ = (if coset = 3#u8 then _ else if coset = 2#u8 then _
      else if coset = 1#u8 then _ else _)
    split
    · change (toField q3[0]!, toField q3[1]!) = _
      rw [lq3, im1, ly, lnq, q4_v_value]
    · split
      · change (toField invU, toField y2) = _
        rw [ly2, lny, liu2, im, ly]
      · split
        · change (toField q1[0]!, toField q1[1]!) = _
          rw [lq1, im1, ly, q4_v_value]
        · change (toField u, toField y) = _
          rw [ly]
  let negY := decide ((toField sel.2).val % 2 = 1)
  have enegY : FieldElement.is_negative sel.2 = ok (choiceOf negY) := by
    rw [rust_is_negative_spec _ hsy]
    simp only [negY, choiceOf, decide_eq_true_eq]
    rfl
  obtain ⟨c, r, er, hr, hc, lr, _⟩ := rust_ell2_encode_field_spec sel.1 hsx negY
  let valid := (c == 1#u8) && !(infinity && decide (coset = 0#u8))
  obtain ⟨nr, enr, hnr, lnr⟩ := rust_neg_spec r hr
  let signed := if sign then nr else r
  obtain ⟨esign, hsign⟩ := select_choice r nr hr hnr sign
  obtain ⟨out, eout, lout⟩ := rust_to_bytes_spec signed hsign
  have lsign : toField signed = if sign then -toField r else toField r := by
    change toField (if sign then nr else r) = _
    by_cases hb : sign = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      exact lnr
    · rw [ite_eq_right hb, ite_eq_right hb]
  have canon : bytesToNat out < p := by rw [lout]; exact (toField signed).isLt
  refine ⟨⟨out, choiceOf valid⟩, ?_, ?_, canon, ?_⟩
  · have eb3' : (b3 &&& 1#u8) = choiceOf negP := lb3
    have eb2' : (b2 &&& 1#u8) = choiceOf sign := lb2
    have eand : c &&& choiceOf (!(infinity && decide (coset = 0#u8))) = choiceOf valid := by
      exact (congrArg (fun b => b &&& choiceOf (!(infinity && decide (coset = 0#u8))))
        (choice_of_binary c hc).symm).trans (choice_and _ _)
    have es' : montgomery.ell2_encode_stealth_loop u y shifts coset 0#usize =
        ok (sel.1, sel.2) := es
    have ey' : FieldElement.Insts.SubtleConditionallySelectable.conditional_select v nv
        (choiceOf negP) = ok y := ey
    have esign' : FieldElement.Insts.SubtleConditionallySelectable.conditional_select r nr
        (choiceOf sign) = ok signed := esign
    simp only [montgomery.ell2_encode_stealth, (rust_clamp_spec secret).1,
      zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      bind_ok, ek, eep, euv]
    change Std.bind (FieldElement.Insts.CoreOpsArithNegFieldElement.neg v) _ = _
    simp only [rust_neg_trait, env, bind_ok, eb3, lift, eb3',
      subtle.Choice.Insts.CoreConvertFromU8.from, ey']
    simp only [einf, bind_ok, eo, rust_add_trait, eu1, rust_mul_trait, eprod, ei, eiu, eiu1,
      eq1, eny, eiu2, ey2, enq, eq3, show tweak &&& 3#u8 = coset from rfl]
    change Std.bind (montgomery.ell2_encode_stealth_loop u y shifts coset 0#usize) _ = _
    rw [es', bind_ok]
    change Std.bind (FieldElement.is_negative sel.2) _ = _
    rw [enegY, bind_ok]
    rw [er, bind_ok]
    change Std.bind (_root_.U8.Insts.SubtleConstantTimeEq.ct_eq coset 0#u8) _ = _
    have ec : _root_.U8.Insts.SubtleConstantTimeEq.ct_eq coset 0#u8 =
        ok (choiceOf (decide (coset = 0#u8))) := byte_choice_eq coset 0#u8
    simp only [ec, bind_ok, subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand, choice_and,
      subtle.Choice.Insts.CoreOpsBitNotChoice.not, choice_not, eand,
      enr, eb2, eb2', esign', eout, subtle.CtOption.new]
  · cases valid <;> first | exact Or.inl rfl | exact Or.inr rfl
  · dsimp only
    rw [← lbase, ← lk, ← lsel, lout, residue_val, lsign]
    change fieldOption (choiceOf valid) (if sign then -toField r else toField r) =
      (if infinity && decide (coset = 0#u8) then none else
        (Solidus416Math.Montgomery.ell2_encode (toField sel.1) negY).map
          (fun r => if sign then -r else r))
    rw [← lr]
    exact fieldOption_sign c (toField r) _ sign hc

theorem rust_ell2_encode_stealth_spec (secret : Array U8 52#usize) (tweak : U8) :
    ∃ opt, montgomery.ell2_encode_stealth secret tweak = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧ bytesToNat opt.value < p ∧
      (opt.flag = 1#u8 → ∃ dec, montgomery.ell2_decode opt.value = ok dec ∧
        bytesToNat dec = (mU (stealthShiftedPoint secret tweak)).val) := by
  obtain ⟨opt, eo, hc, hp, hm⟩ := rust_ell2_encode_stealth_raw_spec secret tweak
  refine ⟨opt, eo, hc, hp, ?_⟩
  intro h
  dsimp only at hm
  rw [fieldOption, ite_eq_left h] at hm
  have hk : clamp416 (bytesToNat secret) % n ≠ 0 := by
    intro hk
    have hi : decide (clamp416 (bytesToNat secret) % n = 0) = true := decide_eq_true hk
    rw [hi, base_coords_zero secret hk] at hm
    change some (residue (bytesToNat opt.value)) =
      (if true && decide (stealthCoset tweak = 0#u8) then none
        else (Solidus416Math.Montgomery.ell2_encode (stealthCoordinates 0 0 true tweak).1
          (decide ((stealthCoordinates 0 0 true tweak).2.val % 2 = 1))).map _) at hm
    rw [zero_scalar_rep tweak, Option.map_none, ite_self] at hm
    exact (Option.some_ne_none _) hm
  have hi : decide (clamp416 (bytesToNat secret) % n = 0) = false := decide_eq_false hk
  rw [hi] at hm
  let shifted := stealthCoordinates (stealthBaseCoords secret).1 (stealthBaseCoords secret).2 false tweak
  have repEq : some (residue (bytesToNat opt.value)) =
      (Solidus416Math.Montgomery.ell2_encode shifted.1 (decide (shifted.2.val % 2 = 1))).map
        (fun r => if tweak.val.testBit 2 then -r else r) := hm
  change some (residue (bytesToNat opt.value)) =
      (Solidus416Math.Montgomery.ell2_encode
        (stealthCoordinates (stealthBaseCoords secret).1 (stealthBaseCoords secret).2 false tweak).1
        (decide ((stealthCoordinates (stealthBaseCoords secret).1
          (stealthBaseCoords secret).2 false tweak).2.val % 2 = 1))).map _ at repEq
  rw [stealth_point_coords secret tweak hk] at repEq
  let P := stealthShiftedPoint secret tweak
  let ecc := Solidus416Math.Montgomery.ell2_encode (pointCoords P).1
    (decide ((pointCoords P).2.val % 2 = 1))
  change some (residue (bytesToNat opt.value)) =
    ecc.map (fun r => if tweak.val.testBit 2 then -r else r) at repEq
  cases he : ecc with
  | none =>
    rw [he] at repEq
    exact False.elim (Option.some_ne_none _ repEq)
  | some r =>
    rw [he] at repEq
    have hr : residue (bytesToNat opt.value) = if tweak.val.testBit 2 then -r else r :=
      Option.some.inj repEq
    obtain ⟨dec, ed, _, hd, _⟩ := rust_ell2_decode_spec opt.value
    refine ⟨dec, ed, ?_⟩
    have rt := Solidus416Math.Montgomery.ell2_encode_round_trip (pointCoords_onCurve P) he
    have ee : Solidus416Math.Montgomery.ell2_decode (residue (bytesToNat opt.value)) = mU P := by
      rw [hr, ← pointCoords_mU P]
      split
      · rw [Solidus416Math.Montgomery.ell2_decode_neg, rt]
      · rw [rt]
    exact hd.trans (congrArg Fin.val ee)

theorem rust_ell2_encode_stealth_x416_spec (secret bobSecret : Array U8 52#usize)
    (tweak : U8) (opt : subtle.CtOption (Array U8 52#usize))
    (eo : montgomery.ell2_encode_stealth secret tweak = ok opt) (h : opt.flag = 1#u8) :
    ∃ dec out, montgomery.ell2_decode opt.value = ok dec ∧
      montgomery.x416 bobSecret dec = ok out ∧
      bytesToNat out = (mU (mMul (clamp416 (bytesToNat bobSecret)) (stealthBasePoint secret))).val := by
  obtain ⟨opt', eo', _, _, hd⟩ := rust_ell2_encode_stealth_spec secret tweak
  have eq := Result.ok_injective (eo'.symm.trans eo)
  subst opt'
  obtain ⟨dec, ed, ld⟩ := hd h
  obtain ⟨out, eout, lout, _⟩ := rust_x416_spec bobSecret dec
  have hu : mU (stealthShiftedPoint secret tweak) = residue (bytesToNat dec) := by
    rw [ld, residue_val]
  refine ⟨dec, out, ed, eout, ?_⟩
  rw [lout, x416_spec _ _ _ hu]
  unfold stealthShiftedPoint
  rw [clamped_coset_mul]
  split
  · rw [Solidus416Math.Montgomery.scalar_u_neg]
  · rfl

end Solidus416Core.MontgomeryProofs
