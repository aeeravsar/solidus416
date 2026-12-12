import Solidus416Core.MontgomeryProofs
import Solidus416IfmaCore.FieldLaneProofs
import Solidus416IfmaCore.EdwardsCombProofs
import Solidus416IfmaCore.FieldInversionProofs

/-! Scalar clamping and basepoint dispatch in the IFMA X416 MIR. -/

open Aeneas Aeneas.Std Result ControlFlow
open Solidus416Core.FieldProofs (bytesToNat leDigits leDigits_append index_ok loop_last loop_next next_index read_set update_ok sub_ok)
open solidus416_ifma solidus416_ifma.portable

set_option Elab.async false
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024

namespace Solidus416IfmaCore.MontgomeryProofs

abbrev Bytes := Array U8 52#usize

def clampBytes (s : Bytes) : Bytes := Solidus416Core.MontgomeryProofs.clampArray s

theorem clamp (s : Bytes) : montgomery.clamp s = ok (clampBytes s) := by
  simp (disch := decide) only [montgomery.clamp, index_ok, update_ok, bind_ok, lift]
  rfl

theorem clamp_value (s : Bytes) :
    bytesToNat (clampBytes s) = Solidus416Math.Montgomery.clamp416 (bytesToNat s) :=
  Solidus416Core.MontgomeryProofs.clamp_array s

theorem batch_clamp (s : Array Bytes 8#usize) :
    ∃ r, montgomery.clamp_batch8 s = ok ⟨r⟩ ∧
      ∀ l < 8, bytesToNat r[l]! = Solidus416Math.Montgomery.clamp416 (bytesToNat s[l]!) := by
  let body (st : solidus416_ifma.zeroize.Zeroizing (Array Bytes 8#usize) × Usize) :=
    montgomery.clamp_batch8_loop.body st.1 st.2
  have run (out : Array Bytes 8#usize) (i : Usize) (hi : i.val ≤ 8)
      (pre : ∀ j < i.val, out[j]! = clampBytes s[j]!)
      (after : ∀ j < 8, i.val ≤ j → out[j]! = s[j]!) :
      ∃ r, loop body (⟨out⟩,i) = ok ⟨r⟩ ∧
        ∀ j < 8, r[j]! = clampBytes s[j]! := by
    generalize hm : 8 - i.val = m
    induction m generalizing out i with
    | zero =>
      have eq : i = 8#usize := UScalar.eq_of_val_eq (show i.val = 8 by omega)
      subst i
      exact ⟨out, loop_last (by
        simp only [body, montgomery.clamp_batch8_loop.body, show ¬(8#usize : Usize) < 8#usize by decide,
          ite_false]), pre⟩
    | succ m ih =>
      have ilt : i.val < 8 := by omega
      let j := Usize.ofNat (i.val + 1) (Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide))
      have hj : j.val = i.val + 1 := rfl
      have inc : i + 1#usize = ok j :=
        next_index _ _ (Nat.le_trans (by change i.val + 1 ≤ 8; omega) (by decide))
      let x := clampBytes out[i.val]!
      have step : body (⟨out⟩,i) = ok (cont (⟨out.set i x⟩,j)) := by
        simp only [body, montgomery.clamp_batch8_loop.body, show i < 8#usize from ilt, ite_true,
          solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Array.index_mut_usize,
          bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, clamp, inc]
        change (do
          let u ← Array.index_usize out i
          ok (cont (solidus416_ifma.zeroize.Zeroizing.mk (out.set i (clampBytes u)), j))) = _
        exact (congrArg
          (fun op => Std.bind op (fun u =>
            ok (cont (solidus416_ifma.zeroize.Zeroizing.mk (out.set i (clampBytes u)), j))))
          (index_ok out i ilt)).trans (bind_ok _ _)
      obtain ⟨r, er, hr⟩ := ih (out.set i x) j (by omega) (fun n hn => by
        by_cases e : i.val = n
        · rw [read_set out i x n e (show n < 8 by omega)]
          unfold x
          rw [after i.val ilt (Nat.le_refl _), e]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ e]
          exact pre n (by omega))
        (fun n hn hge => by
          rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ n)]
          exact after n hn (by omega)) (by omega)
      exact ⟨r, loop_next step er, hr⟩
  obtain ⟨r, er, hr⟩ := run s 0#usize (by decide)
    (fun j hj => (Nat.not_lt_zero j hj).elim) (fun _ _ _ => rfl)
  refine ⟨r, ?_, fun l hl => ?_⟩
  · simpa only [montgomery.clamp_batch8, montgomery.clamp_batch8_loop,
      solidus416_ifma.zeroize.Zeroizing.new, bind_ok] using er
  · rw [hr l hl, clamp_value]

def basepointBytes : Bytes := (Array.repeat 52#usize 0#u8).set 0#usize 2#u8

theorem basepoint_value : bytesToNat basepointBytes = 2 :=
  Solidus416Core.MontgomeryProofs.x416_basepoint_value

open FieldProofs (Limbs)
open FieldCodecProofs (add_limbs sub_limbs mul_small_limbs)
open FieldLaneProofs (quad quad_valid mul_quads zero_valid)
open Solidus416Core.FieldProofs (ValidRust toField read_make)
open Solidus416Math.PrimeP (F residue)

theorem ladder_step (x1 x2 z2 x3 z3 : Limbs)
    (hx1 : ValidRust x1) (hx2 : ValidRust x2) (hz2 : ValidRust z2)
    (hx3 : ValidRust x3) (hz3 : ValidRust z3) :
    ∃ r, montgomery.ladder_step x1 x2 z2 x3 z3 = ok r ∧
      ValidRust r.1 ∧ ValidRust r.2.1 ∧ ValidRust r.2.2.1 ∧ ValidRust r.2.2.2 ∧
      (toField r.1, toField r.2.1, toField r.2.2.1, toField r.2.2.2) =
        Solidus416Math.Montgomery.ladder_step
          (toField x1) (toField x2) (toField z2) (toField x3) (toField z3) := by
  obtain ⟨a, ea, ha, la⟩ := add_limbs x2 z2 hx2 hz2
  obtain ⟨b, eb, hb, lb⟩ := sub_limbs x2 z2 hx2 hz2
  obtain ⟨c, ec, hc, lc⟩ := add_limbs x3 z3 hx3 hz3
  obtain ⟨d, ed, hd, ld⟩ := sub_limbs x3 z3 hx3 hz3
  obtain ⟨u, p, q, r, ep, eq, er, eu, vu, lu⟩ := mul_quads
    (quad a b d c) (quad a b a b) (quad_valid a b d c ha hb hd hc) (quad_valid a b a b ha hb ha hb)
  let aa := u[0]!
  let bb := u[1]!
  let da := u[2]!
  let cb := u[3]!
  obtain ⟨e, ee, he, le⟩ := sub_limbs aa bb (vu 0 (by decide)) (vu 1 (by decide))
  obtain ⟨sum, es, hs, ls⟩ := add_limbs da cb (vu 2 (by decide)) (vu 3 (by decide))
  obtain ⟨dif, ef, hf, lf⟩ := sub_limbs da cb (vu 2 (by decide)) (vu 3 (by decide))
  obtain ⟨ae, eae, hae, lae⟩ := mul_small_limbs e montgomery.A24 he
  obtain ⟨et, eet, het, let'⟩ := add_limbs aa ae (vu 0 (by decide)) hae
  obtain ⟨v, p', q', r', ep', eq', er', ev, vv, lv⟩ := mul_quads
    (quad aa sum dif e) (quad bb sum dif et)
    (quad_valid aa sum dif e (vu 0 (by decide)) hs hf he)
    (quad_valid bb sum dif et (vu 1 (by decide)) hs hf het)
  let z := field.ZERO
  obtain ⟨w, p'', q'', r'', ep'', eq'', er'', ew, vw, lw⟩ := mul_quads
    (quad x1 z z z) (quad v[2]! z z z)
    (quad_valid x1 z z z hx1 zero_valid zero_valid zero_valid)
    (quad_valid _ z z z (vv 2 (by decide)) zero_valid zero_valid zero_valid)
  refine ⟨(v[0]!,v[3]!,v[1]!,w[0]!), ?_, vv 0 (by decide), vv 3 (by decide),
    vv 1 (by decide), vw 0 (by decide), ?_⟩
  · simp only [quad, aa, bb, da, cb, z] at ep eq ep' eq' ep'' eq'' ee es ef eet
    simp only [montgomery.ladder_step, ea, eb, ec, ed, ep, eq, er, eu, ee, es, ef,
      eae, eet, ep', eq', er', ev, ep'', eq'', er'', ew,
      index_ok (n := 4#usize) _ 0#usize (by decide), index_ok (n := 4#usize) _ 1#usize (by decide),
      index_ok (n := 4#usize) _ 2#usize (by decide), index_ok (n := 4#usize) _ 3#usize (by decide),
      show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl,
      show (2#usize : Usize).val = 2 from rfl, show (3#usize : Usize).val = 3 from rfl, bind_ok]
  · have a24 (x : F) : x * residue montgomery.A24.val = 44875*x :=
      by rw [montgomery.A24.eq_def]; exact Lean.Grind.CommSemiring.mul_comm x 44875
    have lu0 : toField aa = toField a ^ 2 := by
      exact (lu 0 (by decide)).trans (Lean.Grind.Semiring.pow_two _).symm
    have lu1 : toField bb = toField b ^ 2 := by
      exact (lu 1 (by decide)).trans (Lean.Grind.Semiring.pow_two _).symm
    have lu2 : toField da = toField d * toField a := lu 2 (by decide)
    have lu3 : toField cb = toField c * toField b := lu 3 (by decide)
    have lv0 : toField v[0]! = toField aa * toField bb := lv 0 (by decide)
    have lv1 : toField v[1]! = toField sum ^ 2 :=
      (lv 1 (by decide)).trans (Lean.Grind.Semiring.pow_two _).symm
    have lv2 : toField v[2]! = toField dif ^ 2 :=
      (lv 2 (by decide)).trans (Lean.Grind.Semiring.pow_two _).symm
    have lv3 : toField v[3]! = toField e * toField et := lv 3 (by decide)
    have lw0 : toField w[0]! = toField x1 * toField v[2]! := lw 0 (by decide)
    simp only [Solidus416Math.Montgomery.ladder_step, Solidus416Math.Montgomery.a24,
      lv0, lv1, lv2, lv3, lw0, let', lae, a24, lf, ls, le, lu0, lu1, lu2, lu3, la, lb, lc, ld]


open Solidus416Core.MontgomeryProofs (choiceOf)
open Solidus416Core.FieldProofs (leDigits leDigits_lt leDigits_append shifted_val)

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


private theorem byte_bit (k : Bytes) (i : Usize) (hi : i.val < 416) :
    ∃ (idx : Usize) (shifted : U8), i >>> 3#i32 = ok idx ∧ idx.val < 52 ∧
      k[idx.val]! >>> (i &&& 7#usize) = ok shifted ∧
      shifted &&& 1#u8 = choiceOf ((bytesToNat k).testBit i.val) := by
  let idx := Usize.ofNat (i.val / 8)
    (Nat.le_trans (by omega : i.val / 8 ≤ 52) (by decide))
  let rem := Usize.ofNat (i.val % 8)
    (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))) (by decide))
  have ediv : i >>> 3#i32 = ok idx := by
    change UScalar.shiftRight_IScalar .. = _
    simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight,
      show (3#i32).val ≥ 0 by decide, show (3#i32).toNat = 3 by decide,
      show 3 < UScalarTy.Usize.numBits by
        change 3 < System.Platform.numBits
        have := System.Platform.le_numBits
        omega, ite_true]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    exact shifted_val i 3
  have erem : i &&& 7#usize = rem := by
    apply UScalar.eq_of_val_eq
    exact Nat.and_two_pow_sub_one_eq_mod i.val 3
  obtain ⟨x,ex,hx⟩ := bit_choice k i hi
  have hidx : idx.val < 52 := by change i.val / 8 < 52; omega
  exact ⟨idx, x, ediv, hidx, erem.symm ▸ ex, hx⟩

private def bitWord (b : Bool) : U64 := if b then 1#u64 else 0#u64

private theorem choice_to_word (b : Bool) :
    core.convert.num.FromU64U8.from (choiceOf b) = bitWord b := by
  cases b <;> rfl

private theorem batch_bits (s : Array Bytes 8#usize) (j : Usize) (hj : j.val < 416) :
    ∃ bits, montgomery.x416_batch8_loop0_loop0 ⟨s⟩ j (Array.repeat 8#usize 0#u64) 0#usize =
      ok bits ∧
      ∀ l < 8, bits[l]! = bitWord ((bytesToNat s[l]!).testBit j.val) := by
  let body (state : Array U64 8#usize × Usize) :=
    montgomery.x416_batch8_loop0_loop0.body ⟨s⟩ j state.1 state.2
  have run (l : Usize) (bits : Array U64 8#usize) (hl : l.val ≤ 8)
      (pre : ∀ i < l.val, bits[i]! = bitWord ((bytesToNat s[i]!).testBit j.val)) :
      ∃ r, loop body (bits,l) = ok r ∧
        ∀ i < 8, r[i]! = bitWord ((bytesToNat s[i]!).testBit j.val) := by
    generalize he : 8-l.val = fuel
    induction fuel generalizing l bits with
    | zero =>
      have e : l = 8#usize := UScalar.eq_of_val_eq (show l.val = 8 by omega)
      subst l
      exact ⟨bits, loop_last (by
        simp only [body, montgomery.x416_batch8_loop0_loop0.body,
          show ¬ (8#usize : Usize) < 8#usize by decide, ite_false]), pre⟩
    | succ fuel ih =>
      have hs : l.val < 8 := by omega
      have h := Nat.le_trans (by omega : l.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let n := Usize.ofNat (l.val+1) h
      have hn : n.val = l.val+1 := rfl
      have inc : l + 1#usize = ok n := next_index _ _ h
      obtain ⟨idx,w,eidx,vidx,esh,eb⟩ := byte_bit s[l.val]! j hj
      let bit := bitWord ((bytesToNat s[l.val]!).testBit j.val)
      have update : bits.update l bit = ok (bits.set l bit) := update_ok bits l bit hs
      have step : body (bits,l) = ok (cont (bits.set l bit,n)) := by
        simp only [body, montgomery.x416_batch8_loop0_loop0.body, show l < 8#usize from hs, ite_true,
          solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok, index_ok s l hs,
          eidx, index_ok s[l.val]! idx vidx, lift, esh, eb, inc, choice_to_word]
        change Std.bind (bits.update l bit) (fun b => ok (cont (b,n))) = _
        rw [update, bind_ok]
      obtain ⟨r,er,hr⟩ := ih n (bits.set l bit) (by omega) (fun i hi => by
        by_cases eq : l.val = i
        · rw [read_set bits l bit i eq (show i < 8 by omega), ← eq]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
          exact pre i (by omega)) (by omega)
      exact ⟨r,loop_next step er,hr⟩
  exact run 0#usize _ (by decide) (fun i h => (Nat.not_lt_zero i h).elim)


open Solidus416Math.Montgomery (LadderState ladderRound ladderRounds finishLadder)
open FieldProofs (Valid laneField fe8_add fe8_sub fe8_mul_small fe8_swap_fields fe8_select_fields)
open FieldProductProofs (fe8_mul fe8_square_power)

private abbrev BatchCoords := field.Fe8 × field.Fe8 × field.Fe8 × field.Fe8

private def batchValid (p : BatchCoords) : Prop :=
  Valid p.1 ∧ Valid p.2.1 ∧ Valid p.2.2.1 ∧ Valid p.2.2.2

private def batchModel (p : BatchCoords) (bit : Bool) (l : Nat) : LadderState :=
  ⟨laneField p.1 l, laneField p.2.1 l, laneField p.2.2.1 l, laneField p.2.2.2 l, bit⟩

private def bitMask (bit : Bool) : U64 := if bit then 18446744073709551615#u64 else 0#u64

private theorem bitWord_xor (a b : Bool) :
    bitWord a ^^^ bitWord b = bitWord (a != b) := by
  cases a <;> cases b <;> rfl

private theorem bitWord_mask (b : Bool) : U64.wrapping_sub 0#u64 (bitWord b) = bitMask b := by
  cases b <;> rfl

private theorem mask_legal (b : Bool) : bitMask b = 0#u64 ∨ bitMask b = 18446744073709551615#u64 := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem mask_zero (b : Bool) : bitMask b = 0#u64 ↔ b = false := by
  cases b <;> decide

private theorem read_simd (f : Fin 8 → U64) (l : Nat) (hl : l < 8) :
    (simd.lanes 8#usize f)[l]! = f ⟨l,hl⟩ := by
  have h : l < (List.ofFn f).length := by simpa
  rw [simd.lanes, Array.getElem!_Nat_eq, Array.from_val, getElem!_pos _ l h, List.getElem_ofFn]

private theorem vector_xor_bits (a b : simd.Vec8) (prev next : Nat → Bool)
    (ha : ∀ l < 8, a[l]! = bitWord (prev l)) (hb : ∀ l < 8, b[l]! = bitWord (next l)) :
    ∃ v, simd.Vec8.xor a b = ok v ∧ ∀ l < 8, v[l]! = bitWord (prev l != next l) := by
  refine ⟨_, rfl, fun l hl => ?_⟩
  rw [simd.zipLanes, read_simd _ l hl, ha l hl, hb l hl, bitWord_xor]

private theorem vector_mask_bits (a : simd.Vec8) (f : Nat → Bool)
    (ha : ∀ l < 8, a[l]! = bitWord (f l)) :
    ∃ m, simd.Vec8.mask_from_bit a = ok m ∧ ∀ l < 8, m[l]! = bitMask (f l) := by
  refine ⟨_, rfl, fun l hl => ?_⟩
  rw [simd.mapLanes, read_simd _ l hl, ha l hl, bitWord_mask]

private theorem batch_round (k : Array Bytes 8#usize) (x1 : field.Fe8) (hx1 : Valid x1)
    (p : BatchCoords) (hp : batchValid p) (prev : simd.Vec8) (flags : Nat → Bool)
    (hprev : ∀ l < 8, prev[l]! = bitWord (flags l)) (i j : Usize)
    (hn : i ≠ 0#usize) (ej : i - 1#usize = ok j) (hj : j.val < 416) :
    ∃ (r : BatchCoords) (bits : simd.Vec8),
      montgomery.x416_batch8_loop0.body ⟨k⟩ x1 p.1 p.2.1 p.2.2.1 p.2.2.2 prev i =
        ok (cont (r.1, r.2.1, r.2.2.1, r.2.2.2, bits, j)) ∧ batchValid r ∧
      ∀ l < 8, let b := (bytesToNat k[l]!).testBit j.val
        bits[l]! = bitWord b ∧ batchModel r b l = ladderRound (laneField x1 l) (batchModel p (flags l) l) b := by
  let next (l : Nat) := (bytesToNat k[l]!).testBit j.val
  obtain ⟨bits, eb, vb⟩ := batch_bits k j hj
  obtain ⟨v, ev, vv⟩ := vector_xor_bits prev bits flags next hprev vb
  obtain ⟨m, em, vm⟩ := vector_mask_bits v (fun l => flags l != next l) vv
  have hm (l : Nat) (hl : l < 8) : m[l]! = 0#u64 ∨ m[l]! = 18446744073709551615#u64 :=
    (vm l hl).symm ▸ mask_legal (flags l != next l)
  obtain ⟨x, u, ex, vx, vu, lx⟩ := fe8_swap_fields p.1 p.2.2.1 m hp.1 hp.2.2.1 hm
  obtain ⟨z, w, ez, vz, vw, lz⟩ := fe8_swap_fields p.2.1 p.2.2.2 m hp.2.1 hp.2.2.2 hm
  obtain ⟨a, ea, va, la⟩ := fe8_add x z vx vz
  obtain ⟨b, eb', bv, lb⟩ := fe8_sub x z vx vz
  obtain ⟨aa, eaa, vaa, laa⟩ := fe8_square_power a va
  obtain ⟨bb, ebb, vbb, lbb⟩ := fe8_square_power b bv
  obtain ⟨e, ee, ve, le⟩ := fe8_sub aa bb vaa vbb
  obtain ⟨d, ed, vd, ld⟩ := fe8_sub u w vu vw
  obtain ⟨da, eda, vda, lda⟩ := fe8_mul d a vd va
  obtain ⟨c, ec, vc, lc⟩ := fe8_add u w vu vw
  obtain ⟨cb, ecb, vcb, lcb⟩ := fe8_mul c b vc bv
  obtain ⟨x2, ex2, vx2, lx2⟩ := fe8_mul aa bb vaa vbb
  obtain ⟨s, es, vs, ls⟩ := fe8_add da cb vda vcb
  obtain ⟨x3, ex3, vx3, lx3⟩ := fe8_square_power s vs
  obtain ⟨dif, ef, vf, lf⟩ := fe8_sub da cb vda vcb
  obtain ⟨d2, ed2, vd2, ld2⟩ := fe8_square_power dif vf
  obtain ⟨z3, ez3, vz3, lz3⟩ := fe8_mul x1 d2 hx1 vd2
  obtain ⟨ea24, et, vt, lt⟩ := fe8_mul_small e montgomery.A24 ve
  obtain ⟨total, eat, vat, lat⟩ := fe8_add aa ea24 vaa vt
  obtain ⟨z2, ez2, vz2, lz2⟩ := fe8_mul e total ve vat
  refine ⟨(x2,z2,x3,z3), bits, ?_, ⟨vx2,vz2,vx3,vz3⟩, ?_⟩
  · have hcnd : (i != 0#usize) = true := bne_iff_ne.mpr hn
    simp only [montgomery.x416_batch8_loop0.body, ite_eq_left hcnd, ej, eb, simd.Vec8.from_array, bind_ok]
    change (do
      let delta ← simd.Vec8.xor prev bits
      let sel ← simd.Vec8.mask_from_bit delta
      let xs ← field.Fe8.conditional_swap p.1 p.2.2.1 sel
      let zs ← field.Fe8.conditional_swap p.2.1 p.2.2.2 sel
      let a ← field.Fe8.add xs.1 zs.1
      let b ← field.Fe8.sub xs.1 zs.1
      let aa ← field.Fe8.square a
      let bb ← field.Fe8.square b
      let e ← field.Fe8.sub aa bb
      let d ← field.Fe8.sub xs.2 zs.2
      let da ← field.Fe8.mul d a
      let c ← field.Fe8.add xs.2 zs.2
      let cb ← field.Fe8.mul c b
      let x2 ← field.Fe8.mul aa bb
      let s ← field.Fe8.add da cb
      let x3 ← field.Fe8.square s
      let dif ← field.Fe8.sub da cb
      let d2 ← field.Fe8.square dif
      let z3 ← field.Fe8.mul x1 d2
      let t ← field.Fe8.mul_small e montgomery.A24
      let tot ← field.Fe8.add aa t
      let z2 ← field.Fe8.mul e tot
      ok (cont (x2, z2, x3, z3, bits, j))) = _
    simp only [ev, em, ex, ez, ea, eb', eaa, ebb, ee, ed, eda, ec, ecb, ex2, es, ex3, ef, ed2, ez3,
      et, eat, ez2, Aeneas.Std.bind_tc_eq, bind_ok]
  · intro l hl
    dsimp only
    refine ⟨vb l hl, ?_⟩
    have a24 (x : F) : x * residue montgomery.A24.val = 44875*x := by
      rw [montgomery.A24.eq_def]
      exact Lean.Grind.CommSemiring.mul_comm x 44875
    change batchModel (x2,z2,x3,z3) (next l) l =
      ladderRound (laneField x1 l) (batchModel p (flags l) l) (next l)
    have formula :
        (laneField x2 l, laneField z2 l, laneField x3 l, laneField z3 l) =
          Solidus416Math.Montgomery.ladder_step (laneField x1 l)
            (laneField x l) (laneField z l) (laneField u l) (laneField w l) := by
      simp only [Solidus416Math.Montgomery.ladder_step, Solidus416Math.Montgomery.a24,
        lx2 l hl, lz2 l hl, lx3 l hl, lz3 l hl, lat l hl, lt l hl, a24, ld2 l hl,
        lf l hl, ls l hl, lda l hl, lcb l hl, le l hl, laa l hl, lbb l hl, la l hl,
        lb l hl, lc l hl, ld l hl]
    have hx := lx l hl
    have hz := lz l hl
    rw [vm l hl] at hx hz
    have h := congrArg (fun t : F × F × F × F =>
      (⟨t.1,t.2.1,t.2.2.1,t.2.2.2,next l⟩ : LadderState)) formula
    cases he : flags l != next l
    · simp only [he, bitMask, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at hx hz
      simpa only [ladderRound, batchModel, LadderState.cswap, he, Bool.false_eq_true, ite_false,
        hx.1, hx.2, hz.1, hz.2] using h
    · simp only [he, bitMask, ite_true, ite_eq_right (by decide : (18446744073709551615#u64 : U64) ≠ 0#u64),
        Prod.mk.injEq] at hx hz
      simpa only [ladderRound, batchModel, LadderState.cswap, he, ite_true,
        hx.1, hx.2, hz.1, hz.2] using h


private theorem batch_loop (k : Array Bytes 8#usize) (x1 : field.Fe8) (hx1 : Valid x1)
    (n : Nat) (i : Usize) (ni : i.val = n) (hn : n ≤ 416)
    (p : BatchCoords) (hp : batchValid p) (bits : simd.Vec8) (flags : Nat → Bool)
    (hb : ∀ l < 8, bits[l]! = bitWord (flags l)) :
    ∃ (r : BatchCoords) (outBits : simd.Vec8) (outFlags : Nat → Bool),
      montgomery.x416_batch8_loop0 ⟨k⟩ x1 p.1 p.2.1 p.2.2.1 p.2.2.2 bits i =
        ok (r.1,r.2.1,r.2.2.1,r.2.2.2,outBits) ∧ batchValid r ∧
      ∀ l < 8, outBits[l]! = bitWord (outFlags l) ∧
        batchModel r (outFlags l) l =
          ladderRounds (bytesToNat k[l]!) (laneField x1 l) n (batchModel p (flags l) l) := by
  induction n generalizing i p bits flags with
  | zero =>
    have hi : i = 0#usize := UScalar.eq_of_val_eq ni
    subst i
    refine ⟨p,bits,flags,?_,hp,fun l hl => ⟨hb l hl,rfl⟩⟩
    unfold montgomery.x416_batch8_loop0
    apply loop_last
    simp only [montgomery.x416_batch8_loop0.body, bne_self_eq_false, Bool.false_eq_true, ite_false]
  | succ n ih =>
    have nonzero : i ≠ 0#usize := fun h => Nat.noConfusion (ni.symm.trans (congrArg UScalar.val h))
    let j := Usize.ofNatCore (i.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have ej : i - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ i.val; omega)
    have jv : j.val = n := by change i.val-1 = n; omega
    obtain ⟨step,stepBits,er,vr,lr⟩ := batch_round k x1 hx1 p hp bits flags hb
      i j nonzero ej (by omega)
    let next (l : Nat) := (bytesToNat k[l]!).testBit j.val
    obtain ⟨r,outBits,outFlags,eout,vout,lout⟩ := ih j jv (by omega) step vr
      stepBits next (fun l hl => (lr l hl).1)
    refine ⟨r,outBits,outFlags,?_,vout,fun l hl => ⟨(lout l hl).1, ?_⟩⟩
    · unfold montgomery.x416_batch8_loop0 at eout ⊢
      exact loop_next er eout
    · rw [(lout l hl).2, (lr l hl).2, ladderRounds]
      change ladderRounds _ _ n (ladderRound _ _ (next l)) =
        ladderRounds _ _ n (ladderRound _ _ ((bytesToNat k[l]!).testBit n))
      unfold next
      rw [jv]

theorem x416_batch8 (k u : Array Bytes 8#usize) :
    ∃ out, montgomery.x416_batch8 k u = ok out ∧
      ∀ l < 8, bytesToNat out[l]! =
        Solidus416Math.Montgomery.x416 (bytesToNat k[l]!) (bytesToNat u[l]!) ∧
        bytesToNat out[l]! < Solidus416Math.p := by
  obtain ⟨ks, eks, lks⟩ := batch_clamp k
  obtain ⟨x1, ex1, vx1, lx1⟩ := FieldCodecProofs.fe8_from_bytes u
  obtain ⟨one, eone, vone, lone⟩ := FieldLaneProofs.fe8_one
  obtain ⟨zero, ezero, vzero, lzero⟩ := FieldProofs.fe8_zero
  let init : simd.Vec8 := Array.repeat 8#usize 0#u64
  have hinit (l : Nat) (hl : l < 8) : init[l]! = bitWord false :=
    Solidus416Core.FieldProofs.read_repeat _ l hl
  obtain ⟨r,bits,f,er,vr,lr⟩ := batch_loop ks x1 vx1 416 416#usize rfl (by decide)
    (one,zero,x1,one) ⟨vone,vzero,vx1,vone⟩ init (fun _ => false) hinit
  obtain ⟨m,em,lm⟩ := vector_mask_bits bits f (fun l hl => (lr l hl).1)
  have hm (l : Nat) (hl : l < 8) : m[l]! = 0#u64 ∨ m[l]! = 18446744073709551615#u64 :=
    (lm l hl).symm ▸ mask_legal (f l)
  obtain ⟨x, ex, vx, lx⟩ := fe8_select_fields r.1 r.2.2.1 m vr.1 vr.2.2.1 hm
  obtain ⟨z, ez, vz, lz⟩ := fe8_select_fields r.2.1 r.2.2.2 m vr.2.1 vr.2.2.2 hm
  obtain ⟨inv, ei, vi, li⟩ := FieldInversionProofs.fe8_invert z vz
  obtain ⟨ans, ea, va, la⟩ := fe8_mul x inv vx vi
  obtain ⟨out, eo, lo⟩ := FieldCodecProofs.fe8_to_bytes ans va
  refine ⟨out, ?_, fun l hl => ⟨?_, (lo l hl).symm ▸ (laneField ans l).isLt⟩⟩
  · have ei0 : simd.Vec8.ZERO = ok init := rfl
    simp only [montgomery.x416_batch8, eks, ex1, eone, ezero, ei0, bind_ok]
    change (do
      let ret ← montgomery.x416_batch8_loop0 ⟨ks⟩ x1 one zero x1 one init 416#usize
      let m ← simd.Vec8.mask_from_bit ret.2.2.2.2
      let x ← field.Fe8.select ret.1 ret.2.2.1 m
      let z ← field.Fe8.select ret.2.1 ret.2.2.2.1 m
      let inv ← field.Fe8.invert z
      let ans ← field.Fe8.mul x inv
      field.Fe8.to_bytes ans) = _
    simp only [er, em, ex, ez, ei, ea, eo, Aeneas.Std.bind_tc_eq, bind_ok]
  · have state : batchModel r (f l) l =
        ladderRounds (Solidus416Math.Montgomery.clamp416 (bytesToNat k[l]!))
          (residue (bytesToNat u[l]!)) 416 ⟨1, 0, residue (bytesToNat u[l]!), 1, false⟩ := by
      simpa only [batchModel, lks l hl, lx1 l hl, lone l hl, lzero l hl] using (lr l hl).2
    rw [lo l hl, la l hl, li l hl, lx l hl, lz l hl, lm l hl]
    unfold Solidus416Math.Montgomery.x416 finishLadder
    change _ = ((LadderState.cswap _ _).x2 * _).val
    rw [← state]
    cases f l <;> simp only [bitMask, batchModel, LadderState.cswap, Bool.false_eq_true,
      ite_true, ite_false, ite_eq_right (by decide : (18446744073709551615#u64 : U64) ≠ 0#u64),
      Solidus416Math.Montgomery.invF, Solidus416Math.PrimeP.inv]

/-! ### The single X416 ladder -/

private theorem xor_choice (a b : Bool) : choiceOf a ^^^ choiceOf b = choiceOf (a != b) := by
  cases a <;> cases b <;> rfl

private theorem swap_limb (a b : U64) (c : Bool) :
    solidus416_ifma.U64.Insts.SubtleConditionallySelectable.conditional_swap a b (choiceOf c) =
      ok (if c then (b,a) else (a,b)) := by
  cases c
  · let mask := U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from (choiceOf false))
    have ha : a ^^^ (mask &&& (a ^^^ b)) = a := by
      apply UScalar.eq_of_val_eq
      have h : mask.bv = 0#64 := rfl
      simp only [UScalar.val, UScalar.bv_xor, UScalar.bv_and, h, BitVec.zero_and]
      exact congrArg BitVec.toNat (BitVec.xor_zero (x := a.bv))
    have hb : b ^^^ (mask &&& (a ^^^ b)) = b := by
      apply UScalar.eq_of_val_eq
      have h : mask.bv = 0#64 := rfl
      simp only [UScalar.val, UScalar.bv_xor, UScalar.bv_and, h, BitVec.zero_and]
      exact congrArg BitVec.toNat (BitVec.xor_zero (x := b.bv))
    change ok (a ^^^ (mask &&& (a ^^^ b)), b ^^^ (mask &&& (a ^^^ b))) = ok (a,b)
    rw [ha,hb]
  · let mask := U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from (choiceOf true))
    have ha : a ^^^ (mask &&& (a ^^^ b)) = b := by
      apply UScalar.eq_of_val_eq
      have h : mask.bv = BitVec.allOnes 64 := rfl
      simp only [UScalar.val, UScalar.bv_xor, UScalar.bv_and, h, BitVec.allOnes_and,
        ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have hb : b ^^^ (mask &&& (a ^^^ b)) = a := by
      apply UScalar.eq_of_val_eq
      have h : mask.bv = BitVec.allOnes 64 := rfl
      simp only [UScalar.val, UScalar.bv_xor, UScalar.bv_and, h, BitVec.allOnes_and,
        BitVec.xor_comm a.bv b.bv, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    change ok (a ^^^ (mask &&& (a ^^^ b)), b ^^^ (mask &&& (a ^^^ b))) = ok (b,a)
    rw [ha,hb]

private theorem swap_limbs (a b : Limbs) (bit : Bool) :
    montgomery.conditional_swap a b (choiceOf bit) = ok (if bit then (b,a) else (a,b)) := by
  let p := if bit then b else a
  let q := if bit then a else b
  let body (state : Limbs × Limbs × Usize) :=
    montgomery.conditional_swap_loop.body (choiceOf bit) state.1 state.2.1 state.2.2
  have run (u v : Limbs) (i : Usize) (hi : i.val ≤ 8)
      (pre : ∀ j < i.val, u[j]! = p[j]! ∧ v[j]! = q[j]!)
      (post : ∀ j < 8, i.val ≤ j → u[j]! = a[j]! ∧ v[j]! = b[j]!) :
      loop body (u,v,i) = ok (p,q) := by
    generalize h : 8-i.val = fuel
    induction fuel generalizing u v i with
    | zero =>
      have eu : u = p := Solidus416Core.FieldProofs.array_ext_of_reads (fun j hj => by
        change j < 8 at hj
        exact (pre j (by omega)).1)
      have ev : v = q := Solidus416Core.FieldProofs.array_ext_of_reads (fun j hj => by
        change j < 8 at hj
        exact (pre j (by omega)).2)
      subst u v
      exact loop_last (by simp only [body, montgomery.conditional_swap_loop.body,
        show ¬ i < 8#usize from Nat.not_lt.mpr (by omega : 8 ≤ i.val), ite_false])
    | succ fuel ih =>
      have ilt : i.val < 8 := by omega
      have fit := Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let next := Usize.ofNat (i.val+1) fit
      have ni : next.val = i.val+1 := rfl
      have en : i + 1#usize = ok next := next_index _ _ fit
      have eu := post i.val ilt (Nat.le_refl _)
      have es :
          solidus416_ifma.U64.Insts.SubtleConditionallySelectable.conditional_swap
            u[i.val]! v[i.val]! (choiceOf bit) = ok (p[i.val]!, q[i.val]!) := by
        rw [eu.1, eu.2, swap_limb]
        cases bit <;> rfl
      have step : body (u,v,i) = ok (cont (u.set i p[i.val]!,v.set i q[i.val]!,next)) := by
        simp only [body, montgomery.conditional_swap_loop.body, show i < 8#usize from ilt,
          ite_true, Array.index_mut_usize, index_ok u i ilt, index_ok v i ilt,
          Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, en]
        change Std.bind
          (solidus416_ifma.U64.Insts.SubtleConditionallySelectable.conditional_swap
            u[i.val]! v[i.val]! (choiceOf bit))
          (fun p => ok (cont (u.set i p.1,v.set i p.2,next))) = _
        rw [es, bind_ok]
      refine loop_next step (ih _ _ next (by omega) ?_ ?_ (by omega))
      · intro j hj
        by_cases e : i.val = j
        · rw [read_set u i _ j e (show j < 8 by omega), read_set v i _ j e (show j < 8 by omega), e]
          exact ⟨rfl,rfl⟩
        · simp only [Array.getElem!_Nat_set_ne _ _ _ _ e]
          exact pre j (by omega)
      · intro j hj hge
        simp only [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ j)]
        exact post j hj (by omega)
  have e := run a b 0#usize (by decide) (fun j hj => (Nat.not_lt_zero j hj).elim)
    (fun _ _ _ => ⟨rfl,rfl⟩)
  cases bit <;> exact e

private abbrev ScalarCoords := Limbs × Limbs × Limbs × Limbs

private def scalarValid (p : ScalarCoords) : Prop :=
  ValidRust p.1 ∧ ValidRust p.2.1 ∧ ValidRust p.2.2.1 ∧ ValidRust p.2.2.2

private def scalarModel (p : ScalarCoords) (bit : Bool) : LadderState :=
  ⟨toField p.1, toField p.2.1, toField p.2.2.1, toField p.2.2.2, bit⟩

private theorem scalar_loop (k : Bytes) (x1 : Limbs) (hx : ValidRust x1)
    (n : Nat) (i : Usize) (ni : i.val = n) (hn : n ≤ 416)
    (p : ScalarCoords) (hp : scalarValid p) (b : Bool) :
    ∃ (r : ScalarCoords) (last : Bool),
      montgomery.ladder_loop k x1 p.1 p.2.1 p.2.2.1 p.2.2.2 (choiceOf b) i =
        ok (r.1,r.2.1,r.2.2.1,r.2.2.2,choiceOf last) ∧ scalarValid r ∧
      scalarModel r last = ladderRounds (bytesToNat k) (toField x1) n (scalarModel p b) := by
  induction n generalizing i p b with
  | zero =>
    have h0 : i = 0#usize := UScalar.eq_of_val_eq ni
    subst i
    refine ⟨p,b,?_,hp,rfl⟩
    unfold montgomery.ladder_loop
    apply loop_last
    simp only [montgomery.ladder_loop.body, bne_self_eq_false, Bool.false_eq_true, ite_false]
  | succ n ih =>
    have nonzero : i ≠ 0#usize := fun h => Nat.noConfusion (ni.symm.trans (congrArg UScalar.val h))
    let j := Usize.ofNatCore (i.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have ej : i - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ i.val; omega)
    have jv : j.val = n := by change i.val-1 = n; omega
    obtain ⟨idx,w,eidx,hidx,esh,eb⟩ := byte_bit k j (by omega)
    let bit := (bytesToNat k).testBit j.val
    let sw := b != bit
    let x := if sw then (p.2.2.1,p.1) else (p.1,p.2.2.1)
    let z := if sw then (p.2.2.2,p.2.1) else (p.2.1,p.2.2.2)
    have ex : montgomery.conditional_swap p.1 p.2.2.1 (choiceOf sw) = ok x :=
      swap_limbs _ _ _
    have ez : montgomery.conditional_swap p.2.1 p.2.2.2 (choiceOf sw) = ok z :=
      swap_limbs _ _ _
    have val : ValidRust x.1 ∧ ValidRust z.1 ∧ ValidRust x.2 ∧ ValidRust z.2 := by
      cases e : sw
      · exact (by simpa only [x,z,e,Bool.false_eq_true,ite_false,scalarValid] using hp)
      · simpa only [x,z,e,ite_true] using
          (show ValidRust p.2.2.1 ∧ ValidRust p.2.2.2 ∧ ValidRust p.1 ∧ ValidRust p.2.1 from
            ⟨hp.2.2.1,hp.2.2.2,hp.1,hp.2.1⟩)
    obtain ⟨step,er,h2,hz2,h3,hz3,model⟩ := ladder_step x1 x.1 z.1 x.2 z.2 hx
      val.1 val.2.1 val.2.2.1 val.2.2.2
    obtain ⟨r,last,ef,hf,lf⟩ := ih j jv (by omega) step ⟨h2,hz2,h3,hz3⟩ bit
    refine ⟨r,last,?_,hf,?_⟩
    · unfold montgomery.ladder_loop at ef ⊢
      apply loop_next _ ef
      have e0 : (i != 0#usize) = true := bne_iff_ne.mpr nonzero
      have bs : w &&& 1#u8 = choiceOf bit := eb
      simp only [montgomery.ladder_loop.body, ite_eq_left e0, ej, eidx,
        index_ok k idx hidx, lift, esh, bs, xor_choice,
        solidus416_ifma.subtle.Choice.Insts.CoreConvertFromU8.from, bind_ok]
      change (do
        let x ← montgomery.conditional_swap p.1 p.2.2.1 (choiceOf sw)
        let z ← montgomery.conditional_swap p.2.1 p.2.2.2 (choiceOf sw)
        let step ← montgomery.ladder_step x1 x.1 z.1 x.2 z.2
        ok (cont (step.1,step.2.1,step.2.2.1,step.2.2.2,choiceOf bit,j))) = _
      simp only [Aeneas.Std.bind_tc_eq, ex, ez, er, bind_ok]
    · have hmodel : scalarModel step bit = ladderRound (toField x1) (scalarModel p b) bit := by
        have e := congrArg (fun t : F × F × F × F =>
          (⟨t.1,t.2.1,t.2.2.1,t.2.2.2,bit⟩ : LadderState)) model
        cases eh : b != bit <;> simpa only [scalarModel, ladderRound, LadderState.cswap,
          x,z,sw,eh, Bool.false_eq_true, ite_false, ite_true] using e
      have bit_eq : bit = (bytesToNat k).testBit n := congrArg (bytesToNat k).testBit jv
      rw [lf, hmodel, ladderRounds, bit_eq]

theorem ladder (k u : Bytes) :
    ∃ out, montgomery.ladder k u = ok out ∧
      bytesToNat out = (finishLadder (ladderRounds (bytesToNat k) (residue (bytesToNat u)) 416
        ⟨1,0,residue (bytesToNat u),1,false⟩)).val ∧
      bytesToNat out < Solidus416Math.p := by
  obtain ⟨x1, ex1, vx1, lx1⟩ := FieldCodecProofs.decode_limbs u
  obtain ⟨r, b, er, vr, lr⟩ := scalar_loop k x1 vx1 416 416#usize rfl (by decide)
    (field.ONE,field.ZERO,x1,field.ONE)
    ⟨FieldLaneProofs.scalar_one.1,zero_valid,vx1,FieldLaneProofs.scalar_one.1⟩ false
  let x := if b then (r.2.2.1,r.1) else (r.1,r.2.2.1)
  let z := if b then (r.2.2.2,r.2.1) else (r.2.1,r.2.2.2)
  have ex : montgomery.conditional_swap r.1 r.2.2.1 (choiceOf b) = ok x := swap_limbs _ _ _
  have ez : montgomery.conditional_swap r.2.1 r.2.2.2 (choiceOf b) = ok z := swap_limbs _ _ _
  have vx : ValidRust x.1 := by
    cases b
    · exact vr.1
    · exact vr.2.2.1
  have vz : ValidRust z.1 := by
    cases b
    · exact vr.2.1
    · exact vr.2.2.2
  obtain ⟨inv, ei, vi, li⟩ := FieldInversionProofs.invert_limbs z.1 vz
  obtain ⟨product, ep, vp, lp⟩ := FieldInversionProofs.mul_limbs x.1 inv vx vi
  obtain ⟨out, eo, lo⟩ := FieldCodecProofs.to_bytes product vp
  refine ⟨out, ?_, ?_, lo.symm ▸ (toField product).isLt⟩
  · simp only [montgomery.ladder, ex1, bind_ok]
    change (do
      let result ← montgomery.ladder_loop k x1 field.ONE field.ZERO x1 field.ONE 0#u8 416#usize
      let choice ← solidus416_ifma.subtle.Choice.Insts.CoreConvertFromU8.from result.2.2.2.2
      let x ← montgomery.conditional_swap result.1 result.2.2.1 choice
      let z ← montgomery.conditional_swap result.2.1 result.2.2.2.1 choice
      let inv ← field.invert_limbs z.1
      let y ← field.mul_limbs x.1 inv
      field.to_bytes y) = _
    have er' : montgomery.ladder_loop k x1 field.ONE field.ZERO x1 field.ONE 0#u8 416#usize =
        ok (r.1,r.2.1,r.2.2.1,r.2.2.2,choiceOf b) := er
    simp only [Aeneas.Std.bind_tc_eq, er', solidus416_ifma.subtle.Choice.Insts.CoreConvertFromU8.from,
      ex, ez, ei, ep, eo, bind_ok]
  · have z0 : toField field.ZERO = 0 := by
      simpa only [field.ZERO.eq_def, _root_.solidus416.field.FieldElement.ZERO.eq_def] using
        Solidus416Core.FieldProofs.rust_zero_field
    have x1r : toField x1 = residue (bytesToNat u) := congrArg residue lx1
    have state : scalarModel r b =
        ladderRounds (bytesToNat k) (residue (bytesToNat u)) 416
          ⟨1,0,residue (bytesToNat u),1,false⟩ := by
      simpa only [x1r, scalarModel, FieldLaneProofs.scalar_one.2, z0] using lr
    rw [lo, lp, li, ← state]
    cases b <;> rfl

theorem x416 (k u : Bytes) :
    ∃ out, montgomery.x416 k u = ok out ∧
      bytesToNat out = Solidus416Math.Montgomery.x416 (bytesToNat k) (bytesToNat u) ∧
      bytesToNat out < Solidus416Math.p := by
  obtain ⟨out, eo, lo, ho⟩ := ladder (clampBytes k) u
  refine ⟨out, ?_, ?_, ho⟩
  · simp only [montgomery.x416, solidus416_ifma.zeroize.Zeroizing.new,
      solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, clamp, bind_ok]
    exact eo
  · simpa only [Solidus416Math.Montgomery.x416, clamp_value] using lo

open Solidus416IfmaCore.EdwardsProofs
open Solidus416Core.EdwardsCoreProofs (affineChart montgomeryIsogeny montgomery_projective)

attribute [local irreducible] montgomeryIsogeny

theorem to_montgomery_u_bytes (P : edwards.EdwardsPoint) (hv : validPoint P) (hp : onPoint P) :
    ∃ out, edwards.EdwardsPoint.to_montgomery_u_bytes P = ok out ∧
      bytesToNat out = (montgomeryIsogeny (affineChart (modelPoint P)).1
        (affineChart (modelPoint P)).2).1.val ∧ bytesToNat out < Solidus416Math.p := by
  obtain ⟨i, ei, vi, li⟩ := FieldInversionProofs.invert_limbs P.x hv.1
  obtain ⟨a, ea, va, la⟩ := FieldInversionProofs.mul_limbs P.y i hv.2.1 vi
  obtain ⟨u, eu, vu, lu⟩ := FieldInversionProofs.mul_limbs a a va va
  obtain ⟨out, eo, lo⟩ := FieldCodecProofs.to_bytes u vu
  refine ⟨out, ?_, ?_, lo.symm ▸ (toField u).isLt⟩
  · simp only [edwards.EdwardsPoint.to_montgomery_u_bytes, ei, ea, eu, eo, bind_ok]
  · have h := congrArg (Prod.fst : F × F → F) (montgomery_projective (modelPoint P) hp.1)
    change (toField P.y * toField P.x ^ (Solidus416Math.p - 2)) ^ 2 =
      (montgomeryIsogeny (affineChart (modelPoint P)).1 (affineChart (modelPoint P)).2).1 at h
    rw [lo, lu, la, li, ← Lean.Grind.Semiring.pow_two]
    exact congrArg Fin.val h

theorem to_montgomery_u_bytes_batch8 (P : edwards.EdwardsPoint8) (hv : valid8 P)
    (hp : ∀ l < 8, on8 P l) :
    ∃ out, edwards.EdwardsPoint8.to_montgomery_u_bytes P = ok out ∧
      ∀ l < 8, bytesToNat out[l]! = (montgomeryIsogeny (affineChart (model8 P l)).1
        (affineChart (model8 P l)).2).1.val ∧ bytesToNat out[l]! < Solidus416Math.p := by
  obtain ⟨i, ei, vi, li⟩ := FieldInversionProofs.fe8_invert P.x hv.1
  obtain ⟨a, ea, va, la⟩ := fe8_mul P.y i hv.2.1 vi
  obtain ⟨u, eu, vu, lu⟩ := fe8_square_power a va
  obtain ⟨out, eo, lo⟩ := FieldCodecProofs.fe8_to_bytes u vu
  refine ⟨out, ?_, fun l hl => ⟨?_, (lo l hl).symm ▸ (laneField u l).isLt⟩⟩
  · simp only [edwards.EdwardsPoint8.to_montgomery_u_bytes, ei, ea, eu, eo, bind_ok]
  · have h := congrArg (Prod.fst : F × F → F) (montgomery_projective (model8 P l) (hp l hl).1)
    change (laneField P.y l * laneField P.x l ^ (Solidus416Math.p - 2)) ^ 2 =
      (montgomeryIsogeny (affineChart (model8 P l)).1 (affineChart (model8 P l)).2).1 at h
    rw [lo l hl, lu l hl, la l hl, li l hl]
    exact congrArg Fin.val h

private theorem scalar_bytes (a : Bytes) :
    Solidus416Core.ScalarCompleteProofs.bytesToNat a = bytesToNat a := by
  have digits (b count : Nat) (f : Nat → Nat) :
      Solidus416Core.ScalarCompleteProofs.digits b f count = leDigits b count f := by
    induction count with
    | zero => rfl
    | succ i ih =>
      rw [Solidus416Core.ScalarCompleteProofs.digits, ih, leDigits_append b i 1]
      simp only [leDigits, Nat.mul_zero, Nat.add_zero]
  unfold Solidus416Core.ScalarCompleteProofs.bytesToNat bytesToNat
  rw [digits]
  apply Solidus416Core.FieldProofs.leDigits_congr
  intro i _
  rw [Array.getElem!_Nat_eq]

private theorem base_image (b s : Bytes) (hb : bytesToNat b = Solidus416Math.Montgomery.clamp416 (bytesToNat s))
    (P : Solidus416Math.Edwards.Coords) (hp : Solidus416Math.Edwards.OnCurve P)
    (h : Solidus416Math.Edwards.ProjEq P (Solidus416Math.Edwards.scalarAction
          (Solidus416Core.ScalarCompleteProofs.bytesToNat b) Solidus416Math.Edwards.basepoint)) :
    (montgomeryIsogeny (affineChart P).1 (affineChart P).2).1.val =
      Solidus416Math.Montgomery.x416 (bytesToNat s) 2 := by
  rw [scalar_bytes, hb] at h
  rw [Solidus416Core.MontgomeryProofs.x416_edwards_base]
  let k := Solidus416Math.Montgomery.clamp416 (bytesToNat s)
  have eq := Solidus416Math.Edwards.projEq_trans
    (Solidus416Math.Edwards.scalarAction_onCurve k Solidus416Math.Edwards.basepoint_onCurve) h
    (Solidus416Math.Edwards.projEq_symm (Solidus416Math.Edwards.basepoint_reduce k))
  have chart := Solidus416Core.MontgomeryProofs.affine_chart_congr hp
    (Solidus416Math.Edwards.scalarAction_onCurve _ Solidus416Math.Edwards.basepoint_onCurve) eq
  rw [chart]

theorem x416_base (s : Bytes) :
    ∃ out, montgomery.x416_base s = ok out ∧
      bytesToNat out = Solidus416Math.Montgomery.x416 (bytesToNat s) 2 ∧
      bytesToNat out < Solidus416Math.p := by
  obtain ⟨P, eP, vP, hP, lP⟩ := EdwardsCombProofs.edwards_mul_base (clampBytes s)
  obtain ⟨out, eo, lo, ho⟩ := to_montgomery_u_bytes P vP hP
  refine ⟨out, ?_, lo.trans (base_image _ _ (clamp_value s) _ hP.1 lP), ho⟩
  simp only [montgomery.x416_base, solidus416_ifma.zeroize.Zeroizing.new,
    solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, clamp, bind_ok]
  change Std.bind (edwards.EdwardsPoint.mul_base_bytes (clampBytes s)) _ = _
  rw [eP, bind_ok, eo]

theorem x416_base_batch8 (s : Array Bytes 8#usize) :
    ∃ out, montgomery.x416_base_batch8 s = ok out ∧
      ∀ l < 8, bytesToNat out[l]! = Solidus416Math.Montgomery.x416 (bytesToNat s[l]!) 2 ∧
        bytesToNat out[l]! < Solidus416Math.p := by
  obtain ⟨k, ek, lk⟩ := batch_clamp s
  obtain ⟨P, eP, vP, hP⟩ := EdwardsCombProofs.edwards8_mul_base k
  obtain ⟨out, eo, lo⟩ := to_montgomery_u_bytes_batch8 P vP (fun l hl => (hP l hl).1)
  refine ⟨out, ?_, fun l hl => ⟨(lo l hl).1.trans ?_, (lo l hl).2⟩⟩
  · simp only [montgomery.x416_base_batch8, ek,
      solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, eP, eo, bind_ok]
  · exact base_image _ _ (lk l hl) _ (hP l hl).1.1 (hP l hl).2

theorem x416_base_batch8_dispatch (s : Array Bytes 8#usize) :
    montgomery.x416_base_batch8 s =
      montgomery.x416_batch8 s (Array.repeat 8#usize basepointBytes) := by
  obtain ⟨a, ea, la⟩ := x416_base_batch8 s
  obtain ⟨b, eb, lb⟩ := x416_batch8 s (Array.repeat 8#usize basepointBytes)
  have eq : a = b := by
    apply Solidus416Core.FieldProofs.array_ext_of_reads
    intro l hl
    apply Solidus416Core.MontgomeryProofs.bytes_value_injective
    rw [(la l hl).1, (lb l hl).1,
      Solidus416Core.FieldProofs.read_repeat (n := 8#usize) basepointBytes l hl, basepoint_value]
  rw [ea, eb, eq]

/-- Equality of the encoded outputs for every input, including the neutral
case where the clamped integer is a multiple of the generator order. -/
theorem x416_base_dispatch (s : Bytes) :
    montgomery.x416_base s = montgomery.x416 s basepointBytes := by
  obtain ⟨a, ea, la, _⟩ := x416_base s
  obtain ⟨b, eb, lb, _⟩ := x416 s basepointBytes
  have eq : a = b := Solidus416Core.MontgomeryProofs.bytes_value_injective (by rw [la, lb, basepoint_value])
  rw [ea, eb, eq]

theorem x416_base_four_times_order (s : Bytes) (hs : bytesToNat s = 4 * Solidus416Math.n) :
    montgomery.x416_base s = ok (Array.repeat 52#usize 0#u8) ∧
      montgomery.x416 s basepointBytes = ok (Array.repeat 52#usize 0#u8) := by
  obtain ⟨out, e, l, _⟩ := x416_base s
  have clamp_order : Solidus416Math.Montgomery.clamp416 (4 * Solidus416Math.n) = 4 * Solidus416Math.n := by
    decide +kernel
  have v : bytesToNat out = 0 := by
    rw [l, hs, Solidus416Core.MontgomeryProofs.x416_edwards_base, clamp_order, Nat.mul_mod_left]
    change (montgomeryIsogeny (affineChart Solidus416Math.Edwards.identity).1
      (affineChart Solidus416Math.Edwards.identity).2).1.val = 0
    have hx : (affineChart Solidus416Math.Edwards.identity).1 = 0 := by
      simp only [affineChart, Solidus416Math.Edwards.identity, zero_mul]
    rw [hx, Solidus416Core.EdwardsCoreProofs.montgomeryIsogeny_zero]
    rfl
  have eq : out = Array.repeat 52#usize 0#u8 :=
    Solidus416Core.MontgomeryProofs.bytes_value_injective (v.trans (by decide : bytesToNat (Array.repeat 52#usize 0#u8) = 0).symm)
  rw [← x416_base_dispatch s, e, eq]
  exact ⟨rfl,rfl⟩

end Solidus416IfmaCore.MontgomeryProofs
