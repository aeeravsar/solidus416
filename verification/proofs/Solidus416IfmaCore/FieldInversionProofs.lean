import Solidus416IfmaCore.FieldLaneProofs

/-! Lane-wise exponentiation for the shared inversion chain. -/

open Aeneas Aeneas.Std Result ControlFlow
open solidus416_ifma solidus416_ifma.portable
open Solidus416Math (p)
open Solidus416Math.PrimeP (F pow_times)
open Lean.Grind
open Solidus416IfmaCore.FieldProofs (Valid laneField)
open Solidus416IfmaCore.FieldProductProofs (fe4_mul fe4_square_power fe8_mul fe8_square_power)
open Solidus416Core.FieldProofs (loop_next loop_last next_index)

set_option Elab.async false
set_option exponentiation.threshold 1024

namespace Solidus416IfmaCore.FieldInversionProofs

local macro "square_n_loop_proof" "[" run:ident "," body:Lean.Parser.Tactic.simpLemma "," square:ident "," n:ident "," i:ident "," a:ident "," ha:ident "]" : tactic =>
  `(tactic| (
    generalize he : ($n).val-($i).val = fuel
    induction fuel generalizing $i $a with
    | zero =>
      refine ⟨$a, ?_, $ha, fun l _ => ?_⟩
      · unfold $run
        apply loop_last
        simp only [$body, show ¬ $i < $n from Nat.not_lt.mpr (by omega : ($n).val ≤ ($i).val),
          ite_false]
      · rw [Nat.pow_zero, Semiring.pow_one]
    | succ fuel ih =>
      have ilt : ($i).val < ($n).val := by omega
      let j := Usize.ofNat (($i).val+1) (Nat.le_trans (by omega : ($i).val+1 ≤ 207) (by decide))
      have hj : j.val = ($i).val+1 := rfl
      have inc : $i + 1#usize = ok j := next_index _ _
        (Nat.le_trans (by change ($i).val + 1 ≤ 207; omega) (by decide))
      obtain ⟨s,es,hs,hf⟩ := $square $a $ha
      obtain ⟨r,er,hr,rf⟩ := ih j s (by omega) hs (by omega)
      refine ⟨r, ?_, hr, fun l hl => ?_⟩
      · unfold $run at er ⊢
        apply loop_next _ er
        simp only [$body, show $i < $n from ilt, ite_true, es, inc, bind_ok]
      · rw [rf l hl, hf l hl, ← pow_times]
        congr 1
        rw [Nat.pow_succ, Nat.mul_comm 2]))

private theorem fe4_square_n_loop (n i : Usize) (a : field.Fe4) (hi : i.val ≤ n.val)
    (hn : n.val ≤ 207) (ha : Valid a) :
    ∃ r, field.Fe4.square_n_loop n a i = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l ^ (2^(n.val-i.val)) := by
  square_n_loop_proof [field.Fe4.square_n_loop, field.Fe4.square_n_loop.body, fe4_square_power, n, i, a, ha]

private theorem fe8_square_n_loop (n i : Usize) (a : field.Fe8) (hi : i.val ≤ n.val)
    (hn : n.val ≤ 207) (ha : Valid a) :
    ∃ r, field.Fe8.square_n_loop n a i = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l ^ (2^(n.val-i.val)) := by
  square_n_loop_proof [field.Fe8.square_n_loop, field.Fe8.square_n_loop.body, fe8_square_power, n, i, a, ha]

local macro "square_n_proof" "[" loopSpec:ident "," a:ident "," n:ident "," ha:ident "," hn:ident "]" : tactic =>
  `(tactic| (
    obtain ⟨r,er,hr,h⟩ := $loopSpec $n 0#usize $a (Nat.zero_le _) $hn $ha
    exact ⟨r,er,hr,by simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] using h⟩))

theorem fe4_square_n (a : field.Fe4) (n : Usize) (ha : Valid a) (hn : n.val ≤ 207) :
    ∃ r, field.Fe4.square_n a n = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l ^ (2^n.val) := by
  square_n_proof [fe4_square_n_loop, a, n, ha, hn]

theorem fe8_square_n (a : field.Fe8) (n : Usize) (ha : Valid a) (hn : n.val ≤ 207) :
    ∃ r, field.Fe8.square_n a n = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l ^ (2^n.val) := by
  square_n_proof [fe8_square_n_loop, a, n, ha, hn]

local macro "inversion_chain_proof" "[" run:Lean.Parser.Tactic.simpLemma "," square:ident "," squareN:ident "," mul:ident "," a:ident "," ha:ident "]" : tactic =>
  `(tactic| (
    obtain ⟨s1, es1, hs1, ls1⟩ := $square $a $ha
    obtain ⟨x2, e2, h2, l2⟩ := $mul s1 $a hs1 $ha
    obtain ⟨s2, es2, hs2, ls2⟩ := $square x2 h2
    obtain ⟨x3, e3, h3, l3⟩ := $mul s2 $a hs2 $ha
    obtain ⟨s3, es3, hs3, ls3⟩ := $squareN x3 3#usize h3 (by decide)
    obtain ⟨x6, e6, h6, l6⟩ := $mul s3 x3 hs3 h3
    obtain ⟨s6, es6, hs6, ls6⟩ := $squareN x6 6#usize h6 (by decide)
    obtain ⟨x12, e12, h12, l12⟩ := $mul s6 x6 hs6 h6
    obtain ⟨s12, es12, hs12, ls12⟩ := $squareN x12 12#usize h12 (by decide)
    obtain ⟨x24, e24, h24, l24⟩ := $mul s12 x12 hs12 h12
    obtain ⟨s24, es24, hs24, ls24⟩ := $square x24 h24
    obtain ⟨x25, e25, h25, l25⟩ := $mul s24 $a hs24 $ha
    obtain ⟨s25, es25, hs25, ls25⟩ := $squareN x25 25#usize h25 (by decide)
    obtain ⟨x50, e50, h50, l50⟩ := $mul s25 x25 hs25 h25
    obtain ⟨s50, es50, hs50, ls50⟩ := $squareN x50 50#usize h50 (by decide)
    obtain ⟨x100, e100, h100, l100⟩ := $mul s50 x50 hs50 h50
    obtain ⟨s100, es100, hs100, ls100⟩ := $squareN x100 3#usize h100 (by decide)
    obtain ⟨x103, e103, h103, l103⟩ := $mul s100 x3 hs100 h3
    obtain ⟨s103, es103, hs103, ls103⟩ := $squareN x103 103#usize h103 (by decide)
    obtain ⟨x206, e206, h206, l206⟩ := $mul s103 x103 hs103 h103
    obtain ⟨s206, es206, hs206, ls206⟩ := $square x206 h206
    obtain ⟨x207, e207, h207, l207⟩ := $mul s206 $a hs206 $ha
    obtain ⟨s207, es207, hs207, ls207⟩ := $squareN x207 207#usize h207 (by decide)
    obtain ⟨r, er, hr, lr⟩ := $mul s207 x206 hs207 h206
    refine ⟨r, ?_, hr, ?_⟩
    · simp only [$run, es1, e2, es2, e3, es3, e6,
        es6, e12, es12, e24, es24, e25, es25, e50, es50, e100, es100,
        e103, es103, e206, es206, e207, es207, er, bind_ok]
    · intro l hl
      have append (x : F) (i n j : Nat) : (x^i)^n * x^j = x^(i*n+j) := by
        rw [← pow_times, Semiring.pow_add]
      have append_base (x : F) (i : Nat) : (x^i)^2 * x = x^(i*2+1) :=
        (congrArg (· * x) (pow_times x i 2).symm).trans (Semiring.pow_succ x (i*2)).symm
      have mul_base (x : F) (i : Nat) : x^i * x = x^(i+1) :=
        (Semiring.pow_succ x i).symm
      rw [lr l hl, ls207 l hl, l207 l hl, ls206 l hl, l206 l hl, ls103 l hl, l103 l hl,
        ls100 l hl, l100 l hl, ls50 l hl, l50 l hl, ls25 l hl, l25 l hl, ls24 l hl, l24 l hl,
        ls12 l hl, l12 l hl, ls6 l hl, l6 l hl, ls3 l hl, l3 l hl, ls2 l hl, l2 l hl, ls1 l hl]
      simp only [append_base, append, mul_base]
      congr 1))

theorem fe4_pow_p_minus_3_div_4 (a : field.Fe4) (ha : Valid a) :
    ∃ r, field.Fe4.pow_p_minus_3_div_4 a = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = laneField a l ^ ((p - 3) / 4) := by
  inversion_chain_proof [field.Fe4.pow_p_minus_3_div_4, fe4_square_power, fe4_square_n, fe4_mul, a, ha]

theorem fe8_pow_p_minus_3_div_4 (a : field.Fe8) (ha : Valid a) :
    ∃ r, field.Fe8.pow_p_minus_3_div_4 a = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = laneField a l ^ ((p - 3) / 4) := by
  inversion_chain_proof [field.Fe8.pow_p_minus_3_div_4, fe8_square_power, fe8_square_n, fe8_mul, a, ha]

local macro "invert_proof" "[" run:Lean.Parser.Tactic.simpLemma "," pow:ident "," squareN:ident "," mul:ident "," a:ident "," ha:ident "]" : tactic =>
  `(tactic| (
    obtain ⟨x, ex, hx, lx⟩ := $pow $a $ha
    obtain ⟨s, es, hs, ls⟩ := $squareN x 2#usize hx (by decide)
    obtain ⟨r, er, hr, lr⟩ := $mul s $a hs $ha
    refine ⟨r, by simp only [$run, ex, es, er, bind_ok], hr, fun l hl => ?_⟩
    rw [lr l hl, ls l hl, lx l hl, ← pow_times, ← Semiring.pow_succ]
    rfl))

theorem fe4_invert (a : field.Fe4) (ha : Valid a) :
    ∃ r, field.Fe4.invert a = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = Solidus416Math.PrimeP.inv (laneField a l) := by
  invert_proof [field.Fe4.invert, fe4_pow_p_minus_3_div_4, fe4_square_n, fe4_mul, a, ha]

theorem fe8_invert (a : field.Fe8) (ha : Valid a) :
    ∃ r, field.Fe8.invert a = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = Solidus416Math.PrimeP.inv (laneField a l) := by
  invert_proof [field.Fe8.invert, fe8_pow_p_minus_3_div_4, fe8_square_n, fe8_mul, a, ha]

open Solidus416Core.FieldProofs (ValidRust toField index_ok)
open FieldLaneProofs (quad quad_valid zero_valid mul_quads)
open FieldCodecProofs (fe4_pack_limbs_field fe4_unpack_field)

theorem invert_limbs (a : FieldProofs.Limbs) (ha : ValidRust a) :
    ∃ r, field.invert_limbs a = ok r ∧ ValidRust r ∧
      toField r = Solidus416Math.PrimeP.inv (toField a) := by
  let input := quad a field.ZERO field.ZERO field.ZERO
  have v := quad_valid a field.ZERO field.ZERO field.ZERO ha zero_valid zero_valid zero_valid
  obtain ⟨x, ex, vx, lx⟩ := fe4_pack_limbs_field input v
  obtain ⟨y, ey, vy, ly⟩ := fe4_invert x vx
  obtain ⟨r, er, vr, lr⟩ := fe4_unpack_field y vy
  refine ⟨r[0]!, ?_, vr 0 (by decide), ?_⟩
  · simp only [field.invert_limbs, show Array.make 4#usize [a, field.ZERO, field.ZERO, field.ZERO] = input from rfl,
      ex, ey, er, index_ok r 0#usize (by decide), show (0#usize : Usize).val = 0 from rfl, bind_ok]
  · rw [lr 0 (by decide), ly 0 (by decide), lx 0 (by decide)]
    rfl

theorem mul_limbs (a b : FieldProofs.Limbs) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, field.mul_limbs a b = ok r ∧ ValidRust r ∧ toField r = toField a * toField b := by
  let row (x : FieldProofs.Limbs) := quad x field.ZERO field.ZERO field.ZERO
  have v x (hx : ValidRust x) := quad_valid x field.ZERO field.ZERO field.ZERO hx zero_valid zero_valid zero_valid
  obtain ⟨r, pa, pb, pr, ea, eb, ep, er, vr, lr⟩ := mul_quads (row a) (row b) (v a ha) (v b hb)
  refine ⟨r[0]!, ?_, vr 0 (by decide), lr 0 (by decide)⟩
  simp only [field.mul_limbs, show ∀ x, Array.make 4#usize [x, field.ZERO, field.ZERO, field.ZERO] = row x from fun _ => rfl,
    ea, eb, ep, er, index_ok r 0#usize (by decide), show (0#usize : Usize).val = 0 from rfl, bind_ok]

end Solidus416IfmaCore.FieldInversionProofs
