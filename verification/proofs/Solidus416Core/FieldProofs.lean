import Solidus416Core.Funs
import Solidus416Math.PrimeP

/-!
Refinement of the MIR extracted from `field.rs`. The conversion functions keep the
stored digits in Rust order. Each public specification identifies an actual successful
return from the extracted computation.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open scoped BigOperators
open Solidus416Math (p p_pos)
open Solidus416Math.PrimeP (F residue residue_eq res_add res_mul)
open solidus416.field

-- Keep the large MIR proofs from elaborating in parallel on small machines.
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Solidus416Core.FieldProofs

set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

private theorem p_value : p = 169230328010303641331690318856389386196071598838855992136870091178871743226194193992506142233229486675299383870011013888737279 := rfl

/-- Radix of the eight digits stored by Rust. -/
abbrev B : Nat := 0x10000000000000

def ValidRust (x : FieldElement) : Prop := ∀ i < 8, x[i]!.val < B

private def radixValue (digit : Nat → Nat) : Nat :=
  digit 0 + B * (digit 1 + B * (digit 2 + B * (digit 3 + B *
    (digit 4 + B * (digit 5 + B * (digit 6 + B * digit 7))))))

def arrayValue {ty : UScalarTy} (a : Array (UScalar ty) 8#usize) : Nat :=
  radixValue fun i => a[i]!.val

def toNatRust (x : FieldElement) : Nat := arrayValue x

def toField (x : FieldElement) : F := residue (toNatRust x)

theorem toField_val (x : FieldElement) : (toField x).val = toNatRust x % p := rfl

local macro "radix_omega" : tactic =>
  `(tactic| (simp only [B, p_value, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul] at *; omega))

private theorem eight_bounds (f : Nat → Nat) (n : Nat) :
    (∀ i < 8, f i < n) ↔
      f 0 < n ∧ f 1 < n ∧ f 2 < n ∧ f 3 < n ∧ f 4 < n ∧ f 5 < n ∧ f 6 < n ∧ f 7 < n := by
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩
  · intro h i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

local macro "valid_bounds" h:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| simp only [ValidRust, eight_bounds, B, Nat.reducePow] at $h)

theorem valid_value_lt {x : FieldElement} (h : ValidRust x) : toNatRust x < B^8 := by
  valid_bounds h
  unfold toNatRust arrayValue radixValue
  radix_omega

/-! ### Checked scalar and array operations -/

theorem mask_ok : MASK = ok 4503599627370495#u64 := by
  unfold MASK solidus416.field.LIMB_BITS
  change Std.bind (ok 4503599627370496#u64) _ = _
  rw [bind_ok]
  rfl

private theorem low_digit (x : U64) :
    (x &&& 4503599627370495#u64).val = x.val % B := by
  change x.val &&& (2^52-1) = x.val % 2^52
  exact Nat.and_two_pow_sub_one_eq_mod ..

private theorem shift52 {ty : UScalarTy} (x : UScalar ty) (h : 52 < ty.numBits) :
    x >>> 52#usize = ok (UScalar.mk (x.bv >>> (52 : Nat))) := by
  change UScalar.shiftRight x 52#usize = _
  simp only [UScalar.shiftRight, show (52#usize).val = 52 by decide, h, ite_true]
  rfl

theorem shifted_val {ty : UScalarTy} (x : UScalar ty) (s : Nat) :
    (UScalar.mk (x.bv >>> s)).val = x.val / 2^s := by
  exact Nat.shiftRight_eq_div_pow ..

theorem rust_from_u64_spec (v : U64) :
    ∃ r, FieldElement.from_u64 v = ok r ∧ ValidRust r ∧ toNatRust r = v.val := by
  unfold FieldElement.from_u64
  simp only [solidus416.field.LIMB_BITS, mask_ok, bind_ok, lift, shift52 v (by decide)]
  refine ⟨_, rfl, ?_⟩
  have hv : v.val < 2^64 := v.bv.isLt
  simp [ValidRust, eight_bounds, toNatRust, arrayValue, radixValue, B]
  have hm : v.val &&& 4503599627370495 = v.val % 4503599627370496 := low_digit v
  have hs : (UScalar.mk (ty := .U64) (v.bv >>> (52 : Nat))).val = v.val / 4503599627370496 := shifted_val v 52
  omega

theorem modulus_ok : MODULUS = ok (Array.make 8#usize
    [4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64,
     4503599627370494#u64, 4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64]) := by
  unfold MODULUS
  rw [mask_ok, bind_ok]
  change Std.bind (ok 4503599627370494#u64) _ = _
  rw [bind_ok]

theorem index_ok {α n} [Inhabited α] (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize a i = ok a[i.val]! := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Array.index_usize, List.getElem?_eq_getElem hi, Array.getElem!_Nat_eq]

theorem update_ok {α n} (a : Array α n) (i : Usize) (v : α)
    (h : i.val < n.val) : Array.update a i v = ok (a.set i v) := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Array.update, List.getElem?_eq_getElem hi]
  rfl

theorem read_set {α n} [Inhabited α] (a : Array α n) (i : Usize) (v : α)
    (j : Nat) (he : i.val = j) (hi : j < n.val) : (a.set i v)[j]! = v :=
  Array.getElem!_Nat_set_eq a i j v ⟨he, by simpa using hi⟩

theorem read_make {α n} [Inhabited α] (l : List α) (h : l.length = n.val) (i : Nat) :
    (Array.make n l h)[i]! = l[i]! := by simp only [Array.getElem!_Nat_eq, Array.make_val]

theorem read_repeat {α n} [Inhabited α] (v : α) (i : Nat) (h : i < n.val) :
    (Array.repeat n v)[i]! = v := by simp only [Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_replicate v h]

theorem add_ok {ty} (x y : UScalar ty) (h : x.val + y.val < 2^ty.numBits) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) h) := by
  change UScalar.tryMk _ _ = _
  simp [UScalar.tryMk, UScalar.tryMkOpt, h, Result.ofOption]

theorem mul_ok {ty} (x y : UScalar ty) (h : x.val * y.val < 2^ty.numBits) :
    x * y = ok (UScalar.ofNatCore (x.val * y.val) h) := by
  change UScalar.tryMk _ _ = _
  simp [UScalar.tryMk, UScalar.tryMkOpt, h, Result.ofOption]

theorem sub_ok {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    x - y = ok (UScalar.ofNatCore (x.val - y.val)
      (lt_of_le_of_lt (Nat.sub_le ..) x.bv.isLt)) := by
  change UScalar.sub x y = _
  simp [UScalar.sub, Nat.not_lt.mpr h]
  apply UScalar.eq_of_val_eq
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) x.bv.isLt)

theorem shr_ok {ty : UScalarTy} (x : UScalar ty) (h : 52 < ty.numBits) :
    x >>> 52#usize = ok (UScalar.ofNatCore (x.val / B)
      (lt_of_le_of_lt (Nat.div_le_self ..) x.bv.isLt)) := by
  rw [shift52 x h]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  exact shifted_val x 52

theorem low_wide (x : U128) :
    (x &&& core.convert.num.FromU128U64.from 4503599627370495#u64).val = x.val % B := by
  change x.val &&& (2^52-1) = x.val % 2^52
  exact Nat.and_two_pow_sub_one_eq_mod ..

theorem next_index (x y : Usize) (h : x.val + y.val ≤ UScalar.cMax .Usize) :
    x + y = ok (Usize.ofNat (x.val + y.val) h) :=
  add_ok x y _

theorem mul_index (x y : Usize) (h : x.val * y.val ≤ UScalar.cMax .Usize) :
    x * y = ok (Usize.ofNat (x.val * y.val) h) :=
  mul_ok x y _

theorem loop_next {α β} {body : α → Result (ControlFlow α β)} {x y r}
    (h : body x = ok (cont y)) (t : loop body y = ok r) : loop body x = ok r := by
  rw [loop, h, bind_ok]
  exact t

theorem loop_last {α β} {body : α → Result (ControlFlow α β)} {x r}
    (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop, h, bind_ok]

theorem wrapping_add_exact {ty} (x y : UScalar ty)
    (h : x.val + y.val < 2^ty.numBits) :
    x.wrapping_add y = UScalar.ofNatCore (x.val + y.val) h := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by simpa only [UScalar.size_def] using h)

theorem wrapping_mul_exact {ty} (x y : UScalar ty)
    (h : x.val * y.val < 2^ty.numBits) :
    x.wrapping_mul y = UScalar.ofNatCore (x.val * y.val) h := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (by simpa only [UScalar.size_def] using h)

theorem wrapping_sub_exact {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    (x.wrapping_sub y).val = x.val - y.val := by
  rw [UScalar.wrapping_sub_val_eq]
  have hx := x.bv.isLt
  have hy := y.bv.isLt
  change x.val < 2^ty.numBits at hx
  change y.val < 2^ty.numBits at hy
  simp only [UScalar.size_def]
  have he : x.val + (2^ty.numBits - y.val) = x.val - y.val + 2^ty.numBits := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) hx)]

theorem shl_one_exact {ty : UScalarTy} (x : UScalar ty) (hw : 1 < ty.numBits)
    (h : x.val * 2 < 2^ty.numBits) :
    x <<< 1#i32 = ok (UScalar.ofNatCore (x.val * 2) h) := by
  change UScalar.shiftLeft_IScalar x 1#i32 = _
  simp only [UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    show (1#i32).val ≥ 0 by decide, show (1#i32).toNat = 1 by decide, hw, ite_true]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (x.bv <<< (1 : Nat)).toNat = x.val * 2
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

local macro "mir_simp" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | decide | (
    try simp only [UScalar.cMax, UScalar.rMax_eq_pow_numBits, UScalarTy.U32_numBits_eq, Array.property, wrapping_sub_exact, core.convert.num.FromU128U64.from_val_eq,
      core.convert.num.FromU128U32.from_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNat, UScalar.cMax,
      shifted_val, UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq, Nat.reducePow,
      Nat.add_zero, Nat.reduceAdd, B]
    omega)) only [
    $ds,*, solidus416.field.LIMB_BITS,
    core.num.U64.wrapping_add, core.num.U128.wrapping_add, core.num.U128.wrapping_mul, core.num.U128.wrapping_sub,
    wrapping_add_exact, wrapping_mul_exact, wrapping_sub_exact,
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_select, modulus_ok,
    mask_ok, index_ok, update_ok, bind_ok, lift,
    ↓read_set, read_repeat, read_make, List.getElem!_cons_zero, List.getElem!_cons_nzero,
    Nat.reduceSub, ↓Array.getElem!_Nat_set_ne,
    Array.property, mul_index, next_index, UScalar.ofNatCore_val_eq, UScalar.ofNat,
    core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U32.from_val_eq,
    low_wide, shifted_val, shr_ok, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul, Nat.add_zero, Nat.zero_add,
    UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq, add_ok, mul_ok, sub_ok,
    ite_true, ite_false, ↓ite_eq_left, ↓ite_eq_right])

local macro "run_steps" n:num body:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
    iterate $n (apply loop_next; · mir_simp [$body] <;> rfl)
    apply loop_last
    mir_simp [$body] <;> rfl))

theorem array_ext_of_reads {T : Type} [Inhabited T] {n : Usize} {a b : Array T n}
    (h : ∀ i < n.val, a[i]! = b[i]!) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [← getElem!_pos a.val i hi, ← getElem!_pos b.val i hj]
  simpa only [Array.getElem!_Nat_eq] using h i (by simpa using hi)

theorem array_write_loop_spec {T S : Type} [Inhabited T] {n : Usize}
    (body : S → Result (ControlFlow S (Array T n)))
    (state : Array T n → Usize → S) (f : Nat → T)
    (step : ∀ out i, i.val < n.val → ∃ j, j.val = i.val + 1 ∧
      body (state out i) = ok (cont (state (out.set i (f i.val)) j)))
    (stop : ∀ out i, n.val ≤ i.val → body (state out i) = ok (done out))
    (out : Array T n) (i : Usize) (hi : i.val ≤ n.val)
    (prefix_eq : ∀ j < i.val, out[j]! = f j) :
    ∃ r, loop body (state out i) = ok r ∧ ∀ j < n.val, r[j]! = f j := by
  generalize hm : n.val - i.val = m
  induction m generalizing out i with
  | zero =>
    exact ⟨out, loop_last (stop out i (by omega)), fun j hj => prefix_eq j (by omega)⟩
  | succ m ih =>
    have ilt : i.val < n.val := by omega
    obtain ⟨j, hj, e⟩ := step out i ilt
    obtain ⟨r, er, hr⟩ := ih (out.set i (f i.val)) j (by omega) (by
      intro k hk
      by_cases eq : i.val = k
      · rw [read_set _ _ _ _ eq (by omega), ← eq]
      · rw [Array.getElem!_Nat_set_ne out i k _ eq]
        exact prefix_eq k (by omega)) (by omega)
    exact ⟨r, loop_next e er, hr⟩

private def selectLimb (a b : U64) (choice : U8) : U64 :=
  if choice = 1#u8 then b
  else if choice = 0#u8 then a
  else
    let mask := U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice)
    a ^^^ (mask &&& (a ^^^ b))

private theorem selectLimb_valid (a b : U64) (c : U8) (ha : a.val < B) (hb : b.val < B) :
    (selectLimb a b c).val < B := by
  unfold selectLimb
  split
  · exact hb
  split
  · exact ha
  exact Nat.xor_lt_two_pow (n := 52) ha
    (Nat.lt_of_le_of_lt Nat.and_le_right (Nat.xor_lt_two_pow (n := 52) ha hb))

theorem rust_conditional_select_spec (a b : FieldElement) (choice : U8)
    (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      ValidRust r ∧ (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) := by
  let f (i : Nat) := selectLimb a[i]! b[i]! choice
  let body (s : FieldElement × FieldElement × FieldElement × Usize) :=
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body
      choice s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (a, b, out, i)) f
    (fun out i hlt => by
      let j := Usize.ofNat (i.val + 1) (by
        exact Nat.le_trans (by change i.val < 8 at hlt; omega : i.val + 1 ≤ 8) (by decide))
      have next : i + 1#usize = ok j := next_index _ _ _
      have selected : _root_.U64.Insts.SubtleConditionallySelectable.conditional_select
          a[i.val]! b[i.val]! choice = ok (f i.val) := by
        simp only [_root_.U64.Insts.SubtleConditionallySelectable.conditional_select,
          f, selectLimb, beq_iff_eq]
        split <;> first | rfl | (split <;> rfl)
      exact ⟨j, rfl, by
        simp only [body, FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
          show i < 8#usize from hlt, ite_true, index_ok _ i hlt, bind_ok, selected,
          update_ok out i (f i.val) hlt, next]⟩)
    (fun out i h => by
      simp only [body, FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        show ¬ i < 8#usize from Nat.not_lt.mpr h, ite_false])
    (Array.repeat 8#usize 0#u64) 0#usize (by decide)
    (fun _ h => (Nat.not_lt_zero _ h).elim)
  have digit_valid (i : Nat) (hi : i < 8) : r[i]!.val < B := by
    rw [hr i hi]
    apply selectLimb_valid
    exacts [ha i hi, hb i hi]
  refine ⟨r, by
    unfold FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop
    exact (congrArg (fun x => Std.bind x ok) er).trans (bind_ok r ok),
    digit_valid, ?_, ?_⟩
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi]
    simp [f, selectLimb, h, show (0#u8 : U8) ≠ 1#u8 by decide]
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi]
    simp [f, selectLimb, h]

/-! ### Radix carry propagation and reduction -/

private abbrev CarryDigits (ty : UScalarTy) := Array (UScalar ty) 8#usize
private abbrev CarryState (ty : UScalarTy) := CarryDigits ty × UScalar ty × Usize

private def carryIn {ty} (a : CarryDigits ty) : Nat → Nat
  | 0 => 0
  | i+1 => (a[i]!.val + carryIn a i) / B

private theorem radix_bound {ty} (a : CarryDigits ty) (h : ∀ i < 8, a[i]!.val < B) :
    arrayValue a < B^8 := by
  simp only [eight_bounds] at h
  unfold arrayValue radixValue
  radix_omega

private theorem carry_scan {ty R} (body : CarryState ty → Result (ControlFlow (CarryState ty) R))
    (finish : CarryDigits ty → UScalar ty → R) (a : CarryDigits ty) (zero : UScalar ty)
    (hz : zero.val = 0) (limit bound : Nat) (hb : 0 < bound)
    (ha : ∀ i < 8, a[i]!.val < limit) (hcarry : limit + bound ≤ B * bound)
    (step : ∀ (s : CarryState ty), s.2.2.val < 8 → s.1[s.2.2.val]!.val < limit →
      s.2.1.val < bound →
      ∃ d c j, body s = ok (cont (s.1.set s.2.2 d, c, j)) ∧
        d.val = (s.1[s.2.2.val]!.val + s.2.1.val) % B ∧
        c.val = (s.1[s.2.2.val]!.val + s.2.1.val) / B ∧ j.val = s.2.2.val + 1)
    (stop : ∀ (s : CarryState ty), 8 ≤ s.2.2.val → body s = ok (done (finish s.1 s.2.1))) :
    ∃ r c, loop body (a, zero, 0#usize) = ok (finish r c) ∧
      (∀ i < 8, r[i]!.val < B) ∧ c.val < bound ∧
      arrayValue r + B^8 * c.val = arrayValue a := by
  let digit (i : Nat) := (a[i]!.val + carryIn a i) % B
  have run (out : CarryDigits ty) (c : UScalar ty) (i : Usize)
      (hi : i.val ≤ 8) (hc : c.val = carryIn a i.val) (hcb : c.val < bound)
      (before : ∀ k < i.val, out[k]!.val = digit k)
      (after : ∀ k < 8, i.val ≤ k → out[k]! = a[k]!) :
      ∃ r top, loop body (out,c,i) = ok (finish r top) ∧
        (∀ k < 8, r[k]!.val = digit k) ∧ top.val = carryIn a 8 ∧ top.val < bound := by
    generalize hf : 8 - i.val = fuel
    induction fuel generalizing out c i with
    | zero =>
      have eq : i.val = 8 := by omega
      exact ⟨out, c, loop_last (stop (out,c,i) (by change 8 ≤ i.val; omega)), by simpa only [eq] using before,
        by simpa only [eq] using hc, hcb⟩
    | succ fuel ih =>
      have ilt : i.val < 8 := by omega
      obtain ⟨d, next, j, hs, hd, hnext, hj⟩ :=
        step (out,c,i) ilt (by simpa only [after i.val ilt (Nat.le_refl _)] using ha i.val ilt) hcb
      change d.val = (out[i.val]!.val + c.val) % B at hd
      change next.val = (out[i.val]!.val + c.val) / B at hnext
      change j.val = i.val + 1 at hj
      rw [after i.val ilt (Nat.le_refl _)] at hd hnext
      have next_lt : next.val < bound := by
        rw [hnext, Nat.div_lt_iff_lt_mul (by decide : 0 < B), Nat.mul_comm]
        have := ha i.val ilt
        omega
      obtain ⟨r, top, hr, rd, rc, rb⟩ := ih (out.set i d) next j (by omega)
        (by rw [hj, carryIn, ← hc]; exact hnext) next_lt
        (fun k hk => by
          by_cases e : i.val = k
          · rw [read_set out i d k e (show k < 8 from by omega), ← e, hd, hc]
          · rw [Array.getElem!_Nat_set_ne _ _ _ _ e]
            exact before k (by omega))
        (fun k hk hge => by
          rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ k)]
          exact after k hk (by omega)) (by omega)
      exact ⟨r, top, loop_next hs hr, rd, rc, rb⟩
  obtain ⟨r, c, he, hd, hc, hcb⟩ := run a zero 0#usize (by decide) hz (by rw [hz]; exact hb)
    (fun _ h => (Nat.not_lt_zero _ h).elim) (fun _ _ _ => rfl)
  refine ⟨r, c, he, fun i hi => by rw [hd i hi]; exact Nat.mod_lt _ (by decide), hcb, ?_⟩
  have digit_mass (i : Nat) (hi : i < 8) :
      r[i]!.val + B * carryIn a (i+1) = a[i]!.val + carryIn a i := by
    rw [hd i hi, carryIn]
    exact Nat.mod_add_div _ _
  unfold arrayValue radixValue
  rw [hc]
  have h0 := digit_mass 0 (by decide)
  have h1 := digit_mass 1 (by decide)
  have h2 := digit_mass 2 (by decide)
  have h3 := digit_mass 3 (by decide)
  have h4 := digit_mass 4 (by decide)
  have h5 := digit_mass 5 (by decide)
  have h6 := digit_mass 6 (by decide)
  have h7 := digit_mass 7 (by decide)
  change r[0]!.val + B * carryIn a 1 = a[0]!.val + 0 at h0
  clear * - h0 h1 h2 h3 h4 h5 h6 h7
  radix_omega

local macro "carry_step" "[" body:Lean.Parser.Tactic.simpLemma "," ty:term "," mask:term "]" : tactic =>
  `(tactic| (
    rintro ⟨a, c, i⟩ hi ha hc
    change i.val < 8 at hi
    change a[i.val]!.val < _ at ha
    change c.val < _ at hc
    have hw : a[i.val]!.val + c.val < 2^($ty : UScalarTy).numBits := by
      simp only [UScalarTy.U64_numBits_eq, UScalarTy.U128_numBits_eq, Nat.reducePow] at *
      omega
    let wide : UScalar $ty := UScalar.ofNatCore (a[i.val]!.val + c.val) hw
    let low := wide &&& $mask
    let j := Usize.ofNat (i.val + 1) (Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide))
    have he : i + 1#usize = ok j := next_index _ _ _
    have hadd : UScalar.wrapping_add a[i.val]! c = wide := wrapping_add_exact _ _ hw
    have hu : Array.update a i low = ok (a.set i low) := update_ok a i low hi
    have hs := shr_ok wide (by decide)
    refine ⟨low, UScalar.ofNatCore (wide.val / B)
      (lt_of_le_of_lt (Nat.div_le_self ..) wide.bv.isLt), j, ?_, ?_, rfl, rfl⟩
    · simp only [$body, show i < 8#usize from hi, ite_true, index_ok a i hi, bind_ok,
        core.num.U64.wrapping_add, core.num.U128.wrapping_add, hadd, mask_ok, lift,
        solidus416.field.LIMB_BITS]
      change Std.bind (Array.update a i low) (fun out =>
        Std.bind (wide >>> 52#usize) (fun carry =>
          Std.bind (i + 1#usize) (fun next => ok (cont (out, carry, next))))) = _
      simp only [hu, hs, he, bind_ok]
    · first | exact low_digit wide | exact low_wide wide))

private theorem carry_scan_wide (a : CarryDigits .U128) (ha : ∀ i < 8, a[i]!.val < 3*2^109) :
    ∃ r c, FieldElement.carry_reduce_loop a 0#u128 0#usize = ok (r,c) ∧
      (∀ i < 8, r[i]!.val < B) ∧ c.val < 2^59 ∧
      arrayValue r + B^8 * c.val = arrayValue a := by
  unfold FieldElement.carry_reduce_loop
  apply carry_scan _ Prod.mk a 0#u128 rfl (3*2^109) (2^59) (by decide) ha (by decide)
  · carry_step [FieldElement.carry_reduce_loop.body, .U128,
      core.convert.num.FromU128U64.from 4503599627370495#u64]
  · rintro ⟨r,c,i⟩ hi
    simp only [FieldElement.carry_reduce_loop.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]

private theorem carry_scan_first (a : CarryDigits .U64) (ha : ∀ i < 8, a[i]!.val < 2^61) :
    ∃ r c, FieldElement.carry_reduce_u64_loop0 4503599627370495#u64 a 0#u64 0#usize = ok (r,c) ∧
      ValidRust r ∧ c.val < 512 + 1 ∧ arrayValue r + B^8 * c.val = arrayValue a := by
  unfold FieldElement.carry_reduce_u64_loop0
  apply carry_scan _ Prod.mk a 0#u64 rfl (2^61) (512 + 1) (by decide) ha (by decide)
  · carry_step [FieldElement.carry_reduce_u64_loop0.body, .U64, 4503599627370495#u64]
  · rintro ⟨r,c,i⟩ hi
    simp only [FieldElement.carry_reduce_u64_loop0.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]

private theorem carry_scan_second (a : CarryDigits .U64) (ha : ∀ i < 8, a[i]!.val < 2^61) :
    ∃ r, ∃ c : U64, FieldElement.carry_reduce_u64_loop1 4503599627370495#u64 a 0#u64 0#usize = ok r ∧
      ValidRust r ∧ arrayValue r + B^8 * c.val = arrayValue a := by
  unfold FieldElement.carry_reduce_u64_loop1
  obtain ⟨r,c,he,hv,_,hm⟩ :=
    carry_scan (fun (a,c,i) => FieldElement.carry_reduce_u64_loop1.body 4503599627370495#u64 a c i)
      (fun r _ => r) a 0#u64 rfl (2^61) (512 + 1) (by decide) ha (by decide) (by
        carry_step [FieldElement.carry_reduce_u64_loop1.body, .U64, 4503599627370495#u64]) (by
        rintro ⟨r,c,i⟩ hi
        simp only [FieldElement.carry_reduce_u64_loop1.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false])
  exact ⟨r,c,he,hv,hm⟩

private def foldCarry (a : FieldElement) (c : U64) : FieldElement :=
  (a.set 0#usize (UScalar.wrapping_add a[0]! c)).set 4#usize (UScalar.wrapping_add a[4]! c)

private theorem foldCarry_read (a : FieldElement) (c : U64) (i : Nat) (hi : i < 8)
    (h : ∀ j < 8, a[j]!.val + c.val < 2^64) :
    (foldCarry a c)[i]!.val = a[i]!.val + (if i = 0 ∨ i = 4 then c.val else 0) := by
  have h0 := h 0 (by decide)
  have h4 := h 4 (by decide)
  by_cases e0 : i = 0
  · subst i; mir_simp [foldCarry, eq_self, true_or]
  · by_cases e4 : i = 4
    · subst i; mir_simp [foldCarry, eq_self, or_true]
    · mir_simp [foldCarry, show (0#usize).val ≠ i from Ne.symm e0,
        show (4#usize).val ≠ i from Ne.symm e4, e0, e4, or_self, ite_false]

private theorem foldCarry_value (a : FieldElement) (c : U64)
    (h : ∀ j < 8, a[j]!.val + c.val < 2^64) :
    arrayValue (foldCarry a c) = arrayValue a + (1+B^4)*c.val := by
  simp (disch := first | assumption | decide) only [arrayValue, radixValue, foldCarry_read,
    ↓ite_eq_left, ↓ite_eq_right, Nat.add_zero]
  radix_omega

private theorem rust_carry_reduce_u64_spec (a : FieldElement)
    (ha : ∀ i < 8, a[i]!.val < 2^60) :
    ∃ r, FieldElement.carry_reduce_u64 a = ok r ∧ ValidRust r ∧
      toField r = residue (arrayValue a) := by
  let top := a[7]!
  let digit := top &&& 4503599627370495#u64
  have ht : top.val < 2^60 := ha 7 (by decide)
  let q : U64 := UScalar.ofNatCore (top.val / B) (lt_of_le_of_lt (Nat.div_le_self ..) top.bv.isLt)
  have hs : a[(7#usize).val]! >>> 52#usize = ok q := shr_ok top (by decide)
  have hq : q.val < 256 := by change top.val / B < 256; radix_omega
  have hd : digit.val < B := by
    change (top &&& 4503599627370495#u64).val < B
    rw [low_digit]
    exact Nat.mod_lt _ (by decide)
  let clipped := a.set 7#usize digit
  have clipped_read (i : Nat) (hi : i < 8) :
      clipped[i]!.val = if i = 7 then digit.val else a[i]!.val := by
    by_cases e : i = 7
    · subst i; rw [ite_eq_left rfl, read_set a 7#usize digit 7 rfl hi]
    · rw [ite_eq_right e, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm e)]
  have clipped_bound (i : Nat) (hi : i < 8) : clipped[i]!.val < 2^60 := by
    rw [clipped_read i hi]
    split
    · exact hd.trans (by decide)
    · exact ha i hi
  have clip_mass : arrayValue clipped + B^8 * q.val = arrayValue a := by
    simp (disch := decide) only [arrayValue, radixValue, clipped_read, ↓ite_eq_left, ↓ite_eq_right]
    have eq : digit.val + B * q.val = top.val := by
      change (top &&& 4503599627370495#u64).val + B * (top.val / B) = top.val
      rw [low_digit]
      exact Nat.mod_add_div _ _
    change _ = a[7]!.val at eq
    radix_omega
  let pre := foldCarry clipped q
  have clip_add (i : Nat) (hi : i < 8) : clipped[i]!.val + q.val < 2^64 := by
    have := clipped_bound i hi
    omega
  have pre_bound (i : Nat) (hi : i < 8) : pre[i]!.val < 2^61 := by
    rw [foldCarry_read _ _ _ hi clip_add]
    have := clipped_bound i hi
    split <;> omega
  have pre_top : pre[7]!.val < B := by
    rw [foldCarry_read _ _ 7 (by decide) clip_add, ite_eq_right (by decide), Nat.add_zero,
      clipped_read 7 (by decide), ite_eq_left rfl]
    exact hd
  have pre_mass : arrayValue pre + p * q.val = arrayValue a := by
    rw [foldCarry_value _ _ clip_add]
    radix_omega
  -- The top digit is masked, so the first pass can cross the radix boundary at most once.
  have pre_value : arrayValue pre + (1+B^4) < 2 * B^8 := by
    simp only [eight_bounds] at pre_bound
    unfold arrayValue radixValue
    radix_omega
  obtain ⟨mid,c,hm,hmid,_,mid_mass⟩ := carry_scan_first pre pre_bound
  have c_le : c.val ≤ 1 := by radix_omega
  let folded := foldCarry mid c
  have mid_add (i : Nat) (hi : i < 8) : mid[i]!.val + c.val < 2^64 := by
    have := hmid i hi
    radix_omega
  have fold_bound (i : Nat) (hi : i < 8) : folded[i]!.val < 2^61 := by
    rw [foldCarry_read _ _ _ hi mid_add]
    have := hmid i hi
    split <;> radix_omega
  have fold_value : arrayValue folded = arrayValue mid + (1+B^4)*c.val :=
    foldCarry_value _ _ mid_add
  -- A top carry subtracts a full radix range before the small fold is added back.
  have fold_small : arrayValue folded < B^8 := by
    by_cases cz : c.val = 0
    · have := radix_bound mid hmid
      radix_omega
    · radix_omega
  obtain ⟨r,last,he,hv,last_mass⟩ := carry_scan_second folded fold_bound
  have last_zero : last.val = 0 := by radix_omega
  refine ⟨r, ?_, hv, ?_⟩
  · have clip_ok : a.update 7#usize digit = ok clipped := update_ok a 7#usize digit (by decide)
    have index0 (t : FieldElement) : t.index_usize 0#usize = ok t[0]! :=
      index_ok t 0#usize (by decide)
    have index4 (t : FieldElement) : t.index_usize 4#usize = ok t[4]! :=
      index_ok t 4#usize (by decide)
    have update0 (t : FieldElement) (x : U64) : t.update 0#usize x = ok (t.set 0#usize x) :=
      update_ok t 0#usize x (by decide)
    have update4 (t : FieldElement) (x : U64) : t.update 4#usize x = ok (t.set 4#usize x) :=
      update_ok t 4#usize x (by decide)
    simp only [FieldElement.carry_reduce_u64, solidus416.field.LIMB_BITS, index_ok a 7#usize (by decide),
      hs, mask_ok, lift, bind_ok]
    change (do
      let t ← a.update 7#usize digit
      let x ← t.index_usize 0#usize
      let t ← t.update 0#usize (UScalar.wrapping_add x q)
      let y ← t.index_usize 4#usize
      let t ← t.update 4#usize (UScalar.wrapping_add y q)
      let (u, carry) ← FieldElement.carry_reduce_u64_loop0 4503599627370495#u64 t 0#u64 0#usize
      let x ← u.index_usize 0#usize
      let u ← u.update 0#usize (UScalar.wrapping_add x carry)
      let y ← u.index_usize 4#usize
      let u ← u.update 4#usize (UScalar.wrapping_add y carry)
      let v ← FieldElement.carry_reduce_u64_loop1 4503599627370495#u64 u 0#u64 0#usize
      ok v) = ok r
    simp (disch := decide) only [clip_ok, index0, index4, update0, update4, bind_ok,
      ↓Array.getElem!_Nat_set_ne]
    change (do
      let (t,k) ← FieldElement.carry_reduce_u64_loop0 4503599627370495#u64 pre 0#u64 0#usize
      let v ← FieldElement.carry_reduce_u64_loop1 4503599627370495#u64 (foldCarry t k) 0#u64 0#usize
      ok v) = ok r
    rw [hm, bind_ok]
    change Std.bind (FieldElement.carry_reduce_u64_loop1 4503599627370495#u64 folded 0#u64 0#usize) ok = ok r
    rw [he, bind_ok]
  · have mass : arrayValue r + p * (q.val+c.val) = arrayValue a := by
      rw [Nat.mul_add]
      radix_omega
    apply residue_eq.mpr
    change arrayValue r % p = arrayValue a % p
    rw [← mass, Nat.add_mul_mod_self_left]

theorem rust_carry_reduce_spec (limbs : CarryDigits .U128)
    (h : ∀ i < 8, limbs[i]!.val < 3*2^109) :
    ∃ r, FieldElement.carry_reduce limbs = ok r ∧ ValidRust r ∧
      toField r = residue (arrayValue limbs) := by
  obtain ⟨t,c,he,ht,hc,mass⟩ := carry_scan_wide limbs h
  let a : FieldElement := Array.make 8#usize
    [UScalar.cast .U64 t[0]!, UScalar.cast .U64 t[1]!, UScalar.cast .U64 t[2]!,
     UScalar.cast .U64 t[3]!, UScalar.cast .U64 t[4]!, UScalar.cast .U64 t[5]!,
     UScalar.cast .U64 t[6]!, UScalar.cast .U64 t[7]!]
  have read (i : Nat) (hi : i < 8) : a[i]!.val = t[i]!.val := by
    have cast (j : Nat) (hj : j < 8) : (UScalar.cast .U64 t[j]!).val = t[j]!.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ ((ht j hj).trans (by decide))
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      mir_simp [a] <;> apply cast <;> decide
  let q := UScalar.cast .U64 c
  have q_val : q.val = c.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (hc.trans (by decide))
  let folded := foldCarry a q
  have aq (i : Nat) (hi : i < 8) : a[i]!.val + q.val < 2^60 := by
    rw [read i hi, q_val]
    have := ht i hi
    radix_omega
  have fold_add (i : Nat) (hi : i < 8) : a[i]!.val + q.val < 2^64 :=
    (aq i hi).trans (by decide)
  have fold_bound (i : Nat) (hi : i < 8) : folded[i]!.val < 2^60 := by
    rw [foldCarry_read _ _ _ hi fold_add]
    split
    · exact aq i hi
    · exact (Nat.le_add_right ..).trans_lt (aq i hi)
  obtain ⟨r,hr,hv,rel⟩ := rust_carry_reduce_u64_spec folded fold_bound
  refine ⟨r, ?_, hv, rel.trans (residue_eq.mpr ?_)⟩
  · simp (disch := decide) only [FieldElement.carry_reduce, he, index_ok, update_ok, bind_ok, lift,
      ↓Array.getElem!_Nat_set_ne]
    exact hr
  · have val : arrayValue a = arrayValue t := by
      simp (disch := decide) only [arrayValue, radixValue, read]
    have folded_mass : arrayValue folded + p * c.val = arrayValue limbs := by
      rw [foldCarry_value _ _ fold_add, val, q_val]
      radix_omega
    rw [← folded_mass, Nat.add_mul_mod_self_left]

/-! ### Addition, subtraction, and multiplication by a word -/

theorem rust_add_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.add a b = ok r ∧ ValidRust r ∧ toField r = toField a + toField b := by
  valid_bounds ha
  valid_bounds hb
  obtain ⟨s, hs, hv, he⟩ : ∃ s,
      FieldElement.add_loop a b (Array.repeat 8#usize 0#u64) 0#usize = ok s ∧
      (∀ i < 8, s[i]!.val < 2^60) ∧ arrayValue s = toNatRust a + toNatRust b := by
    refine ⟨_, by unfold FieldElement.add_loop; run_steps 8 FieldElement.add_loop.body, ?_, ?_⟩
    · simp only [eight_bounds]
      mir_simp [B]
      omega
    · mir_simp [arrayValue, radixValue, toNatRust]
      ring
  obtain ⟨r, hr, huv, rel⟩ := rust_carry_reduce_u64_spec s hv
  refine ⟨r, ?_, huv, by rw [rel, he, res_add]; rfl⟩
  simp only [FieldElement.add, hs, bind_ok, hr]

private def subBias (i : Nat) : Nat := if i = 4 then 2*B-4 else 2*B-2

private theorem subBias_range (i : Nat) : B ≤ subBias i ∧ subBias i < 2*B := by
  unfold subBias
  split <;> decide

private theorem radixValue_add (f g : Nat → Nat) :
    radixValue (fun i => f i + g i) = radixValue f + radixValue g := by
  unfold radixValue
  radix_omega

private theorem sub_value (a b : FieldElement) (hb : ValidRust b) :
    radixValue (fun i => a[i]!.val + subBias i - b[i]!.val) + toNatRust b =
      toNatRust a + 2*p := by
  have digit (i : Nat) (hi : i < 8) :
      a[i]!.val + subBias i - b[i]!.val + b[i]!.val = a[i]!.val + subBias i :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt (hb i hi))
      (Nat.le_trans (subBias_range i).1 (Nat.le_add_left ..)))
  unfold toNatRust arrayValue
  calc
    _ = radixValue (fun i => a[i]!.val + subBias i - b[i]!.val + b[i]!.val) :=
      (radixValue_add (fun i => a[i]!.val + subBias i - b[i]!.val) (fun i => b[i]!.val)).symm
    _ = radixValue (fun i => a[i]!.val + subBias i) := by
      simp (disch := decide) only [radixValue, digit]
    _ = _ := by
      rw [radixValue_add (fun i => a[i]!.val) subBias]
      rw [show radixValue subBias = 2*p by decide]

private def subWord (a b : FieldElement) (i : Nat) : U64 :=
  UScalar.mk (BitVec.ofNat 64 (a[i]!.val + subBias i - b[i]!.val))

private theorem subWord_val (a b : FieldElement) (i : Nat) (ha : a[i]!.val < B) :
    (subWord a b i).val = a[i]!.val + subBias i - b[i]!.val := by
  change (a[i]!.val + subBias i - b[i]!.val) % 2^64 = _
  apply Nat.mod_eq_of_lt
  have := (subBias_range i).2
  exact (Nat.sub_le ..).trans_lt (by radix_omega)

private abbrev radixMask := 4503599627370495#u64

abbrev modulusDigits : Array U64 8#usize := Array.make 8#usize
  [radixMask, radixMask, radixMask, radixMask, 4503599627370494#u64, radixMask, radixMask, radixMask]

private theorem subBias_eq (i : Nat) (hi : i < 8) :
    2*modulusDigits[i]!.val = subBias i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem sub_loop_values (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.sub_loop a b (Array.repeat 8#usize 0#u64) 0#usize = ok r ∧
      ∀ i < 8, r[i]! = subWord a b i := by
  let initial := Array.repeat 8#usize 0#u64
  have step (out : Array U64 8#usize) (i : Usize) (hi : i.val < 8) :
      ∃ j : Usize, j.val = i.val + 1 ∧
        FieldElement.sub_loop.body a b out i =
          ok (cont (a, b, out.set i (subWord a b i.val), j)) := by
    have half := subBias_eq i.val hi
    have range := subBias_range i.val
    have av := ha i.val hi
    have bv := hb i.val hi
    have hm : modulusDigits[i.val]!.val * 2 = subBias i.val := by omega
    have hshift : modulusDigits[i.val]!.val * 2 < 2 ^ UScalarTy.U64.numBits := by
      rw [UScalarTy.U64_numBits_eq, hm]
      radix_omega
    let bias : U64 := UScalar.ofNatCore _ hshift
    have bias_val : bias.val = subBias i.val := hm
    have sh : modulusDigits[i.val]! <<< 1#i32 = ok bias :=
      shl_one_exact _ (by decide) hshift
    have hadd : a[i.val]!.val + bias.val < 2 ^ UScalarTy.U64.numBits := by
      rw [UScalarTy.U64_numBits_eq, bias_val]
      radix_omega
    have hsub : b[i.val]!.val ≤ (UScalar.ofNatCore _ hadd).val := by
      rw [UScalar.ofNatCore_val_eq, bias_val]
      omega
    have equal : core.num.U64.wrapping_sub (core.num.U64.wrapping_add a[i.val]! bias)
        b[i.val]! = subWord a b i.val := by
      apply UScalar.eq_of_val_eq
      rw [subWord_val _ _ _ av]
      change (UScalar.wrapping_sub (UScalar.wrapping_add a[i.val]! bias) b[i.val]!).val = _
      rw [wrapping_add_exact _ _ hadd, wrapping_sub_exact _ _ hsub,
        UScalar.ofNatCore_val_eq, bias_val]
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide))
    have hj : i + 1#usize = ok j := next_index _ _ _
    refine ⟨j, rfl, ?_⟩
    simp only [FieldElement.sub_loop.body, show i < 8#usize from hi, ite_true, modulus_ok,
      index_ok a i hi, index_ok b i hi, index_ok modulusDigits i hi, bind_ok, sh, lift, equal]
    change (do
      let next ← out.update i (subWord a b i.val)
      let k ← i + 1#usize
      ok (cont (a, b, next, k))) = _
    rw [update_ok out i _ hi]
    change Std.bind (ok (out.set i (subWord a b i.val))) _ = _
    rw [bind_ok]
    change Std.bind (i + 1#usize) _ = _
    rw [hj, bind_ok]
  let body := fun (a', b', out, i) => FieldElement.sub_loop.body a' b' out i
  have run (out : Array U64 8#usize) (i : Usize) (hi : i.val ≤ 8)
      (prefix_eq : ∀ j < i.val, out[j]! = subWord a b j) :
      ∃ r, loop body (a, b, out, i) = ok r ∧ ∀ j < 8, r[j]! = subWord a b j := by
    generalize hf : 8 - i.val = fuel
    induction fuel generalizing out i with
    | zero =>
      refine ⟨out, loop_last ?_, fun j hj => prefix_eq j (by omega)⟩
      simp only [body, FieldElement.sub_loop.body,
        show ¬ i < 8#usize from by change ¬ i.val < 8; omega, ite_false]
    | succ fuel ih =>
      have hit : i.val < 8 := by omega
      obtain ⟨j, hj, hs⟩ := step out i hit
      obtain ⟨r, hr, read⟩ := ih (out.set i (subWord a b i.val)) j (by omega) (by
        intro k hk
        by_cases eq : i.val = k
        · rw [read_set out i (subWord a b i.val) k eq (show k < 8 from by omega), ← eq]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
          exact prefix_eq k (by omega)) (by omega)
      exact ⟨r, loop_next hs hr, read⟩
  exact run initial 0#usize (by decide) (fun _ h => (Nat.not_lt_zero _ h).elim)

private theorem subWord_bound (a b : FieldElement) (i : Nat) (ha : a[i]!.val < B) :
    (subWord a b i).val < 2^60 := by
  rw [subWord_val _ _ _ ha]
  have bias := (subBias_range i).2
  exact lt_of_le_of_lt (Nat.sub_le ..) (by radix_omega)

private theorem sub_array_value (a b : FieldElement) (s : Array U64 8#usize)
    (ha : ValidRust a) (hb : ValidRust b) (read : ∀ i < 8, s[i]! = subWord a b i) :
    arrayValue s + toNatRust b = toNatRust a + 2*p := by
  have eq : arrayValue s = radixValue (fun i => a[i]!.val + subBias i - b[i]!.val) := by
    have digit (i : Nat) (hi : i < 8) : s[i]!.val = a[i]!.val + subBias i - b[i]!.val := by
      rw [read i hi, subWord_val _ _ _ (ha i hi)]
    simp (disch := decide) only [arrayValue, radixValue, digit]
  rw [eq]
  exact sub_value a b hb

private theorem residue_sub_of_mass (out a b : Nat) (mass : out + b = a + 2*p) :
    residue out = residue a - residue b := by
  have eq : residue out + residue b = residue a := by
    rw [← res_add, mass]
    exact residue_eq.mpr (by rw [Nat.add_mul_mod_self_right])
  exact (Lean.Grind.AddCommGroup.sub_eq_iff.mpr eq.symm).symm

theorem rust_sub_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.sub a b = ok r ∧ ValidRust r ∧ toField r = toField a - toField b := by
  obtain ⟨s, hs, read⟩ := sub_loop_values a b ha hb
  have hv (i : Nat) (hi : i < 8) : s[i]!.val < 2^60 := by
    rw [read i hi]
    exact subWord_bound a b i (ha i hi)
  obtain ⟨r, hr, huv, rel⟩ := rust_carry_reduce_u64_spec s hv
  have out := residue_sub_of_mass _ _ _ (sub_array_value a b s ha hb read)
  refine ⟨r, ?_, huv, rel.trans out⟩
  simp only [FieldElement.sub, hs, bind_ok, hr]

theorem rust_mul_small_spec (a : FieldElement) (ha : ValidRust a) (k : U32) :
    ∃ r, FieldElement.mul_small a k = ok r ∧ ValidRust r ∧
      toField r = toField a * residue k.val := by
  have hk : k.val < 2^32 := k.bv.isLt
  have product_bound (i : Nat) (hi : i < 8) : a[i]!.val*k.val < 3*2^109 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (ha i hi)) (Nat.le_of_lt hk)) (by decide)
  have hp0 := product_bound 0 (by decide)
  have hp1 := product_bound 1 (by decide)
  have hp2 := product_bound 2 (by decide)
  have hp3 := product_bound 3 (by decide)
  have hp4 := product_bound 4 (by decide)
  have hp5 := product_bound 5 (by decide)
  have hp6 := product_bound 6 (by decide)
  have hp7 := product_bound 7 (by decide)
  have products := (eight_bounds (fun i => a[i]!.val*k.val) (3*2^109)).mp product_bound
  simp only [Nat.reducePow] at products
  obtain ⟨s, hs, hv, he⟩ : ∃ s,
      FieldElement.mul_small_loop a k (Array.repeat 8#usize 0#u128) 0#usize = ok s ∧
      (∀ i < 8, s[i]!.val < 3*2^109) ∧ arrayValue s = toNatRust a * k.val := by
    refine ⟨_, by unfold FieldElement.mul_small_loop; run_steps 8 FieldElement.mul_small_loop.body, ?_, ?_⟩
    · simp only [eight_bounds]
      mir_simp [B]
      exact products
    · mir_simp [arrayValue, radixValue, toNatRust]
      ring
  obtain ⟨r, hr, huv, rel⟩ := rust_carry_reduce_spec s hv
  refine ⟨r, ?_, huv, by rw [rel, he, res_mul]; rfl⟩
  simp only [FieldElement.mul_small, hs, bind_ok, hr]

private theorem zeroize_elements {n : Nat} (xs : Aeneas.Data.ListN.ListN U64 n) :
    ∃ ys, zeroize.Zeroize.arrayElements (solidus416.zeroize.Zeroize.Blanket solidus416.U64.Insts.ZeroizeDefaultIsZeroes)
      xs = ok ys ∧ ys.toList = List.replicate n 0#u64 := by
  induction xs with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, he, hv⟩ := ih
    refine ⟨.cons 0#u64 ys, ?_, ?_⟩
    · simp only [zeroize.Zeroize.arrayElements, zeroize.Zeroize.Blanket.zeroize, he, bind_ok]
      rfl
    · simp only [Aeneas.Data.ListN.ListN.toList, hv, List.replicate_succ]

theorem zeroize_u64_array {n : Usize} (a : Array U64 n) :
    _root_.Array.Insts.ZeroizeZeroize.zeroize
      (solidus416.zeroize.Zeroize.Blanket solidus416.U64.Insts.ZeroizeDefaultIsZeroes) a =
      ok (Array.repeat n 0#u64) := by
  obtain ⟨ys, e, h⟩ := zeroize_elements a.list
  have eq : (⟨ys⟩ : Array U64 n) = Array.repeat n 0#u64 := by
    apply Aeneas.Std.Array.ext
    rw [Array.repeat_val]
    exact h
  simp only [_root_.Array.Insts.ZeroizeZeroize.zeroize, e, bind_ok, eq]

theorem rust_zeroize_spec (a : FieldElement) :
    FieldElement.Insts.ZeroizeZeroize.zeroize a = ok FieldElement.ZERO := by
  simp only [FieldElement.Insts.ZeroizeZeroize.zeroize, zeroize_u64_array, bind_ok, FieldElement.ZERO]

theorem rust_zero_valid : ValidRust FieldElement.ZERO := by
  intro i hi
  simpa only [FieldElement.ZERO, read_repeat (n := 8#usize) _ i hi] using (show (0#u64).val < B by decide)

theorem rust_zero_nat : toNatRust FieldElement.ZERO = 0 := by
  simp (disch := decide) only [FieldElement.ZERO, toNatRust, arrayValue, radixValue,
    read_repeat]
  rfl

theorem rust_zero_field : toField FieldElement.ZERO = 0 := by
  rw [toField, rust_zero_nat]
  rfl

theorem toNatRust_parity (a : FieldElement) : toNatRust a % 2 = a[0]!.val % 2 := by
  unfold toNatRust arrayValue radixValue
  radix_omega

theorem rust_neg_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.neg a = ok r ∧ ValidRust r ∧ toField r = -toField a := by
  obtain ⟨r, hr, hv, he⟩ := rust_sub_spec FieldElement.ZERO a rust_zero_valid ha
  exact ⟨r, hr, hv, by
    rw [he, rust_zero_field, Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommMonoid.zero_add]⟩

/-! ### Trial subtraction and canonical selection -/

/-- One radix subtraction. The high bit of the wrapped difference is its borrow. -/
private theorem subtract_digit (x m b : U64) (hx : x.val < B) (hm : m.val < B) (hb : b.val ≤ 1) :
    ∃ s w d c : U64, core.num.U64.wrapping_add m b = s ∧ core.num.U64.wrapping_sub x s = w ∧
      w >>> 63#i32 = ok c ∧ w &&& radixMask = d ∧
      d.val < B ∧ c.val ≤ 1 ∧ d.val + m.val + b.val = x.val + B*c.val := by
  have bound : m.val + b.val < 2^64 := by unfold B at hm; omega
  let s := UScalar.ofNatCore (ty := .U64) (m.val+b.val) bound
  let w := core.num.U64.wrapping_sub x s
  let c : U64 := ⟨w.bv >>> (63 : Nat)⟩
  refine ⟨s,w,_,c,wrapping_add_exact m b _,rfl,?_,rfl,?_⟩
  · rfl
  have hs : s.val = m.val+b.val := rfl
  have hw : w.val = (x.val + (2^64 - s.val)) % 2^64 :=
    by simpa only [w, UScalar.size_def, UScalarTy.U64_numBits_eq] using core.num.U64.wrapping_sub_val_eq x s
  have hc : c.val = w.val / 2^63 := shifted_val w 63
  rw [low_digit]
  simp only [B, Nat.reducePow] at *
  by_cases h : x.val < m.val+b.val <;> omega

theorem subtract_iteration (a : FieldElement) (out : Array U64 8#usize) (i j : Usize)
    (b : U64) (hi : i.val < 8) (hn : i + 1#usize = ok j)
    (hx : a[i.val]!.val < B) (hm : modulusDigits[i.val]!.val < B) (hb : b.val ≤ 1) :
    ∃ d c : U64, FieldElement.subtract_modulus_loop.body a b out i = ok (cont (a,c,out.set i d,j)) ∧
      d.val < B ∧ c.val ≤ 1 ∧ d.val + modulusDigits[i.val]!.val + b.val = a[i.val]!.val + B*c.val := by
  obtain ⟨s,w,d,c,es,ew,ec,ed,hs⟩ := subtract_digit _ _ _ hx hm hb
  refine ⟨d,c,?_,hs⟩
  have ilt : i < 8#usize := hi
  have hm' : MODULUS = ok modulusDigits := modulus_ok
  simp only [FieldElement.subtract_modulus_loop.body, ilt, ite_true, hm', index_ok a i hi, index_ok modulusDigits i hi,
    bind_ok, es, ew, lift, ec, mask_ok, ed, update_ok out i d hi, hn]

private def fieldPrefix (a : FieldElement) : Nat → Nat
  | 0 => 0
  | i+1 => fieldPrefix a i + B^i*a[i]!.val

private theorem fieldPrefix_eq (a : FieldElement) : fieldPrefix a 8 = toNatRust a := by
  simp only [fieldPrefix, toNatRust, arrayValue, radixValue]
  ring

private theorem fieldPrefix_congr {a b : FieldElement} {i : Nat}
    (h : ∀ j < i, a[j]! = b[j]!) : fieldPrefix a i = fieldPrefix b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fieldPrefix, fieldPrefix, ih (fun j hj => h j (by omega)), h i (by omega)]

theorem subtract_modulus_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ d c, FieldElement.subtract_modulus a = ok (d, c) ∧ ValidRust d ∧
      (c = 1#u8 ↔ toNatRust a < p) ∧ (c = 0#u8 ∨ c = 1#u8) ∧
      toNatRust d + p = toNatRust a + B^8*c.val := by
  have hm (i : Nat) (hi : i < 8) : modulusDigits[i]!.val < B := by
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have run : FieldElement.subtract_modulus_loop a 0#u64 (Array.repeat 8#usize 0#u64)
      0#usize ⦃ r => r.1.val ≤ 1 ∧ ValidRust r.2 ∧
        fieldPrefix r.2 8 + fieldPrefix modulusDigits 8 = fieldPrefix a 8 + B^8*r.1.val ⦄ := by
    unfold FieldElement.subtract_modulus_loop
    apply loop.spec_decr_nat (fun (_,_,_,i) => 8-i.val)
      (fun (x,c,out,i) => x = a ∧ i.val ≤ 8 ∧ c.val ≤ 1 ∧
        (∀ j < i.val, out[j]!.val < B) ∧
        fieldPrefix out i.val + fieldPrefix modulusDigits i.val =
          fieldPrefix a i.val + B^i.val*c.val)
    · rintro ⟨x,c,out,i⟩ ⟨ex,hi,hc,hv,mass⟩
      subst x
      by_cases il : i.val < 8
      · let next := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide))
        have en : i + 1#usize = ok next := next_index _ _ _
        obtain ⟨d,c',es,hd,hc',eq⟩ := subtract_iteration a out i next c il en (ha i.val il)
          (hm i.val il) hc
        change spec (FieldElement.subtract_modulus_loop.body a c out i) _
        rw [es, spec_ok]
        have dh : (out.set i d)[i.val]! = d := read_set out i d i.val rfl il
        refine ⟨⟨rfl, by change i.val+1 ≤ 8; omega, hc', ?_, ?_⟩,
          by change 8-(i.val+1) < 8-i.val; omega⟩
        · intro j hj
          change j < i.val+1 at hj
          by_cases same : i.val = j
          · subst j
            rw [dh]
            exact hd
          · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
            exact hv j (by omega)
        · change fieldPrefix (out.set i d) (i.val+1) + fieldPrefix modulusDigits (i.val+1) =
            fieldPrefix a (i.val+1) + B^(i.val+1)*c'.val
          rw [fieldPrefix, fieldPrefix, fieldPrefix, dh, Nat.pow_succ]
          rw [fieldPrefix_congr (a := out.set i d) (b := out)
            (fun j hj => Array.getElem!_Nat_set_ne _ _ _ _ (by omega))]
          have e := congrArg (fun v => B^i.val*v) eq
          simp only [Nat.mul_add, ← Nat.mul_assoc] at e
          clear * - e mass
          omega
      · have ei : i.val = 8 := by omega
        simp only [FieldElement.subtract_modulus_loop.body, show ¬ i < 8#usize from il,
          ite_false, spec_ok]
        exact ⟨hc, by simpa only [ValidRust, ei] using hv, by simpa only [ei] using mass⟩
    · exact ⟨rfl, by decide, by decide, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
  have result : ∃ r, FieldElement.subtract_modulus_loop a 0#u64 (Array.repeat 8#usize 0#u64)
      0#usize = ok r ∧ r.1.val ≤ 1 ∧ ValidRust r.2 ∧
      fieldPrefix r.2 8 + fieldPrefix modulusDigits 8 = fieldPrefix a 8 + B^8*r.1.val := by
    cases e : FieldElement.subtract_modulus_loop a 0#u64 (Array.repeat 8#usize 0#u64) 0#usize <;>
      simp_all
  obtain ⟨⟨borrow,d⟩, e, hb, hd, mass⟩ := result
  change borrow.val ≤ 1 at hb
  change ValidRust d at hd
  change fieldPrefix d 8 + fieldPrefix modulusDigits 8 = fieldPrefix a 8 + B^8*borrow.val at mass
  rw [fieldPrefix_eq, fieldPrefix_eq, fieldPrefix_eq, show toNatRust modulusDigits = p by decide] at mass
  let c := UScalar.cast .U8 borrow
  have cv : c.val = borrow.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (Nat.lt_of_le_of_lt hb (by decide))
  have hbit : c = 0#u8 ∨ c = 1#u8 :=
    (show c.val = 0 ∨ c.val = 1 from by omega).imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq
  refine ⟨d,c,?_,hd,?_,hbit,by rw [cv]; exact mass⟩
  · simp only [FieldElement.subtract_modulus, e, bind_ok, lift,
      subtle.Choice.Insts.CoreConvertFromU8.from]
    rfl
  · have eq : c = 1#u8 ↔ borrow.val = 1 :=
      ⟨fun h => cv.symm.trans (congrArg UScalar.val h), fun h => UScalar.eq_of_val_eq (cv.trans h)⟩
    rw [eq]
    have hda := valid_value_lt hd
    have haa := valid_value_lt ha
    clear * - hb mass hda haa
    radix_omega

theorem rust_canonical_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.canonical a = ok r ∧ ValidRust r ∧ toNatRust r < p ∧
      toNatRust r = toNatRust a % p := by
  obtain ⟨d, c, ed, hd, hc, hbit, hm⟩ := subtract_modulus_spec a ha
  obtain ⟨r, er, hr, e0, e1⟩ := rust_conditional_select_spec d a c hd ha
  have bound := valid_value_lt ha
  refine ⟨r, by simp only [FieldElement.canonical, ed, bind_ok]; exact er, hr, ?_⟩
  rcases hbit with z | o
  · rw [e0 z]
    have cv : c.val = 0 := congrArg UScalar.val z
    rw [cv, Nat.mul_zero, Nat.add_zero] at hm
    have hlt : toNatRust d < p := by radix_omega
    exact ⟨hlt, by rw [← hm, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]⟩
  · rw [e1 o]
    exact ⟨hc.mp o, (Nat.mod_eq_of_lt (hc.mp o)).symm⟩

/-- The radix interpretation is injective on arrays of valid digits. -/
theorem canonical_digits {a b : FieldElement} (ha : ValidRust a) (hb : ValidRust b)
    (h : toNatRust a = toNatRust b) : a = b := by
  have peel {x y u v : Nat} (hx : x < B) (hy : y < B)
      (e : x + B*u = y + B*v) : x = y ∧ u = v := by
    have lo := congrArg (· % B) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at lo
    exact ⟨lo, by unfold B at e; omega⟩
  unfold toNatRust arrayValue radixValue at h
  obtain ⟨h0,h⟩ := peel (ha 0 (by decide)) (hb 0 (by decide)) h
  obtain ⟨h1,h⟩ := peel (ha 1 (by decide)) (hb 1 (by decide)) h
  obtain ⟨h2,h⟩ := peel (ha 2 (by decide)) (hb 2 (by decide)) h
  obtain ⟨h3,h⟩ := peel (ha 3 (by decide)) (hb 3 (by decide)) h
  obtain ⟨h4,h⟩ := peel (ha 4 (by decide)) (hb 4 (by decide)) h
  obtain ⟨h5,h⟩ := peel (ha 5 (by decide)) (hb 5 (by decide)) h
  obtain ⟨h6,h⟩ := peel (ha 6 (by decide)) (hb 6 (by decide)) h
  have h7 : a[7]!.val = b[7]!.val := h
  apply array_ext_of_reads
  intro i hi
  change i < 8 at hi
  apply UScalar.eq_of_val_eq
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### Canonical little-endian encoding -/


/-! ### Little-endian wire arrays -/

/-- Interpret the first `n` digits of a little-endian sequence. -/
def leDigits (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, digit => digit 0 + base * leDigits base n (fun i => digit (i+1))

theorem leDigits_congr (base n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    leDigits base n f = leDigits base n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [leDigits, leDigits, h 0 (by omega), ih (fun i hi => h (i+1) (by omega))]

theorem leDigits_append (base m n : Nat) (f : Nat → Nat) :
    leDigits base (m+n) f =
      leDigits base m f + base^m * leDigits base n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [leDigits]
  | succ m ih =>
    rw [Nat.succ_add, leDigits, leDigits, ih, Nat.mul_add, Nat.pow_succ, Nat.add_assoc,
      Nat.mul_left_comm base, ← Nat.mul_assoc]
    rw [leDigits_congr base n (fun i _ => by rw [Nat.add_right_comm])]

theorem leDigits_lt (base n : Nat) (f : Nat → Nat) (_hb : 0 < base)
    (h : ∀ i < n, f i < base) : leDigits base n f < base^n := by
  induction n generalizing f with
  | zero => change 0 < 1; decide
  | succ n ih =>
    have h0 := h 0 (by omega)
    have ht := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    have lem := Nat.mul_le_mul_left base (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at lem
    rw [Nat.pow_succ, Nat.mul_comm (base^n) base, leDigits]
    omega

theorem leDigits_encode (base n x : Nat) (hb : 0 < base) (hx : x < base^n) :
    leDigits base n (fun j => x / base^j % base) = x := by
  induction n generalizing x with
  | zero => exact (Nat.lt_one_iff.mp hx).symm
  | succ n ih =>
    have hd : x / base < base^n := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.pow_succ] using hx)
    have shift (i : Nat) : x / base^(i+1) % base = (x / base) / base^i % base := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    simp only [leDigits, Nat.pow_zero, Nat.div_one, shift, ih _ hd, Nat.mod_add_div]

def toByteVector (bs : Array U8 52#usize) : Vector UInt8 52 :=
  Vector.ofFn fun i => ⟨bs[i.val]!.bv⟩

theorem vector_byte (bs : Array U8 52#usize) (i : Nat) (hi : i < 52) :
    (toByteVector bs)[i] = ⟨bs[i]!.bv⟩ := by simp only [toByteVector, Vector.getElem_ofFn]

/-- The integer encoded by Rust's 52-byte little-endian array. -/
def bytesToNat {n : Usize} (bs : Array U8 n) : Nat := leDigits 256 n.val fun i => bs[i]!.val

private theorem list_ofFn_leDigits (n : Nat) (f : Nat → UInt8) :
    Solidus416Math.PrimeP.leBytesList (List.ofFn (fun i : Fin n => f i.val)) =
      leDigits 256 n (fun i => (f i).toNat) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, Solidus416Math.PrimeP.leBytesList, leDigits, ← ih]
    rfl

theorem leBytes_toByteVector (bs : Array U8 52#usize) :
    Solidus416Math.PrimeP.leBytes (toByteVector bs) = bytesToNat bs := by
  simp only [Solidus416Math.PrimeP.leBytes, toByteVector, Vector.toList_ofFn, bytesToNat]
  exact list_ofFn_leDigits 52 (fun i => (⟨bs[i]!.bv⟩ : UInt8))


theorem modulus_spec : MODULUS = ok modulusDigits ∧ ValidRust modulusDigits ∧
    toNatRust modulusDigits = p := by
  refine ⟨modulus_ok, ?_, by decide⟩
  rw [ValidRust, eight_bounds]
  decide

def decodeBytes : List U8 → Nat
  | [] => 0
  | x :: xs => x.val + 256 * decodeBytes xs

theorem fromLEBytes_nat (xs : List U8) :
    (BitVec.fromLEBytes (xs.map U8.bv)).toNat = decodeBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let w := BitVec.fromLEBytes (xs.map U8.bv)
    have hw : w.toNat <<< 8 < 2 ^ (8 * (List.map U8.bv (x :: xs)).length) := by
      simp only [List.map_cons, List.length_cons, Nat.mul_succ, pow_add, Nat.shiftLeft_eq]
      exact Nat.mul_lt_mul_of_pos_right w.isLt (by decide : 0 < 2 ^ 8)
    have hx : x.val < 2 ^ 8 := x.bv.isLt
    change ((x.bv.setWidth _ ||| (w.setWidth _ <<< 8)) : BitVec
      (8 * (List.map U8.bv (x :: xs)).length)).toNat = _
    have hxw : 8 ≤ 8 * (x.bv :: List.map U8.bv xs).length := by simp
    have hww : 8 * (List.map U8.bv xs).length ≤ 8 * (x.bv :: List.map U8.bv xs).length := by
      simp
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le hxw,
      BitVec.toNat_setWidth_of_le hww, Nat.mod_eq_of_lt hw]
    change x.val ||| (w.toNat <<< 8) = _
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
    change w.toNat * 256 + x.val = x.val + 256 * decodeBytes xs
    rw [show w.toNat = decodeBytes xs from ih]
    ring


theorem decodeBytes_leDigits (xs : List U8) :
    decodeBytes xs = leDigits 256 xs.length (fun i => xs[i]!.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [decodeBytes, List.length_cons, leDigits, List.getElem!_cons_zero, ih]
    apply congrArg (fun v => x.val + 256 * v)
    exact leDigits_congr _ _ (fun i _ => rfl)

theorem from_le_bytes64_value (bs : Array U8 8#usize) :
    (core.num.U64.from_le_bytes bs).val = bytesToNat bs := by
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_nat, decodeBytes_leDigits, Array.property, bytesToNat, Array.getElem!_Nat_eq]

theorem from_le_bytes32_value (bs : Array U8 4#usize) :
    (core.num.U32.from_le_bytes bs).val = bytesToNat bs := by
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_nat, decodeBytes_leDigits, Array.property, bytesToNat, Array.getElem!_Nat_eq]

theorem to_le_bytes64_value (x : U64) :
    bytesToNat (core.num.U64.to_le_bytes x) = x.val := by
  let a := core.num.U64.to_le_bytes x
  have hmap : a.val.map U8.bv = x.bv.toLEBytes := by
    simp only [a, core.num.U64.to_le_bytes, Array.from_val, List.map_map]
    rw [show U8.bv ∘ UScalar.mk = id from rfl, List.map_id]
  rw [← from_le_bytes64_value]
  have hb := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (by decide) x.bv)
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast]
  rw [show (core.num.U64.to_le_bytes x).val.map U8.bv = x.bv.toLEBytes from hmap]
  simpa only [BitVec.toNat_cast, UScalar.val] using hb

private def sevenBytes (bs : Array U8 52#usize) (j : Nat) : U64 :=
  core.num.U64.from_le_bytes (Array.make 8#usize
    [bs[j]!, bs[j+1]!, bs[j+2]!, bs[j+3]!, bs[j+4]!, bs[j+5]!, bs[j+6]!, 0#u8])

private theorem sevenBytes_value (bs : Array U8 52#usize) (j : Nat) :
    (sevenBytes bs j).val = leDigits 256 7 (fun i => bs[j+i]!.val) := by
  rw [sevenBytes, from_le_bytes64_value]
  rfl

private abbrev nextSmall (i : Usize) (h : i.val + 1 ≤ UScalar.cMax .Usize) :=
  Usize.ofNat (i.val + 1) h

private theorem decode_pair (bs : Array U8 52#usize) (out : FieldElement)
    (i : Usize) (hi : i.val < 4) :
    ∃ lo hiWord j k next,
      j.val = 2*i.val ∧ k.val = 2*i.val+1 ∧ next.val = i.val+1 ∧
      FieldElement.from_bytes_mod_p_loop.body bs out i =
        ok (cont ((out.set j lo).set k hiWord, next)) ∧
      lo.val = (sevenBytes bs (13*i.val)).val % B ∧
      hiWord.val = (sevenBytes bs (13*i.val+6)).val / 16 := by
  let low := sevenBytes bs (13*i.val)
  let high := sevenBytes bs (13*i.val+6)
  let word : U64 := ⟨high.bv >>> (4 : Nat)⟩
  let j := Usize.ofNat (2*i.val) (Nat.le_trans (by omega : 2*i.val ≤ 8) (by decide))
  let k := nextSmall j (Nat.le_trans (by change 2*i.val+1 ≤ 8; omega) (by decide))
  let next := nextSmall i (Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide))
  refine ⟨low &&& radixMask, word, j, k, next, rfl, rfl, rfl, ?_, low_digit low, shifted_val high 4⟩
  have hshift : high >>> 4#i32 = ok word := by
    change UScalar.shiftRight_IScalar high 4#i32 = _
    rfl
  have hji : 2#usize * i = ok j := mul_index _ _ _
  have hki : j + 1#usize = ok k := next_index _ _ _
  have hni : i + 1#usize = ok next := next_index _ _ _
  let off := Usize.ofNat (13*i.val) (Nat.le_trans (by omega : 13*i.val ≤ 52) (by decide))
  have hoff : 13#usize * i = ok off := mul_index _ _ _
  let atOffset (c : Usize) (hc : c.val < 13) :=
    Usize.ofNat (13*i.val+c.val) (Nat.le_trans (by omega : 13*i.val+c.val ≤ 52) (by decide))
  have addOff (c : Usize) (hc : c.val < 13) : off + c = ok (atOffset c hc) :=
    next_index _ _ _
  have readOff (c : Usize) (hc : c.val < 13) :
      bs.index_usize (atOffset c hc) = ok bs[13*i.val+c.val]! :=
    index_ok _ _ (by change 13*i.val+c.val < 52; omega)
  have hj : j.val < 8 := by change 2*i.val < 8; omega
  have hk : k.val < 8 := by change 2*i.val+1 < 8; omega
  have ho : off.val < 52 := by change 13*i.val < 52; omega
  simp +zetaHave (disch := decide) only [FieldElement.from_bytes_mod_p_loop.body,
    show i < 4#usize from hi, ite_true, hoff, bind_ok, index_ok bs off ho,
    addOff, readOff, lift]
  change (do
    let a ← 2#usize * i
    let mask ← MASK
    let r ← out.update a (low &&& mask)
    let w ← high >>> 4#i32
    let b ← a + 1#usize
    let r' ← r.update b w
    let n ← i + 1#usize
    ok (cont (r', n))) = _
  simp only [Bind.bind, hji, bind_ok, mask_ok, update_ok out j _ hj, hshift, hki,
    update_ok (out.set j (low &&& radixMask)) k word hk, hni]

private theorem pair_value (bs : Array U8 52#usize) (i : Nat) :
    (sevenBytes bs (13*i)).val % B + B * ((sevenBytes bs (13*i+6)).val / 16) =
      leDigits 256 13 (fun k => bs[13*i+k]!.val) := by
  let f := fun k : Nat => bs[13*i+k]!.val
  let low := leDigits 256 6 f
  let high := sevenBytes bs (13*i+6)
  have hl : (sevenBytes bs (13*i)).val = low + 256^6 * f 6 := by
    rw [sevenBytes_value]
    exact leDigits_append 256 6 1 f
  have hh : high.val = leDigits 256 7 (fun k => f (6+k)) := by
    rw [sevenBytes_value]
    apply leDigits_congr
    intro k _
    simp only [f, Nat.add_assoc]
  have hsplit : leDigits 256 13 f = low + 256^6 * high.val := by
    rw [show 13 = 6+7 by decide, leDigits_append, hh]
  have hmod : (low + 256^6 * f 6) % B = low + 256^6 * (f 6 % 16) := by
    have hlo : low < 256^6 := leDigits_lt _ _ _ (by decide) (fun _ _ => UScalar.hBounds _)
    have hf := Nat.mod_lt (f 6) (by decide : 0 < 16)
    have eq : low + 256^6 * f 6 =
        (low + 256^6 * (f 6 % 16)) + B * (f 6 / 16) := by
      have h := Nat.mod_add_div (f 6) 16
      radix_omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by radix_omega)]
  have hm : high.val % 16 = f 6 % 16 := by
    rw [hh]
    change (f 6 + 256 * leDigits 256 6 (fun k => f (6+(k+1)))) % 16 = _
    rw [show (256 : Nat) = 16*16 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [hl, hmod, hsplit, ← hm]
  change low + 256^6 * (high.val % 16) + B*(high.val/16) = low + 256^6*high.val
  have h := Nat.mod_add_div high.val 16
  clear * - h
  radix_omega

private theorem wire_pair_value (a : FieldElement) (bs : Array U8 52#usize)
    (h : ∀ i < 4, a[2*i]!.val + B*a[2*i+1]!.val =
      leDigits 256 13 (fun j => bs[13*i+j]!.val)) :
    toNatRust a = bytesToNat bs := by
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  change toNatRust a = leDigits 256 (13+(13+(13+13))) (fun j => bs[j]!.val)
  rw [leDigits_append 256 13, leDigits_append 256 13, leDigits_append 256 13]
  change toNatRust a = leDigits 256 13 (fun j => bs[j]!.val) +
    256^13 * (leDigits 256 13 (fun j => bs[13+j]!.val) +
    256^13 * (leDigits 256 13 (fun j => bs[26+j]!.val) +
    256^13 * leDigits 256 13 (fun j => bs[39+j]!.val)))
  change a[0]!.val + B*a[1]!.val = leDigits 256 13 (fun j => bs[j]!.val) at e0
  change a[2]!.val + B*a[3]!.val = leDigits 256 13 (fun j => bs[13+j]!.val) at e1
  change a[4]!.val + B*a[5]!.val = leDigits 256 13 (fun j => bs[26+j]!.val) at e2
  change a[6]!.val + B*a[7]!.val = leDigits 256 13 (fun j => bs[39+j]!.val) at e3
  rw [← e0, ← e1, ← e2, ← e3]
  unfold toNatRust arrayValue radixValue
  ring

theorem rust_from_bytes_mod_p_spec (bs : Array U8 52#usize) :
    ∃ r, FieldElement.from_bytes_mod_p bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs := by
  let pair := fun i => leDigits 256 13 (fun j => bs[13*i+j]!.val)
  let body := fun (out, i) => FieldElement.from_bytes_mod_p_loop.body bs out i
  have run (out : FieldElement) (i : Usize) (hi : i.val ≤ 4)
      (valid : ∀ j < 2*i.val, out[j]!.val < B)
      (prefix_eq : ∀ j < i.val, out[2*j]!.val + B*out[2*j+1]!.val = pair j) :
      ∃ r, loop body (out, i) = ok r ∧ ValidRust r ∧
        ∀ j < 4, r[2*j]!.val + B*r[2*j+1]!.val = pair j := by
    generalize hf : 4 - i.val = fuel
    induction fuel generalizing out i with
    | zero =>
      refine ⟨out, loop_last ?_, fun j hj => valid j (by omega),
        fun j hj => prefix_eq j (by omega)⟩
      simp only [body, FieldElement.from_bytes_mod_p_loop.body,
        show ¬ i < 4#usize from by change ¬ i.val < 4; omega, ite_false]
    | succ fuel ih =>
      have il : i.val < 4 := by omega
      obtain ⟨lo, w, j, k, next, hj, hk, hn, e, lv, wv⟩ := decode_pair bs out i il
      have j8 : j.val < 8 := by omega
      have k8 : k.val < 8 := by omega
      have rlo : ((out.set j lo).set k w)[j.val]! = lo := by
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega), read_set out j lo j.val rfl j8]
      have rhi : ((out.set j lo).set k w)[k.val]! = w :=
        read_set (out.set j lo) k w k.val rfl k8
      have wlt : w.val < B := by
        rw [wv, sevenBytes_value]
        have hb := leDigits_lt 256 7 (fun t => bs[13*i.val+6+t]!.val) (by decide)
          (fun _ _ => UScalar.hBounds _)
        radix_omega
      obtain ⟨r, er, vr, eq⟩ := ih ((out.set j lo).set k w) next (by omega) (by
        intro t ht
        by_cases loIndex : j.val = t
        · rw [← loIndex, rlo, lv]; exact Nat.mod_lt _ (by decide)
        · by_cases hiIndex : k.val = t
          · rw [← hiIndex, rhi]; exact wlt
          · rw [Array.getElem!_Nat_set_ne _ _ _ _ hiIndex,
              Array.getElem!_Nat_set_ne _ _ _ _ loIndex]
            exact valid t (by omega)) (by
        intro t ht
        by_cases same : t = i.val
        · rw [same, ← hk, ← hj, rlo, rhi, lv, wv]
          exact pair_value bs i.val
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega),
            Array.getElem!_Nat_set_ne _ _ _ _ (by omega),
            Array.getElem!_Nat_set_ne _ _ _ _ (by omega),
            Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
          exact prefix_eq t (by omega)) (by omega)
      exact ⟨r, loop_next e er, vr, eq⟩
  obtain ⟨r, er, vr, eq⟩ := run (Array.repeat 8#usize 0#u64) 0#usize
    (by decide) (fun _ h => (Nat.not_lt_zero _ h).elim) (fun _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨r, ?_, vr, ?_⟩
  · simp only [FieldElement.from_bytes_mod_p, FieldElement.from_bytes_mod_p_loop]
    change Std.bind (loop body _) _ = _
    rw [er, bind_ok]
  · exact wire_pair_value r bs eq

private theorem copyBytes (body : Array U8 52#usize × Usize →
      Result (ControlFlow (Array U8 52#usize × Usize) (Array U8 52#usize)))
    (input : Array U8 8#usize) (off count : Nat) (_hfit : off + count ≤ 52)
    (step : ∀ out i, i.val < count → ∃ j w, j.val = i.val+1 ∧ w.val = off+i.val ∧
      body (out, i) = ok (cont (out.set w input[i.val]!, j)))
    (stop : ∀ out i, count ≤ i.val → body (out, i) = ok (done out))
    (out : Array U8 52#usize) :
    ∃ r, loop body (out, 0#usize) = ok r ∧
      ∀ k < 52, r[k]! = if off ≤ k ∧ k < off+count then input[k-off]! else out[k]! := by
  have run (current : Array U8 52#usize) (i : Usize) (hi : i.val ≤ count)
      (h : ∀ k < 52, current[k]! = if off ≤ k ∧ k < off+i.val then input[k-off]! else out[k]!) :
      ∃ r, loop body (current, i) = ok r ∧
        ∀ k < 52, r[k]! = if off ≤ k ∧ k < off+count then input[k-off]! else out[k]! := by
    generalize hf : count-i.val = fuel
    induction fuel generalizing current i with
    | zero =>
      have eq : i.val = count := by omega
      exact ⟨current, loop_last (stop current i (by omega)), by simpa only [eq] using h⟩
    | succ fuel ih =>
      obtain ⟨j,w,hj,hw,e⟩ := step current i (by omega)
      obtain ⟨r,er,hr⟩ := ih (current.set w input[i.val]!) j (by omega) (by
        intro k hk
        by_cases eq : w.val = k
        · have range : off ≤ k ∧ k < off+j.val := by omega
          rw [read_set current w input[i.val]! k eq hk, ite_eq_left range, show k-off = i.val by omega]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq, h k hk]
          have same : (off ≤ k ∧ k < off+i.val) ↔ (off ≤ k ∧ k < off+j.val) := by omega
          by_cases hleft : off ≤ k ∧ k < off+i.val
          · rw [ite_eq_left hleft, ite_eq_left (same.mp hleft)]
          · rw [ite_eq_right hleft, ite_eq_right (fun h => hleft (same.mpr h))]) (by omega)
      exact ⟨r, loop_next e er, hr⟩
  apply run out 0#usize (Nat.zero_le _)
  intro k _
  exact (ite_eq_right (by change ¬ (off ≤ k ∧ k < off+0); omega)).symm

private theorem write_low (out : Array U8 52#usize) (v : U64) (off : Usize)
    (hf : off.val + 13 ≤ 52) :
    ∃ r, FieldElement.to_bytes_loop0_loop0 out (core.num.U64.to_le_bytes v) off 0#usize = ok r ∧
      ∀ k < 52, r[k]! = if off.val ≤ k ∧ k < off.val+6 then
        (core.num.U64.to_le_bytes v)[k-off.val]! else out[k]! := by
  unfold FieldElement.to_bytes_loop0_loop0
  apply copyBytes _ _ _ 6 (by omega)
  · intro bs i hi
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 52) (by decide))
    let w := Usize.ofNat (off.val+i.val) (Nat.le_trans (by omega : off.val+i.val ≤ 52) (by decide))
    have hw : w.val < 52 := by change off.val+i.val < 52; omega
    refine ⟨j,w,rfl,rfl,?_⟩
    simp only [FieldElement.to_bytes_loop0_loop0.body, show i < 6#usize from hi, ite_true,
      index_ok (core.num.U64.to_le_bytes v) i (show i.val < 8 from by omega), show off+i = ok w from next_index _ _ _,
      bind_ok, update_ok bs w _ hw, show i+1#usize = ok j from next_index _ _ _]
  · intro bs i hi
    simp only [FieldElement.to_bytes_loop0_loop0.body, show ¬i < 6#usize from by change ¬i.val < 6; omega,
      ite_false]

private theorem write_high (out : Array U8 52#usize) (v : U64) (off : Usize)
    (hf : off.val + 13 ≤ 52) :
    ∃ r, FieldElement.to_bytes_loop0_loop1 out (core.num.U64.to_le_bytes v) off 0#usize = ok r ∧
      ∀ k < 52, r[k]! = if off.val+6 ≤ k ∧ k < off.val+6+7 then
        (core.num.U64.to_le_bytes v)[k-(off.val+6)]! else out[k]! := by
  unfold FieldElement.to_bytes_loop0_loop1
  apply copyBytes _ _ _ 7 (by omega)
  · intro bs i hi
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 52) (by decide))
    let start := Usize.ofNat (off.val+6) (Nat.le_trans (by omega : off.val+6 ≤ 52) (by decide))
    let w := Usize.ofNat (start.val+i.val)
      (Nat.le_trans (by change off.val+6+i.val ≤ 52; omega) (by decide))
    have hw : w.val < 52 := by change off.val+6+i.val < 52; omega
    refine ⟨j,w,rfl,rfl,?_⟩
    simp only [FieldElement.to_bytes_loop0_loop1.body, show i < 7#usize from hi, ite_true,
      index_ok (core.num.U64.to_le_bytes v) i (show i.val < 8 from by omega), show off+6#usize = ok start from next_index _ _ _,
      bind_ok, show start+i = ok w from next_index _ _ _, update_ok bs w _ hw,
      show i+1#usize = ok j from next_index _ _ _]
  · intro bs i hi
    simp only [FieldElement.to_bytes_loop0_loop1.body, show ¬i < 7#usize from by change ¬i.val < 7; omega,
      ite_false]

private theorem toLE_prefix (w : U64) (k : Nat) (hk : k ≤ 8) :
    leDigits 256 k (fun j => (core.num.U64.to_le_bytes w)[j]!.val) = w.val % 256^k := by
  let f := fun j : Nat => (core.num.U64.to_le_bytes w)[j]!.val
  have h := leDigits_append 256 k (8-k) f
  rw [Nat.add_sub_of_le hk] at h
  have he : leDigits 256 8 f = w.val := to_le_bytes64_value w
  have b : leDigits 256 k f < 256^k :=
    leDigits_lt _ _ _ (by decide) (fun j _ => (core.num.U64.to_le_bytes w)[j]!.bv.isLt)
  rw [← he, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]

private theorem encode_pair (a : FieldElement) (ha : ValidRust a)
    (out : Array U8 52#usize) (i : Usize) (hi : i.val < 4) :
    ∃ r j, j.val = i.val+1 ∧ FieldElement.to_bytes_loop0.body a out i = ok (cont (r,j)) ∧
      (∀ k < 13*i.val, r[k]! = out[k]!) ∧
      leDigits 256 13 (fun k => r[13*i.val+k]!.val) =
        a[2*i.val]!.val + B*a[2*i.val+1]!.val := by
  let loIdx := Usize.ofNat (2*i.val) (Nat.le_trans (by omega : 2*i.val ≤ 8) (by decide))
  let hiIdx := Usize.ofNat (loIdx.val+1) (Nat.le_trans (by change 2*i.val+1 ≤ 8; omega) (by decide))
  let off := Usize.ofNat (13*i.val) (Nat.le_trans (by omega : 13*i.val ≤ 52) (by decide))
  let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 4) (by decide))
  have h0 : loIdx.val < 8 := by change 2*i.val < 8; omega
  have h1 : hiIdx.val < 8 := by change 2*i.val+1 < 8; omega
  let low := a[loIdx.val]!
  let high := a[hiIdx.val]!
  let u : U64 := ⟨low.bv >>> (48 : Nat)⟩
  let v : U64 := ⟨high.bv <<< (4 : Nat)⟩
  have el : low >>> 48#i32 = ok u := by rfl
  have eh : high <<< 4#i32 = ok v := by rfl
  let pack := u ||| v
  have hf : off.val + 13 ≤ 52 := by change 13*i.val+13 ≤ 52; omega
  obtain ⟨mid, em, hm⟩ := write_low out low off hf
  obtain ⟨r, er, hr⟩ := write_high mid pack off hf
  refine ⟨r,j,rfl,?_,?_,?_⟩
  · simp +zetaHave only [FieldElement.to_bytes_loop0.body, show i < 4#usize from hi,
      ite_true, bind_ok, lift,
      show 2#usize*i = ok loIdx from mul_index _ _ _, index_ok a loIdx h0,
      show loIdx+1#usize = ok hiIdx from next_index _ _ _, index_ok a hiIdx h1,
      show 13#usize*i = ok off from mul_index _ _ _,
      show i+1#usize = ok j from next_index _ _ _]
    change (do
      let l ← low >>> 48#i32
      let h ← high <<< 4#i32
      let bs ← FieldElement.to_bytes_loop0_loop0 out (core.num.U64.to_le_bytes low) off 0#usize
      let result ← FieldElement.to_bytes_loop0_loop1 bs (core.num.U64.to_le_bytes (l ||| h)) off 0#usize
      ok (cont (result,j))) = _
    simp only [Bind.bind, el, eh, bind_ok, em, er, show u ||| v = pack from rfl]
  · intro k hk
    rw [hr k (by omega), ite_eq_right (by change ¬ (13*i.val+6 ≤ k ∧ _); omega),
      hm k (by omega), ite_eq_right (by change ¬ (13*i.val ≤ k ∧ _); omega)]
  · let f := fun k : Nat => r[13*i.val+k]!.val
    change leDigits 256 (6+7) f = low.val + B*high.val
    rw [leDigits_append]
    have hlow : leDigits 256 6 f = low.val % 256^6 := by
      rw [leDigits_congr 256 6 (g := fun k => (core.num.U64.to_le_bytes low)[k]!.val) (by
        intro k hk
        change r[off.val+k]!.val = _
        rw [hr _ (by omega), ite_eq_right (by omega), hm _ (by omega),
          ite_eq_left (by omega), show off.val+k-off.val = k by omega])]
      exact toLE_prefix low 6 (by decide)
    have hhigh : leDigits 256 7 (fun k => f (6+k)) = pack.val % 256^7 := by
      rw [leDigits_congr 256 7 (g := fun k => (core.num.U64.to_le_bytes pack)[k]!.val) (by
        intro k hk
        change r[off.val+(6+k)]!.val = _
        rw [hr _ (by omega), ite_eq_left (by omega), show off.val+(6+k)-(off.val+6) = k by omega])]
      exact toLE_prefix pack 7 (by decide)
    have hv0 : low.val < B := ha _ h0
    have hv1 : high.val < B := ha _ h1
    have vu : u.val = low.val / 256^6 := shifted_val low 48
    have vv : v.val = high.val * 16 := by
      change (high.bv <<< (4 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by change high.val*16 < 2^64; radix_omega)
    have u4 : u.val < 2^4 := by rw [vu]; radix_omega
    have packv : pack.val = high.val * 16 + low.val / 256^6 := by
      change (u ||| v).val = _
      rw [UScalar.val_or, Nat.or_comm, vv, Nat.mul_comm high.val,
        ← Nat.two_pow_add_eq_or_of_lt u4, vu]
    have hb : pack.val < 256^7 := by
      rw [packv]
      clear * - hv0 hv1
      radix_omega
    rw [hlow, hhigh, Nat.mod_eq_of_lt hb, packv]
    have e := Nat.mod_add_div low.val (256^6)
    clear * - e
    radix_omega

theorem rust_to_bytes_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ bs, FieldElement.to_bytes a = ok bs ∧ bytesToNat bs = (toField a).val := by
  obtain ⟨c, ec, hc, _, cv⟩ := rust_canonical_spec a ha
  let body := fun (out, i) => FieldElement.to_bytes_loop0.body c out i
  let P := fun (out : Array U8 52#usize) (i : Nat) => ∀ k < i,
    c[2*k]!.val + B*c[2*k+1]!.val = leDigits 256 13 (fun j => out[13*k+j]!.val)
  have run (out : Array U8 52#usize) (i : Usize) (hi : i.val ≤ 4) (hp : P out i.val) :
      ∃ r, loop body (out,i) = ok r ∧ P r 4 := by
    generalize hf : 4-i.val = fuel
    induction fuel generalizing out i with
    | zero =>
      have eq : i.val = 4 := by omega
      refine ⟨out, loop_last ?_, eq ▸ hp⟩
      simp only [body, FieldElement.to_bytes_loop0.body,
        show ¬ i < 4#usize from by change ¬ i.val < 4; omega, ite_false]
    | succ fuel ih =>
      obtain ⟨r,j,hj,e,unchanged,he⟩ := encode_pair c hc out i (by omega)
      have hr : P r j.val := by
        intro k hk
        by_cases eq : k = i.val
        · simpa only [eq] using he.symm
        · rw [hp k (by omega)]
          apply leDigits_congr
          intro b hb
          rw [unchanged _ (by omega)]
      obtain ⟨bs, eb, ep⟩ := ih r j (by omega) hr (by omega)
      exact ⟨bs, loop_next e eb, ep⟩
  obtain ⟨bs, eb, ep⟩ := run (Array.repeat 52#usize 0#u8) 0#usize (by decide)
    (fun k h => (Nat.not_lt_zero k h).elim)
  refine ⟨bs, ?_, (wire_pair_value c bs ep).symm.trans cv⟩
  simp only [FieldElement.to_bytes, ec, bind_ok]
  exact eb

theorem rust_minus_one_spec : ∃ r, FieldElement.MINUS_ONE = ok r ∧
    ValidRust r ∧ toNatRust r = p - 1 ∧ toField r = -1 := by
  let r : FieldElement := Array.make 8#usize
    [4503599627370494#u64, radixMask, radixMask, radixMask,
      4503599627370494#u64, radixMask, radixMask, radixMask]
  refine ⟨r, ?_, ?_, by decide, by decide⟩
  · unfold FieldElement.MINUS_ONE
    have e : 4503599627370495#u64 - 1#u64 = ok 4503599627370494#u64 :=
      sub_ok _ _ (by decide)
    rw [mask_ok, bind_ok, e, bind_ok, bind_ok]
  · rw [ValidRust, eight_bounds]
    decide

theorem rust_double_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.double a = ok r ∧ ValidRust r ∧ toField r = toField a + toField a :=
  rust_add_spec a a ha ha

private abbrev Quad := Array U64 4#usize
private abbrev Seven := Array U128 7#usize

private def convolution (a b : Quad) (i : Fin 7) : Nat :=
  match i.val with
  | 0 => a[0]!.val*b[0]!.val
  | 1 => a[0]!.val*b[1]!.val + a[1]!.val*b[0]!.val
  | 2 => a[0]!.val*b[2]!.val + a[1]!.val*b[1]!.val + a[2]!.val*b[0]!.val
  | 3 => a[0]!.val*b[3]!.val + a[1]!.val*b[2]!.val + a[2]!.val*b[1]!.val + a[3]!.val*b[0]!.val
  | 4 => a[1]!.val*b[3]!.val + a[2]!.val*b[2]!.val + a[3]!.val*b[1]!.val
  | 5 => a[2]!.val*b[3]!.val + a[3]!.val*b[2]!.val
  | _ => a[3]!.val*b[3]!.val

private def eval4 (a : Quad) : Nat :=
  a[0]!.val + B * (a[1]!.val + B * (a[2]!.val + B * a[3]!.val))

private def eval7 (c : Fin 7 → Nat) : Nat :=
  c ⟨0, by decide⟩ + B * (c ⟨1, by decide⟩ + B * (c ⟨2, by decide⟩ + B *
    (c ⟨3, by decide⟩ + B * (c ⟨4, by decide⟩ + B * (c ⟨5, by decide⟩ + B * c ⟨6, by decide⟩)))))

private theorem convolution_value (a b : Quad) :
    eval7 (convolution a b) = eval4 a * eval4 b := by
  simp only [eval7, convolution, eval4]
  ring

private abbrev read7 (a : Seven) (i : Fin 7) : Nat := a[i.val]!.val

private def quadBound (a : Quad) : Prop := ∀ i : Fin 4, a[i.val]!.val < 2*B

def quadAt {N : Usize} (a : Array U64 N) (off : Usize) : Quad :=
  Array.make 4#usize [a[off.val]!, a[off.val+1]!, a[off.val+2]!, a[off.val+3]!]

private theorem quadAt_read {N : Usize} (a : Array U64 N) (off : Usize) (i : Fin 4) :
    (quadAt a off)[i.val]! = a[off.val + i.val]! := by
  fin_cases i <;> mir_simp [quadAt, Nat.add_zero]

private theorem wrapped_product (a b : U64) (hb : a.val * b.val ≤ 2^106) :
    UScalar.wrapping_mul (core.convert.num.FromU128U64.from a) (core.convert.num.FromU128U64.from b) =
      UScalar.ofNatCore (a.val * b.val) (hb.trans_lt (by decide)) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
    core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
    UScalar.size_def, UScalarTy.U128_numBits_eq]
  exact Nat.mod_eq_of_lt (hb.trans_lt (by decide))

private def columnTerm (a b : Quad) (i j k : Nat) : Nat :=
  if i+j = k then a[i]!.val * b[j]!.val else 0

private def partialProduct (a b : Quad) (i j k : Nat) : Nat :=
  (∑ x ∈ Finset.range i, ∑ y ∈ Finset.range 4, columnTerm a b x y k) +
    ∑ y ∈ Finset.range j, columnTerm a b i y k

private theorem columnTerm_bound (a b : Quad) (ha : quadBound a) (hb : quadBound b)
    (i j k : Nat) (hi : i < 4) (hj : j < 4) :
    columnTerm a b i j k ≤ 2^106 := by
  unfold columnTerm
  split
  · show _ ≤ (2*B)*(2*B)
    exact Nat.mul_le_mul (Nat.le_of_lt (ha ⟨i,hi⟩)) (Nat.le_of_lt (hb ⟨j,hj⟩))
  · exact Nat.zero_le _

private theorem partialProduct_bound (a b : Quad) (ha : quadBound a) (hb : quadBound b)
    (i j k : Nat) (hi : i ≤ 4) (hj : j ≤ 4) (hij : j = 0 ∨ i < 4) :
    partialProduct a b i j k ≤ 20 * 2^106 := by
  have row (x m : Nat) (hx : x < 4) (hm : m ≤ 4) :
      (∑ y ∈ Finset.range m, columnTerm a b x y k) ≤ m * 2^106 := by
    calc
      _ ≤ ∑ _y ∈ Finset.range m, (2^106 : Nat) :=
        Finset.sum_le_sum (fun y hy =>
          columnTerm_bound a b ha hb x y k hx ((Finset.mem_range.mp hy).trans_le hm))
      _ = _ := by simp
  have before : (∑ x ∈ Finset.range i, ∑ y ∈ Finset.range 4, columnTerm a b x y k) ≤ i * 4 * 2^106 := by
    calc
      _ ≤ ∑ _x ∈ Finset.range i, (4 * 2^106 : Nat) :=
        Finset.sum_le_sum (fun x hx => row x 4 ((Finset.mem_range.mp hx).trans_le hi) (by decide))
      _ = _ := by simp [Nat.mul_assoc]
  have current : (∑ y ∈ Finset.range j, columnTerm a b i y k) ≤ j * 2^106 := by
    rcases hij with rfl | hit
    · simp
    · exact row i j hit hj
  unfold partialProduct
  omega

private theorem partialProduct_next_row (a b : Quad) (i k : Nat) :
    partialProduct a b i 4 k = partialProduct a b (i+1) 0 k := by
  simp only [partialProduct, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.add_zero]

private theorem partialProduct_next_col (a b : Quad) (i j k : Nat) :
    partialProduct a b i (j+1) k = partialProduct a b i j k + columnTerm a b i j k := by
  simp only [partialProduct, Finset.sum_range_succ, Nat.add_assoc]

private theorem partialProduct_done (a b : Quad) (k : Fin 7) :
    partialProduct a b 4 0 k.val = convolution a b k := by
  fin_cases k <;>
    simp [partialProduct, columnTerm, convolution, Finset.sum_range_succ, Nat.add_assoc]

private theorem result_spec_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : spec m P) : ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

private theorem mul_four_spec {N : Usize} (a b : Array U64 N) (off : Usize)
    (hoff : off.val + 4 ≤ N.val) (small : off.val ≤ 4)
    (ha : quadBound (quadAt a off)) (hb : quadBound (quadAt b off)) :
    ∃ r, FieldElement.mul_four a b off = ok r ∧ read7 r = convolution (quadAt a off) (quadAt b off) ∧
      ∀ i : Fin 7, read7 r i < 2^109 := by
  let left := quadAt a off
  let right := quadAt b off
  let P := fun (out : Seven) (i j : Nat) => ∀ k < 7, out[k]!.val = partialProduct left right i j k
  have row (out : Seven) (i : Usize) (hi : i.val < 4) (hp : P out i.val 0) :
      FieldElement.mul_four_loop0_loop0 a b off out i 0#usize ⦃ r => P r i.val 4 ⦄ := by
    unfold FieldElement.mul_four_loop0_loop0
    apply loop.spec_decr_nat (fun (_, j) => 4-j.val)
      (fun (p,j) => j.val ≤ 4 ∧ P p i.val j.val)
    · rintro ⟨p,j⟩ ⟨hj, hs⟩
      by_cases jl : j.val < 4
      · let ai := Usize.ofNat (off.val+i.val) (Nat.le_trans (by omega : off.val+i.val ≤ 8) (by decide))
        let bj := Usize.ofNat (off.val+j.val) (Nat.le_trans (by omega : off.val+j.val ≤ 8) (by decide))
        let k := Usize.ofNat (i.val+j.val) (Nat.le_trans (by omega : i.val+j.val ≤ 8) (by decide))
        let next := Usize.ofNat (j.val+1) (Nat.le_trans (by omega : j.val+1 ≤ 8) (by decide))
        have hai : ai.val < N.val := by change off.val+i.val < N.val; omega
        have hbj : bj.val < N.val := by change off.val+j.val < N.val; omega
        have hk : k.val < 7 := by change i.val+j.val < 7; omega
        have hae : left[i.val]! = a[ai.val]! := quadAt_read a off ⟨i.val,hi⟩
        have hbe : right[j.val]! = b[bj.val]! := quadAt_read b off ⟨j.val,jl⟩
        have bound := columnTerm_bound left right ha hb i.val j.val k.val hi jl
        have hterm : columnTerm left right i.val j.val k.val = a[ai.val]!.val*b[bj.val]!.val := by
          rw [columnTerm, ite_eq_left (show i.val+j.val = k.val from rfl), hae, hbe]
        rw [hterm] at bound
        let prod : U128 := UScalar.ofNatCore (a[ai.val]!.val*b[bj.val]!.val) (bound.trans_lt (by decide : 2^106 < 2^128))
        have product : core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from a[ai.val]!)
            (core.convert.num.FromU128U64.from b[bj.val]!) = prod := wrapped_product _ _ bound
        have old := partialProduct_bound left right ha hb i.val j.val k.val (by omega) (by omega) (Or.inr hi)
        have accum : p[k.val]!.val + prod.val < 2^128 := by
          have h := hs k.val hk
          change p[k.val]!.val = partialProduct left right i.val j.val k.val at h
          change p[k.val]!.val + a[ai.val]!.val*b[bj.val]!.val < _
          omega
        let word : U128 := UScalar.ofNatCore _ accum
        have hadd : core.num.U128.wrapping_add p[k.val]! prod = word := wrapping_add_exact _ _ accum
        have step : FieldElement.mul_four_loop0_loop0.body a b off i p j =
            ok (cont (p.set k word, next)) := by
          simp only [FieldElement.mul_four_loop0_loop0.body, show j < 4#usize from jl, ite_true,
            show off+i = ok ai from next_index _ _ _, show off+j = ok bj from next_index _ _ _,
            show i+j = ok k from next_index _ _ _, show j+1#usize = ok next from next_index _ _ _,
            index_ok a ai hai, index_ok b bj hbj, index_ok p k hk, lift, bind_ok, product, hadd,
            update_ok p k word hk]
        change spec (FieldElement.mul_four_loop0_loop0.body a b off i p j) _
        rw [step, spec_ok]
        refine ⟨⟨by change j.val+1 ≤ 4; omega, ?_⟩, by change 4-(j.val+1) < 4-j.val; omega⟩
        intro n hn
        change (p.set k word)[n]!.val = partialProduct left right i.val (j.val+1) n
        rw [partialProduct_next_col]
        by_cases eq : k.val = n
        · subst n
          rw [read_set p k word k.val rfl hk, hterm, ← hs k.val hk]
          rfl
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq, hs n hn, columnTerm, ite_eq_right (show i.val+j.val ≠ n from eq), Nat.add_zero]
      · have eq : j.val = 4 := by omega
        simp only [FieldElement.mul_four_loop0_loop0.body, show ¬ j < 4#usize from jl, ite_false, spec_ok]
        simpa only [eq] using hs
    · exact ⟨by decide, hp⟩
  have run : FieldElement.mul_four a b off ⦃ r => P r 4 0 ⦄ := by
    unfold FieldElement.mul_four FieldElement.mul_four_loop0
    apply loop.spec_decr_nat (fun (_, i) => 4-i.val)
      (fun (out,i) => i.val ≤ 4 ∧ P out i.val 0)
    · rintro ⟨out,i⟩ ⟨hi,hp⟩
      by_cases il : i.val < 4
      · obtain ⟨r, hr, hp'⟩ := result_spec_exists (row out i il hp)
        let next := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 4) (by decide))
        simp only [FieldElement.mul_four_loop0.body, show i < 4#usize from il, ite_true,
          hr, bind_ok, show i+1#usize = ok next from next_index _ _ _, spec_ok]
        refine ⟨⟨by change i.val+1 ≤ 4; omega, ?_⟩, by change 4-(i.val+1) < 4-i.val; omega⟩
        intro k hk
        exact (hp' k hk).trans (partialProduct_next_row left right i.val k)
      · have eq : i.val = 4 := by omega
        simp only [FieldElement.mul_four_loop0.body, show ¬ i < 4#usize from il, ite_false, spec_ok]
        simpa only [eq] using hp
    · refine ⟨by decide, ?_⟩
      intro k hk
      simp only [partialProduct, show (0#usize).val = 0 from rfl, Finset.range_zero,
        Finset.sum_empty, Nat.add_zero, read_repeat (n := 7#usize) 0#u128 k hk]
      rfl
  obtain ⟨r, hr, h⟩ := result_spec_exists run
  have eq : read7 r = convolution left right := by
    funext k
    exact (h k.val k.isLt).trans (partialProduct_done left right k)
  refine ⟨r, hr, eq, ?_⟩
  rw [eq]
  have term (i j : Nat) (hi : i < 4) (hj : j < 4) :
      left[i]!.val * right[j]!.val ≤ 2^106 :=
    show _ ≤ (2*B)*(2*B) from Nat.mul_le_mul (Nat.le_of_lt (ha ⟨i,hi⟩)) (Nat.le_of_lt (hb ⟨j,hj⟩))
  have b00 := term 0 0 (by decide) (by decide)
  have b01 := term 0 1 (by decide) (by decide)
  have b02 := term 0 2 (by decide) (by decide)
  have b03 := term 0 3 (by decide) (by decide)
  have b10 := term 1 0 (by decide) (by decide)
  have b11 := term 1 1 (by decide) (by decide)
  have b12 := term 1 2 (by decide) (by decide)
  have b13 := term 1 3 (by decide) (by decide)
  have b20 := term 2 0 (by decide) (by decide)
  have b21 := term 2 1 (by decide) (by decide)
  have b22 := term 2 2 (by decide) (by decide)
  have b23 := term 2 3 (by decide) (by decide)
  have b30 := term 3 0 (by decide) (by decide)
  have b31 := term 3 1 (by decide) (by decide)
  have b32 := term 3 2 (by decide) (by decide)
  have b33 := term 3 3 (by decide) (by decide)
  intro k
  fin_cases k <;> simp only [convolution, Nat.reducePow] <;> omega

private def doubleLimb (x : U64) : U64 := UScalar.wrapping_add x x

private theorem doubleLimb_val (x : U64) (h : x.val < 2*B) :
    (doubleLimb x).val = x.val * 2 := by
  have bound : x.val + x.val < 2^UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    radix_omega
  rw [doubleLimb, wrapping_add_exact _ _ bound, UScalar.ofNatCore_val_eq]
  omega

private theorem doubleLimb_shift (x : U64) (h : x.val < 2*B) :
    x <<< 1#i32 = ok (doubleLimb x) := by
  have bound : x.val * 2 < 2^UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    radix_omega
  rw [shl_one_exact x (by decide) bound]
  congr 1
  apply UScalar.eq_of_val_eq
  exact (doubleLimb_val x h).symm

private def squareTerm (a : Quad) (i j k : Nat) : Nat :=
  if j < i then 0
  else if i = j then columnTerm a a i j k
  else 2 * columnTerm a a i j k

private def squarePrefix (a : Quad) (i j k : Nat) : Nat :=
  (∑ x ∈ Finset.range i, ∑ y ∈ Finset.range 4, squareTerm a x y k) +
    ∑ y ∈ Finset.range j, squareTerm a i y k

private theorem squarePrefix_skip (a : Quad) (i k : Nat) :
    squarePrefix a i i k = squarePrefix a i 0 k := by
  have hz : (∑ y ∈ Finset.range i, squareTerm a i y k) = 0 :=
    Finset.sum_eq_zero (fun y hy => ite_eq_left (Finset.mem_range.mp hy))
  simp only [squarePrefix, hz, Finset.range_zero, Finset.sum_empty]

private theorem squarePrefix_bound (a : Quad) (ha : quadBound a) (i j k : Nat)
    (hi : i < 4) (hj : j < 4) : squarePrefix a i j k ≤ 20*2^107 := by
  have row (x m : Nat) (hx : x < 4) (hm : m ≤ 4) :
      (∑ y ∈ Finset.range m, squareTerm a x y k) ≤ m * 2^107 := by
    calc
      _ ≤ ∑ _y ∈ Finset.range m, (2^107 : Nat) := by
        apply Finset.sum_le_sum
        intro y hy
        have b := columnTerm_bound a a ha ha x y k hx ((Finset.mem_range.mp hy).trans_le hm)
        unfold squareTerm
        split
        · decide
        · split <;> omega
      _ = _ := by simp
  have before : (∑ x ∈ Finset.range i, ∑ y ∈ Finset.range 4, squareTerm a x y k) ≤ i*4*2^107 := by
    calc
      _ ≤ ∑ _x ∈ Finset.range i, (4*2^107 : Nat) :=
        Finset.sum_le_sum (fun x hx => row x 4 ((Finset.mem_range.mp hx).trans hi) (by decide))
      _ = _ := by simp [Nat.mul_assoc]
  have current := row i j hi (Nat.le_of_lt hj)
  unfold squarePrefix
  omega

private def SquareColumns (a : Quad) (p : Seven) (i j : Nat) : Prop :=
  ∀ k < 7, p[k]!.val = squarePrefix a i j k

private theorem square_write {a : Quad} (ha : quadBound a) (out : Seven)
    (i j : Nat) (hi : i < 4) (hj : j < 4) (hij : i ≤ j)
    (k : Usize) (hk : k.val = i+j) (prefix_eq : SquareColumns a out i j) :
    ∃ prod term word,
      core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from a[i]!)
        (core.convert.num.FromU128U64.from a[j]!) = prod ∧
      (i = j → term = prod) ∧
      (i < j → core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from (doubleLimb a[i]!))
        (core.convert.num.FromU128U64.from a[j]!) = term) ∧
      core.num.U128.wrapping_add out[k.val]! term = word ∧
      SquareColumns a (out.set k word) i (j+1) := by
  have hkn : k.val < 7 := by omega
  have hbase : a[i]!.val * a[j]!.val ≤ 2^106 :=
    show _ ≤ (2*B)*(2*B) from Nat.mul_le_mul (Nat.le_of_lt (ha ⟨i,hi⟩)) (Nat.le_of_lt (ha ⟨j,hj⟩))
  let prod : U128 := UScalar.ofNatCore (a[i]!.val * a[j]!.val) (hbase.trans_lt (by decide : 2^106 < 2^128))
  have hdouble : prod.val * 2 < 2^128 := by change a[i]!.val*a[j]!.val*2 < _; omega
  let term := if i = j then prod else UScalar.ofNatCore _ hdouble
  have ht : term.val = squareTerm a i j k.val := by
    dsimp only [term]
    rw [squareTerm, ite_eq_right (by omega : ¬ j < i), columnTerm, ite_eq_left hk.symm]
    by_cases eq : i = j
    · rw [ite_eq_left eq, ite_eq_left eq]
      rfl
    · rw [ite_eq_right eq, ite_eq_right eq]
      change _ * 2 = 2 * _
      exact Nat.mul_comm ..
  have term_bound : term.val ≤ 2^107 := by
    by_cases e : i = j
    · rw [show term = prod from ite_eq_left e]
      exact hbase.trans (by decide)
    · rw [show term = UScalar.ofNatCore _ hdouble from ite_eq_right e]
      change a[i]!.val*a[j]!.val*2 ≤ _
      omega
  have acc_bound : out[k.val]!.val + term.val < 2^128 := by
    rw [prefix_eq k.val hkn]
    have old := squarePrefix_bound a ha i j k.val hi hj
    omega
  let word : U128 := UScalar.ofNatCore _ acc_bound
  refine ⟨prod,term,word,wrapped_product _ _ hbase, fun eq => ite_eq_left eq, ?_, wrapping_add_exact _ _ acc_bound, ?_⟩
  · intro h
    rw [show term = UScalar.ofNatCore _ hdouble from ite_eq_right (Nat.ne_of_lt h)]
    apply UScalar.eq_of_val_eq
    have factor := doubleLimb_val a[i]! (ha ⟨i,hi⟩)
    have product : (core.convert.num.FromU128U64.from (doubleLimb a[i]!)).val *
        (core.convert.num.FromU128U64.from a[j]!).val = a[i]!.val * a[j]!.val * 2 := by
      rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq, factor]
      ring
    rw [core.num.U128.wrapping_mul, wrapping_mul_exact _ _
      (by rw [product, UScalarTy.U128_numBits_eq]; exact hdouble),
      UScalar.ofNatCore_val_eq, product]
    rfl
  · intro n hn
    have step : squarePrefix a i (j+1) n = squarePrefix a i j n + squareTerm a i j n := by
      simp only [squarePrefix, Finset.sum_range_succ, Nat.add_assoc]
    rw [step]
    by_cases eq : k.val = n
    · subst n
      rw [read_set out k word k.val rfl hkn, ← ht, ← prefix_eq k.val hkn]
      rfl
    · have hz : squareTerm a i j n = 0 := by
        simp only [squareTerm, columnTerm, ite_eq_right (show i+j ≠ n from hk ▸ eq), Nat.mul_zero, ite_self]
      rw [Array.getElem!_Nat_set_ne _ _ _ _ eq, prefix_eq n hn, hz, Nat.add_zero]

private theorem square_four_spec {N : Usize} (a : Array U64 N) (off : Usize)
    (hoff : off.val + 4 ≤ N.val) (small : off.val ≤ 4) (ha : quadBound (quadAt a off)) :
    ∃ r, FieldElement.square_four a off = ok r ∧ read7 r = convolution (quadAt a off) (quadAt a off) := by
  let q := quadAt a off
  have row (i : Usize) (hi : i.val < 4) (p : Seven) (j : Usize) (hj : i.val < j.val)
      (hle : j.val ≤ 4) (h : SquareColumns q p i.val j.val) :
      FieldElement.square_four_loop0_loop0 a off p i (core.convert.num.FromU128U64.from (doubleLimb q[i.val]!)) j
        ⦃ r => SquareColumns q r i.val 4 ⦄ := by
    unfold FieldElement.square_four_loop0_loop0
    apply loop.spec_decr_nat (fun (_, j) => 4-j.val)
      (fun (p,j) => j.val ≤ 4 ∧ i.val < j.val ∧ SquareColumns q p i.val j.val)
    · rintro ⟨out,x⟩ ⟨hx, hix, hp⟩
      by_cases xl : x.val < 4
      · let read := Usize.ofNat (off.val+x.val) (Nat.le_trans (by omega : off.val+x.val ≤ 8) (by decide))
        let k := Usize.ofNat (i.val+x.val) (Nat.le_trans (by omega : i.val+x.val ≤ 8) (by decide))
        let next := Usize.ofNat (x.val+1) (Nat.le_trans (by omega : x.val+1 ≤ 8) (by decide))
        obtain ⟨_,term,word,_,_,et,ew,hnext⟩ :=
          square_write ha out i.val x.val hi xl (Nat.le_of_lt hix) k rfl hp
        have hread : read.val < N.val := by change off.val+x.val < N.val; omega
        have hk : k.val < 7 := by change i.val+x.val < 7; omega
        have at_read : a[read.val]! = q[x.val]! := (quadAt_read a off ⟨x.val,xl⟩).symm
        simp only [FieldElement.square_four_loop0_loop0.body, show x < 4#usize from xl, ite_true,
          show off+x = ok read from next_index _ _ _, index_ok a read hread, at_read,
          show i+x = ok k from next_index _ _ _, index_ok out k hk, lift, bind_ok,
          show x+1#usize = ok next from next_index _ _ _]
        rw [et hix, ew, update_ok out k word hk, bind_ok, spec_ok]
        exact ⟨⟨by change x.val+1 ≤ 4; omega, by change i.val < x.val+1; omega, hnext⟩,
          by change 4-(x.val+1) < 4-x.val; omega⟩
      · have eq : x.val = 4 := by omega
        simp only [FieldElement.square_four_loop0_loop0.body, show ¬ x < 4#usize from xl, ite_false, spec_ok]
        simpa only [eq] using hp
    · exact ⟨hle,hj,h⟩
  have run : FieldElement.square_four a off ⦃ r => SquareColumns q r 4 0 ⦄ := by
    unfold FieldElement.square_four FieldElement.square_four_loop0
    apply loop.spec_decr_nat (fun (_,i) => 4-i.val)
      (fun (p,i) => i.val ≤ 4 ∧ SquareColumns q p i.val 0)
    · rintro ⟨out,i⟩ ⟨hi,hp⟩
      by_cases il : i.val < 4
      · let read := Usize.ofNat (off.val+i.val) (Nat.le_trans (by omega : off.val+i.val ≤ 8) (by decide))
        let k := Usize.ofNat (2*i.val) (Nat.le_trans (by omega : 2*i.val ≤ 8) (by decide))
        let next := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide))
        have hread : read.val < N.val := by change off.val+i.val < N.val; omega
        have hk : k.val < 7 := by change 2*i.val < 7; omega
        have ke : k.val = i.val+i.val := by change 2*i.val = _; omega
        have hh : SquareColumns q out i.val i.val := by
          intro t ht
          rw [squarePrefix_skip]
          exact hp t ht
        obtain ⟨prod,term,word,ep,et,_,ew,hs⟩ := square_write ha out i.val i.val il il (by omega) k ke hh
        have term_eq : term = prod := et rfl
        subst term
        have at_read : a[read.val]! = q[i.val]! := (quadAt_read a off ⟨i.val,il⟩).symm
        obtain ⟨r, er, hv⟩ := result_spec_exists
          (row i il (out.set k word) next (by change i.val < i.val+1; omega)
            (by change i.val+1 ≤ 4; omega) hs)
        simp only [FieldElement.square_four_loop0.body, show i < 4#usize from il, ite_true,
          show off+i = ok read from next_index _ _ _, index_ok a read hread, at_read, lift, bind_ok,
          show 2#usize*i = ok k from mul_index _ _ _, index_ok out k hk,
          doubleLimb_shift q[i.val]! (ha ⟨i.val,il⟩),
          show i+1#usize = ok next from next_index _ _ _]
        change spec (Std.bind
          (out.update k (core.num.U128.wrapping_add out[k.val]!
            (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from q[i.val]!)
              (core.convert.num.FromU128U64.from q[i.val]!))))
          (fun p => Std.bind
            (FieldElement.square_four_loop0_loop0 a off p i (core.convert.num.FromU128U64.from (doubleLimb q[i.val]!)) next)
            (fun p' => ok (cont (p',next))))) _
        rw [ep, ew, update_ok out k word hk, bind_ok, er, bind_ok, spec_ok]
        refine ⟨⟨by change i.val+1 ≤ 4; omega, ?_⟩, by change 4-(i.val+1) < 4-i.val; omega⟩
        intro t ht
        rw [hv t ht]
        simp only [squarePrefix, show next.val = i.val+1 from rfl, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      · have eq : i.val = 4 := by omega
        simp only [FieldElement.square_four_loop0.body, show ¬ i < 4#usize from il, ite_false, spec_ok]
        simpa only [eq] using hp
    · refine ⟨by decide, ?_⟩
      intro k hk
      simp only [squarePrefix, show (0#usize).val = 0 from rfl, Finset.range_zero,
        Finset.sum_empty, Nat.add_zero, read_repeat (n := 7#usize) 0#u128 k hk]
      rfl
  obtain ⟨r, er, hr⟩ := result_spec_exists run
  refine ⟨r, er, ?_⟩
  funext k
  change r[k.val]!.val = convolution q q k
  rw [hr k.val k.isLt]
  fin_cases k <;>
    simp [squarePrefix, squareTerm, columnTerm, convolution, Finset.sum_range_succ] <;> ring

theorem square_four_eq_mul_four {N : Usize} (a : Array U64 N) (off : Usize)
    (hoff : off.val + 4 ≤ N.val) (small : off.val ≤ 4) (ha : quadBound (quadAt a off)) :
    FieldElement.square_four a off = FieldElement.mul_four a a off := by
  obtain ⟨r, er, hr⟩ := square_four_spec a off hoff small ha
  obtain ⟨s, es, hs, _⟩ := mul_four_spec a a off hoff small ha ha
  rw [er, es]
  apply congrArg ok
  apply array_ext_of_reads
  intro i hi
  apply UScalar.eq_of_val_eq
  exact congrFun (hr.trans hs.symm) (⟨i,hi⟩ : Fin 7)

private def upperCross (l s : Seven) : Nat :=
  (s[4]!.val-l[4]!.val) + B*((s[5]!.val-l[5]!.val) + B*(s[6]!.val-l[6]!.val))

private theorem wrapping_add128_value (x y : U128) (h : x.val + y.val < 2^128) :
    (UScalar.wrapping_add x y).val = x.val + y.val := by
  rw [UScalar.wrapping_add_val_eq, UScalar.size_def, UScalarTy.U128_numBits_eq]
  exact Nat.mod_eq_of_lt h

private theorem low_column_value (a b s l : U128) (h : a.val+b.val < 2^128)
    (aBound : a.val < 2^109) (bBound : b.val < 2^109) (sBound : s.val < 2^109)
    (le : l.val ≤ s.val) :
    (UScalar.wrapping_add (UScalar.ofNatCore (a.val+b.val) h) (UScalar.wrapping_sub s l)).val =
      a.val+b.val+(s.val-l.val) := by
  have base : (UScalar.ofNatCore (ty := .U128) (a.val+b.val) h).val = a.val+b.val := rfl
  have delta := wrapping_sub_exact s l le
  rw [wrapping_add128_value, base, delta]
  rw [base, delta]
  have := Nat.sub_le s.val l.val
  omega

private theorem high_column_value (s l h t : U128)
    (sBound : s.val < 2^109) (hBound : h.val < 2^109) (tBound : t.val < 2^109)
    (le : l.val ≤ s.val) :
    (UScalar.wrapping_add (UScalar.wrapping_add (UScalar.wrapping_sub s l) h) t).val =
      s.val-l.val+h.val+t.val := by
  have delta := wrapping_sub_exact s l le
  have subBound := Nat.sub_le s.val l.val
  have base : (UScalar.wrapping_add (UScalar.wrapping_sub s l) h).val = s.val-l.val+h.val := by
    rw [wrapping_add128_value, delta]
    rw [delta]
    omega
  rw [wrapping_add128_value, base]
  rw [base]
  omega

local macro "normalize_columns" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | decide) only [$extra,*,
      ↓read_set, ↓Array.getElem!_Nat_set_ne, U128.wrapping_add,
      low_column_value, high_column_value, wrapping_sub_exact, UScalar.ofNatCore_val_eq,
      Nat.reduceAdd, Nat.reducePow])

private theorem assemble (l h s : Seven)
    (hl : ∀ i : Fin 7, read7 l i < 2^109) (hh : ∀ i : Fin 7, read7 h i < 2^109)
    (hs : ∀ i : Fin 7, read7 s i < 2^109)
    (hle : ∀ i : Fin 7, read7 l i ≤ read7 s i) :
    ∃ q z, FieldElement.karatsuba_reduce_loop0 l h s (Array.repeat 8#usize 0#u128) 0#usize = ok q ∧
      FieldElement.karatsuba_reduce_loop1 l h s q 0#usize = ok z ∧
      (∀ i < 8, z[i]!.val < 3*2^109) ∧
      arrayValue z + p*upperCross l s + B^4*eval7 (read7 l) =
        eval7 (read7 l) + eval7 (read7 h) + B^4*eval7 (read7 s) := by
  have l0 : l[0]!.val < 2^109 := hl 0
  have l1 : l[1]!.val < 2^109 := hl 1
  have l2 : l[2]!.val < 2^109 := hl 2
  have l3 : l[3]!.val < 2^109 := hl 3
  have l4 : l[4]!.val < 2^109 := hl 4
  have l5 : l[5]!.val < 2^109 := hl 5
  have l6 : l[6]!.val < 2^109 := hl 6
  have h0 : h[0]!.val < 2^109 := hh 0
  have h1 : h[1]!.val < 2^109 := hh 1
  have h2 : h[2]!.val < 2^109 := hh 2
  have h3 : h[3]!.val < 2^109 := hh 3
  have h4 : h[4]!.val < 2^109 := hh 4
  have h5 : h[5]!.val < 2^109 := hh 5
  have h6 : h[6]!.val < 2^109 := hh 6
  have s0 : s[0]!.val < 2^109 := hs 0
  have s1 : s[1]!.val < 2^109 := hs 1
  have s2 : s[2]!.val < 2^109 := hs 2
  have s3 : s[3]!.val < 2^109 := hs 3
  have s4 : s[4]!.val < 2^109 := hs 4
  have s5 : s[5]!.val < 2^109 := hs 5
  have s6 : s[6]!.val < 2^109 := hs 6
  have le0 : l[0]!.val ≤ s[0]!.val := hle 0
  have le1 : l[1]!.val ≤ s[1]!.val := hle 1
  have le2 : l[2]!.val ≤ s[2]!.val := hle 2
  have le3 : l[3]!.val ≤ s[3]!.val := hle 3
  have le4 : l[4]!.val ≤ s[4]!.val := hle 4
  have le5 : l[5]!.val ≤ s[5]!.val := hle 5
  have le6 : l[6]!.val ≤ s[6]!.val := hle 6
  have delta0 := Nat.sub_add_cancel le0
  have delta1 := Nat.sub_add_cancel le1
  have delta2 := Nat.sub_add_cancel le2
  have delta3 := Nat.sub_add_cancel le3
  have delta4 := Nat.sub_add_cancel le4
  have delta5 := Nat.sub_add_cancel le5
  have delta6 := Nat.sub_add_cancel le6
  refine ⟨_, _, by unfold FieldElement.karatsuba_reduce_loop0; run_steps 4 FieldElement.karatsuba_reduce_loop0.body,
    by unfold FieldElement.karatsuba_reduce_loop1; run_steps 3 FieldElement.karatsuba_reduce_loop1.body, ?_, ?_⟩
  · normalize_columns [eight_bounds]
    have d0 := Nat.sub_le s[0]!.val l[0]!.val
    have d1 := Nat.sub_le s[1]!.val l[1]!.val
    have d2 := Nat.sub_le s[2]!.val l[2]!.val
    have d3 := Nat.sub_le s[3]!.val l[3]!.val
    have d4 := Nat.sub_le s[4]!.val l[4]!.val
    have d5 := Nat.sub_le s[5]!.val l[5]!.val
    have d6 := Nat.sub_le s[6]!.val l[6]!.val
    clear * - l0 l1 l2 l3 l4 l5 l6 h0 h1 h2 h3 h4 h5 h6 s0 s1 s2 s3 s4 s5 s6 d0 d1 d2 d3 d4 d5 d6
    omega -splitNatSub
  · normalize_columns [eval7, read7, arrayValue, radixValue, upperCross, B, p_value]
    clear * - delta0 delta1 delta2 delta3 delta4 delta5 delta6
    omega -splitNatSub

def lower (a : FieldElement) : Quad := quadAt a 0#usize
def upper (a : FieldElement) : Quad := quadAt a 4#usize

def sumWord (x y : U64) (hx : x.val < B) (hy : y.val < B) : U64 :=
  UScalar.ofNatCore (x.val+y.val) (by change _ < 2^64; unfold B at *; omega)

def halfSum (a : FieldElement) (ha : ValidRust a) : Quad :=
  Array.make 4#usize [
    sumWord a[0]! a[4]! (ha 0 (by decide)) (ha 4 (by decide)),
    sumWord a[1]! a[5]! (ha 1 (by decide)) (ha 5 (by decide)),
    sumWord a[2]! a[6]! (ha 2 (by decide)) (ha 6 (by decide)),
    sumWord a[3]! a[7]! (ha 3 (by decide)) (ha 7 (by decide))]

theorem halves_inside (a : FieldElement) (ha : ValidRust a) :
    quadBound (lower a) ∧ quadBound (upper a) ∧ quadBound (halfSum a ha) := by
  have hb := ha
  valid_bounds hb
  repeat' apply And.intro
  all_goals intro i; fin_cases i <;> mir_simp [lower, upper, quadAt, halfSum, sumWord, B] <;> omega

private theorem increasing (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) (i : Fin 7)
    (l s : Seven) (hl : read7 l = convolution (lower a) (lower b))
    (hs : read7 s = convolution (halfSum a ha) (halfSum b hb)) :
    read7 l i ≤ read7 s i := by
  rw [hl, hs]
  fin_cases i <;> mir_simp [convolution, lower, quadAt, halfSum, sumWord]
  all_goals repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul | exact Nat.le_add_right ..

private theorem halves_value (a : FieldElement) :
    toNatRust a = eval4 (lower a) + B^4 * eval4 (upper a) := by
  mir_simp [toNatRust, arrayValue, radixValue, eval4, lower, upper, quadAt]
  radix_omega

private theorem halfSum_value (a : FieldElement) (ha : ValidRust a) :
    eval4 (halfSum a ha) = eval4 (lower a) + eval4 (upper a) := by
  mir_simp [eval4, halfSum, lower, upper, quadAt, sumWord]
  radix_omega

theorem rust_karatsuba_reduce_spec (l h s : Seven)
    (hl : ∀ i : Fin 7, read7 l i < 2^109) (hh : ∀ i : Fin 7, read7 h i < 2^109)
    (hs : ∀ i : Fin 7, read7 s i < 2^109) (hle : ∀ i : Fin 7, read7 l i ≤ read7 s i) :
    ∃ r, FieldElement.karatsuba_reduce l h s = ok r ∧ ValidRust r ∧
      toField r + residue (B^4 * eval7 (read7 l)) =
        residue (eval7 (read7 l) + eval7 (read7 h) + B^4 * eval7 (read7 s)) := by
  obtain ⟨q,z,eq,ez,hz,mass⟩ := assemble l h s hl hh hs hle
  obtain ⟨r,hr,vr,rel⟩ := rust_carry_reduce_spec z hz
  refine ⟨r, ?_, vr, ?_⟩
  · simp only [FieldElement.karatsuba_reduce, eq, ez, bind_ok, hr]
  · rw [rel, ← res_add]
    apply residue_eq.mpr
    rw [← mass, show arrayValue z + p*upperCross l s + B^4*eval7 (read7 l) =
      (arrayValue z + B^4*eval7 (read7 l)) + p*upperCross l s by omega,
      Nat.add_mul_mod_self_left]

theorem rust_sum_halves_spec (a : FieldElement) (ha : ValidRust a) :
    FieldElement.sum_halves a = ok (halfSum a ha) := by
  valid_bounds ha
  mir_simp [FieldElement.sum_halves, halfSum, sumWord]

theorem rust_mul_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.mul a b = ok r ∧ ValidRust r ∧ toField r = toField a * toField b := by
  obtain ⟨al,ah,asum⟩ := halves_inside a ha
  obtain ⟨bl,bh,bsum⟩ := halves_inside b hb
  obtain ⟨l,el,hl,lb⟩ := mul_four_spec a b 0#usize (by decide) (by decide) al bl
  obtain ⟨h,eh,hh,hbound⟩ := mul_four_spec a b 4#usize (by decide) (by decide) ah bh
  have qid (x : Quad) : quadAt x 0#usize = x := by
    apply array_ext_of_reads
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  have asum' : quadBound (quadAt (halfSum a ha) 0#usize) := by rwa [qid]
  have bsum' : quadBound (quadAt (halfSum b hb) 0#usize) := by rwa [qid]
  obtain ⟨s,es,hs,sbound⟩ := mul_four_spec _ _ 0#usize (by decide) (by decide) asum' bsum'
  rw [qid, qid] at hs
  obtain ⟨r,hr,vr,rel⟩ := rust_karatsuba_reduce_spec l h s lb hbound sbound
    (fun i => increasing a b ha hb i l s hl hs)
  have product : toNatRust a * toNatRust b + B^4*eval7 (read7 l) =
      eval7 (read7 l) + eval7 (read7 h) + B^4*eval7 (read7 s) + p*eval7 (read7 h) := by
    rw [halves_value a, halves_value b, hl, hh, hs]
    simp only [convolution_value, halfSum_value, lower, upper, B, p_value, Nat.reducePow]
    ring
  refine ⟨r, ?_, vr, ?_⟩
  · simp only [FieldElement.mul, rust_sum_halves_spec a ha, rust_sum_halves_spec b hb,
      el, eh, es, hr, bind_ok]
  · unfold toField
    rw [← res_mul]
    have prod : residue (toNatRust a * toNatRust b + B^4 * eval7 (read7 l)) =
        residue (eval7 (read7 l) + eval7 (read7 h) + B^4 * eval7 (read7 s)) := by
      apply residue_eq.mpr
      rw [product, Nat.add_mul_mod_self_left]
    rw [res_add] at prod
    exact Lean.Grind.AddRightCancel.add_right_cancel_iff.mp (rel.trans prod.symm)

theorem square_eq_mul (a : FieldElement) (ha : ValidRust a) :
    FieldElement.square a = FieldElement.mul a a := by
  obtain ⟨hl, hh, hs⟩ := halves_inside a ha
  have qid : quadAt (halfSum a ha) 0#usize = halfSum a ha := by
    apply array_ext_of_reads
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  have hs' : quadBound (quadAt (halfSum a ha) 0#usize) := by rwa [qid]
  have el := square_four_eq_mul_four a 0#usize (by decide) (by decide) hl
  have eh := square_four_eq_mul_four a 4#usize (by decide) (by decide) hh
  have es := square_four_eq_mul_four _ 0#usize (by decide) (by decide) hs'
  simp only [FieldElement.square, FieldElement.mul, rust_sum_halves_spec a ha, el, eh, es,
    bind_ok]

theorem rust_square_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.square a = ok r ∧ ValidRust r ∧
      toField r = toField a ^ 2 := by
  rw [square_eq_mul a ha]
  simpa only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
    Lean.Grind.Semiring.one_mul] using rust_mul_spec a a ha ha

end Solidus416Core.FieldProofs
