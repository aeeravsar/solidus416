import Liquidus416Core.Funs
import Liquidus416Core.MathlibBridge

/-! Natural-number refinement of the shared little-endian limb routines. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open liquidus416
open liquidus416.field (FieldElement)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 1024

namespace Liquidus416Core.FieldProofs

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

private theorem choice_and (b c : Bool) :
    ((if b then 1#u8 else 0#u8) &&& (if c then 1#u8 else 0#u8)) =
      (if b && c then 1#u8 else 0#u8) := by
  cases b <;> cases c <;> rfl

private theorem fold_eq_spec {T : Type} [DecidableEq T] (inst : subtle.ConstantTimeEq T)
    (cmp : ∀ x y, inst.ct_eq x y = ok (if x = y then 1#u8 else 0#u8))
    (xs ys : List T) (hlen : xs.length = ys.length) (flag : Bool) :
    (xs.zip ys).foldlM (fun acc (x, y) => do
      let eq ← inst.ct_eq x y
      ok (acc &&& eq)) (if flag then 1#u8 else 0#u8) =
        ok (if flag && decide (xs = ys) then 1#u8 else 0#u8) := by
  induction xs generalizing ys flag with
  | nil =>
    cases ys with
    | nil => cases flag <;> rfl
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.foldlM_cons, cmp, bind_ok]
      have h : (if x = y then 1#u8 else 0#u8) = (if decide (x = y) then 1#u8 else 0#u8) := by simp
      rw [h, choice_and]
      have tail := ih ys hlen (flag && decide (x = y))
      simp only [cmp, bind_ok] at tail
      simp only [bind_tc_ok]
      rw [tail]
      simp [Bool.and_assoc]

theorem array_ct_eq_spec {T : Type} [DecidableEq T] {n : Usize} (inst : subtle.ConstantTimeEq T)
    (cmp : ∀ x y, inst.ct_eq x y = ok (if x = y then 1#u8 else 0#u8))
    (a b : Array T n) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq inst a.to_slice b.to_slice =
      ok (if a = b then 1#u8 else 0#u8) := by
  unfold Slice.Insts.SubtleConstantTimeEq.ct_eq
  simp only [Array.val_to_slice, Array.property, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  simpa only [Bool.true_and, Bool.true_eq_false, eq_self, ite_true, decide_eq_true_eq, ← Array.eq_iff] using
    fold_eq_spec inst cmp a.val b.val (by simp) true


/-- The radix of the extracted little-endian arrays. -/
abbrev B : Nat := 18446744073709551616

def limbPrefix {n : Usize} (a : Array U64 n) (i : Nat) : Nat :=
  leDigits B i fun j => a[j]!.val

def limbsValue {n : Usize} (a : Array U64 n) : Nat := limbPrefix a n.val

theorem limbPrefix_bound {n : Usize} (a : Array U64 n) (i : Nat) :
    limbPrefix a i < B^i :=
  leDigits_lt _ _ _ (by decide) (fun j _ => a[j]!.bv.isLt)

theorem limbsValue_bound {n : Usize} (a : Array U64 n) : limbsValue a < B^n.val :=
  limbPrefix_bound a n.val

theorem limbPrefix_succ {n : Usize} (a : Array U64 n) (i : Nat) :
    limbPrefix a (i+1) = limbPrefix a i + B^i * a[i]!.val := by
  unfold limbPrefix
  rw [leDigits_append]
  simp [leDigits]

theorem limbPrefix_set {n : Usize} (a : Array U64 n) (i : Usize) (v : U64) :
    limbPrefix (a.set i v) i.val = limbPrefix a i.val := by
  apply leDigits_congr
  intro j hj
  rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ j)]

theorem limbPrefix_congr {n : Usize} {a b : Array U64 n} {i : Nat}
    (h : ∀ j < i, a[j]! = b[j]!) : limbPrefix a i = limbPrefix b i :=
  leDigits_congr _ _ fun j hj => congrArg UScalar.val (h j hj)

theorem limbPrefix_repeat_zero {n : Usize} (i : Nat) (hi : i ≤ n.val) :
    limbPrefix (Array.repeat n 0#u64) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [limbPrefix_succ, ih (by omega), read_repeat _ _ (by omega)]
    simp

theorem limbsValue_inj {n : Usize} {a b : Array U64 n} (h : limbsValue a = limbsValue b) :
    a = b := by
  have aux (i : Nat) (hi : i ≤ n.val) (he : limbPrefix a i = limbPrefix b i) :
      ∀ j < i, a[j]! = b[j]! := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [limbPrefix_succ, limbPrefix_succ] at he
      have ha := limbPrefix_bound a i
      have hb := limbPrefix_bound b i
      have hbase : 0 < B^i := Nat.pow_pos (by decide)
      have hprefix : limbPrefix a i = limbPrefix b i := by
        have hm := congrArg (· % (B^i)) he
        simpa only [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hb, Nat.add_zero, Nat.mod_mod] using hm
      have hlast : a[i]! = b[i]! := by
        apply UScalar.eq_of_val_eq
        have hm := Nat.add_left_cancel (hprefix ▸ he)
        exact Nat.eq_of_mul_eq_mul_left hbase hm
      intro j hj
      by_cases e : j = i
      · rwa [e]
      · exact ih (by omega) hprefix j (by omega)
  exact array_ext_of_reads (aux n.val (by omega) h)

abbrev choiceOfBool (b : Bool) : U8 := if b then 1#u8 else 0#u8

theorem choice_and_bool (b c : Bool) :
    subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand (choiceOfBool b) (choiceOfBool c) =
      ok (choiceOfBool (b && c)) := by cases b <;> cases c <;> rfl

theorem choice_or_bool (b c : Bool) :
    subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor (choiceOfBool b) (choiceOfBool c) =
      ok (choiceOfBool (b || c)) := by cases b <;> cases c <;> rfl

theorem choice_not_bool (b : Bool) :
    subtle.Choice.Insts.CoreOpsBitNotChoice.not (choiceOfBool b) = ok (choiceOfBool (!b)) := by
  cases b <;> rfl

theorem select64 (a b : U64) (flag : Bool) :
    U64.Insts.SubtleConditionallySelectable.conditional_select a b (choiceOfBool flag) =
      ok (if flag then b else a) := by cases flag <;> rfl

theorem arithmetic_select_spec (a b : Array U64 7#usize) (flag : Bool) :
    arithmetic.select a b (choiceOfBool flag) = ok (if flag then b else a) := by
  let body (s : Array U64 7#usize × Usize) :=
    arithmetic.select_loop.body a b (choiceOfBool flag) s.1 s.2
  let c := if flag then b else a
  obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (out, i)) (fun j => c[j]!)
    (fun out i hi => by
      let j := Usize.ofNat (i.val+1) (by
        exact Nat.le_trans (by change i.val < 7 at hi; omega : i.val+1 ≤ 7) (by decide))
      have next : i + 1#usize = ok j := next_index _ _ _
      have select : U64.Insts.SubtleConditionallySelectable.conditional_select
          a[i.val]! b[i.val]! (choiceOfBool flag) = ok c[i.val]! := by
        rw [select64]
        cases flag <;> rfl
      exact ⟨j, rfl, by
        simp only [body, arithmetic.select_loop.body, show i < 7#usize from hi, ite_true,
          index_ok _ i hi, bind_ok, select, update_ok out i _ hi, next]⟩)
    (fun out i hi => by
      simp only [body, arithmetic.select_loop.body, show ¬i < 7#usize from Nat.not_lt.mpr hi,
        ite_false])
    (Array.repeat 7#usize 0#u64) 0#usize (by decide) (fun _ h => (Nat.not_lt_zero _ h).elim)
  have h : r = c := array_ext_of_reads hr
  subst r
  simpa only [arithmetic.select, arithmetic.select_loop, body] using er

theorem shr_unsigned {t s : UScalarTy} (x : UScalar t) (k : UScalar s) (h : k.val < t.numBits) :
    x >>> k = ok (UScalar.mk (x.bv >>> k.val)) := by
  change UScalar.shiftRight x k.val = _
  simp only [UScalar.shiftRight, h, ite_true]
  rfl

theorem shr_signed {t : UScalarTy} {s : IScalarTy} (x : UScalar t) (k : IScalar s)
    (h₀ : 0 ≤ k.val) (h : k.toNat < t.numBits) :
    x >>> k = ok (UScalar.mk (x.bv >>> k.toNat)) := by
  change UScalar.shiftRight_IScalar x k = _
  simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight, h₀, h, ite_true]
  rfl

theorem shifted_val {ty : UScalarTy} (x : UScalar ty) (s : Nat) :
    (UScalar.mk (x.bv >>> s)).val = x.val / 2^s :=
  Nat.shiftRight_eq_div_pow ..

private theorem split_u128 (s : U128) :
    (do
      let hi ← s >>> 64#i32
      ok (UScalar.cast .U64 s, UScalar.cast .U64 hi)) =
    ok (UScalar.cast .U64 s, UScalar.cast .U64 (UScalar.mk (ty := .U128) (s.bv >>> (64 : Nat)))) :=
  by rw [shr_signed _ _ (by decide) (by decide), bind_ok]; rfl

theorem split_u128_mass (s : U128) :
    (UScalar.cast .U64 s).val +
      B * (UScalar.cast .U64 (UScalar.mk (ty := .U128) (s.bv >>> (64 : Nat)))).val = s.val := by
  have h : (UScalar.mk (ty := .U128) (s.bv >>> (64 : Nat))).val < B := by
    rw [shifted_val]
    have hs : s.val < 2^128 := s.bv.isLt
    norm_num [B] at *
    omega
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 (UScalar.mk (ty := .U128) (s.bv >>> (64 : Nat))) h]
  change s.val % B + B * (UScalar.mk (ty := .U128) (s.bv >>> (64 : Nat))).val = s.val
  rw [shifted_val]
  exact Nat.mod_add_div ..

theorem adc_spec (a b c : U64) :
    ∃ l k, arithmetic.adc a b c = ok (l,k) ∧ l.val + B*k.val = a.val+b.val+c.val := by
  have ha : a.val < B := a.bv.isLt
  have hb : b.val < B := b.bv.isLt
  have hc : c.val < B := c.bv.isLt
  let x := core.convert.num.FromU128U64.from a
  let y := core.convert.num.FromU128U64.from b
  let z := core.convert.num.FromU128U64.from c
  have hxy : x.val + y.val < 2^128 := by
    dsimp only [x,y]; rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
    norm_num [B] at ha hb ⊢
    omega
  let s := x.wrapping_add y
  have es : s.val = a.val+b.val := by
    rw [show s = _ from wrapping_add_exact x y hxy]
    simp only [UScalar.ofNatCore_val_eq, x, y, core.convert.num.FromU128U64.from_val_eq]
  have hz : s.val+z.val < 2^128 := by
    rw [es, show z.val = c.val from core.convert.num.FromU128U64.from_val_eq _]
    norm_num [B] at ha hb hc ⊢
    omega
  let w := s.wrapping_add z
  have ew : w.val = a.val+b.val+c.val := by
    rw [show w = _ from wrapping_add_exact s z hz]
    simp only [UScalar.ofNatCore_val_eq, es, z, core.convert.num.FromU128U64.from_val_eq]
  refine ⟨_, _, ?_, (split_u128_mass w).trans ew⟩
  simp only [arithmetic.adc, lift, bind_ok, core.num.U128.wrapping_add]
  exact split_u128 w

theorem mac_spec (a b c d : U64) :
    ∃ l k, arithmetic.mac a b c d = ok (l,k) ∧ l.val + B*k.val = a.val*b.val+c.val+d.val := by
  have ha : a.val < B := a.bv.isLt
  have hb : b.val < B := b.bv.isLt
  have hc : c.val < B := c.bv.isLt
  have hd : d.val < B := d.bv.isLt
  have hprod : a.val*b.val ≤ (B-1)*(B-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  norm_num [B] at hc hd hprod
  let x := core.convert.num.FromU128U64.from a
  let y := core.convert.num.FromU128U64.from b
  let z := core.convert.num.FromU128U64.from c
  let t := core.convert.num.FromU128U64.from d
  have hxy : x.val*y.val < 2^128 := by
    simp only [x,y,core.convert.num.FromU128U64.from_val_eq]
    omega
  let m := x.wrapping_mul y
  have em : m.val = a.val*b.val := by
    rw [show m = _ from wrapping_mul_exact x y hxy]
    simp only [UScalar.ofNatCore_val_eq, x, y, core.convert.num.FromU128U64.from_val_eq]
  have hsz : m.val+z.val < 2^128 := by
    rw [em, show z.val = c.val from core.convert.num.FromU128U64.from_val_eq _]
    omega
  let s := m.wrapping_add z
  have es : s.val = a.val*b.val+c.val := by
    rw [show s = _ from wrapping_add_exact m z hsz]
    simp only [UScalar.ofNatCore_val_eq, em, z, core.convert.num.FromU128U64.from_val_eq]
  have hst : s.val+t.val < 2^128 := by
    rw [es, show t.val = d.val from core.convert.num.FromU128U64.from_val_eq _]
    omega
  let w := s.wrapping_add t
  have ew : w.val = a.val*b.val+c.val+d.val := by
    rw [show w = _ from wrapping_add_exact s t hst]
    simp only [UScalar.ofNatCore_val_eq, es, t, core.convert.num.FromU128U64.from_val_eq]
  refine ⟨_, _, ?_, (split_u128_mass w).trans ew⟩
  simp only [arithmetic.mac, lift, bind_ok, core.num.U128.wrapping_mul, core.num.U128.wrapping_add]
  exact split_u128 w


private theorem overflow_sub_mass (a b : U64) :
    let e := core.num.U64.overflowing_sub a b
    e.1.val + b.val = a.val + B * e.2.toNat := by
  have h := core.num.U64.overflowing_sub_eq a b
  dsimp only at h ⊢
  split at h
  · rw [h.2]
    simpa only [Bool.toNat_true, Nat.mul_one, show UScalar.size .U64 = B by rw [UScalar.size_def]; decide] using h.1
  · rename_i hn
    rw [h.2, h.1]
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    omega

private theorem subtract_word (a b : U64) (k : Bool) :
    let lo := core.num.U64.overflowing_sub a b
    let hi := core.num.U64.overflowing_sub lo.1 (core.convert.num.FromU64Bool.from k)
    hi.1.val + b.val + k.toNat = a.val + B*(lo.2 || hi.2).toNat := by
  dsimp only
  have h₀ := overflow_sub_mass a b
  have h₁ := overflow_sub_mass (core.num.U64.overflowing_sub a b).1
    (core.convert.num.FromU64Bool.from k)
  dsimp only at h₀ h₁
  have hk : (core.convert.num.FromU64Bool.from k).val = k.toNat := by cases k <;> rfl
  rw [hk] at h₁
  have hhigh : (core.num.U64.overflowing_sub
    (core.num.U64.overflowing_sub a b).1 (core.convert.num.FromU64Bool.from k)).1.val < B :=
    (core.num.U64.overflowing_sub _ _).1.bv.isLt
  have hb : b.val < B := b.bv.isLt
  revert h₀ h₁
  cases (core.num.U64.overflowing_sub a b).2 <;>
    cases (core.num.U64.overflowing_sub
      (core.num.U64.overflowing_sub a b).1 (core.convert.num.FromU64Bool.from k)).2 <;>
    cases k <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

private theorem sub_limbs_loop_spec (a b out : Array U64 7#usize) (i : Usize) (borrow : Bool)
    (hi : i.val ≤ 7)
    (h : limbPrefix out i.val + limbPrefix b i.val =
      limbPrefix a i.val + B^i.val*borrow.toNat) :
    ∃ k r, arithmetic.sub_limbs_loop a b borrow out i = ok (k,r) ∧
      limbsValue r + limbsValue b = limbsValue a + B^7*k.toNat := by
  generalize hh : 7-i.val = fuel
  induction fuel generalizing i borrow out with
  | zero =>
    have ei : i.val = 7 := by omega
    have nh : ¬ i < 7#usize := by change ¬i.val < 7; omega
    refine ⟨borrow, out, ?_, ?_⟩
    · unfold arithmetic.sub_limbs_loop
      apply loop_last
      simp only [arithmetic.sub_limbs_loop.body, nh, ite_false]
    · change limbPrefix _ 7 + limbPrefix _ 7 = limbPrefix _ 7 + _
      rw [ei] at h
      exact h
  | succ fuel ih =>
    have ilt : i.val < 7 := by omega
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 7) (by decide))
    let lo := core.num.U64.overflowing_sub a[i.val]! b[i.val]!
    let w := core.num.U64.overflowing_sub lo.1 (core.convert.num.FromU64Bool.from borrow)
    let k := lo.2 || w.2
    have hw : w.1.val + b[i.val]!.val + borrow.toNat = a[i.val]!.val + B*k.toNat :=
      subtract_word _ _ _
    let out' := out.set i w.1
    have h' : limbPrefix out' j.val + limbPrefix b j.val =
        limbPrefix a j.val + B^j.val*k.toNat := by
      change limbPrefix out' (i.val+1) + limbPrefix b (i.val+1) =
        limbPrefix a (i.val+1) + B^(i.val+1)*k.toNat
      simp only [limbPrefix_succ, out', limbPrefix_set,
        read_set out i w.1 i.val rfl ilt, Nat.pow_succ]
      have hm := congrArg (B^i.val * ·) hw
      simp only [Nat.mul_add] at hm
      rw [Nat.mul_assoc]
      omega
    have jval : j.val = i.val + 1 := rfl
    obtain ⟨final, r, er, hr⟩ := ih out' j k (by rw [jval]; omega) h' (by rw [jval]; omega)
    refine ⟨final, r, ?_, hr⟩
    unfold arithmetic.sub_limbs_loop at er ⊢
    apply loop_next _ er
    simp only [arithmetic.sub_limbs_loop.body, show i < 7#usize from ilt, ite_true,
      index_ok a i ilt, index_ok b i ilt, bind_ok,
      show i+1#usize = ok j from next_index _ _ _]
    simp only [lift, bind_ok]
    rw [show core.num.U64.overflowing_sub a[i.val]! b[i.val]! = (lo.1, lo.2) from rfl]
    change (match core.num.U64.overflowing_sub lo.1 (core.convert.num.FromU64Bool.from borrow) with
      | (loWord, underflow) => do
        let q ← Array.update out i loWord
        ok (cont (lo.2 || underflow, q, j))) = _
    rw [show core.num.U64.overflowing_sub lo.1 (core.convert.num.FromU64Bool.from borrow) =
      (w.1, w.2) from rfl]
    change (do let q ← Array.update out i w.1; ok (cont (k, q, j))) = _
    rw [update_ok out i w.1 ilt, bind_tc_ok]

theorem sub_limbs_spec (a b : Array U64 7#usize) :
    ∃ r, arithmetic.sub_limbs a b = ok (r, choiceOfBool (decide (limbsValue a < limbsValue b))) ∧
      limbsValue r + limbsValue b =
        limbsValue a + B^7*(decide (limbsValue a < limbsValue b)).toNat := by
  obtain ⟨k, r, er, hr⟩ := sub_limbs_loop_spec a b (Array.repeat _ 0#u64) 0#usize false
    (by decide) (by rfl)
  have hbound : limbsValue r < B^7 := limbsValue_bound r
  have hk : k = decide (limbsValue a < limbsValue b) := by
    cases k with
    | false =>
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hr
      simp only [decide_eq_false_iff_not.mpr (by omega : ¬limbsValue a < limbsValue b)]
    | true =>
      simp only [Bool.toNat_true, Nat.mul_one] at hr
      simp only [decide_eq_true_eq.mpr (by omega : limbsValue a < limbsValue b)]
  have flag : core.convert.num.FromU8Bool.from k = choiceOfBool (decide (limbsValue a < limbsValue b)) := by
    rw [← hk]
    cases k <;> rfl
  refine ⟨r, ?_, ?_⟩
  · simp only [arithmetic.sub_limbs, er, bind_ok, lift, subtle.Choice.Insts.CoreConvertFromU8.from]
    change ok (r, core.convert.num.FromU8Bool.from k) = _
    rw [flag]
  · rw [← hk]
    exact hr

theorem array_set_self {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize)
    (_hi : i.val < n.val) : a.set i a[i.val]! = a := by
  apply array_ext_of_reads
  intro j hj
  by_cases e : i.val = j
  · rw [read_set _ _ _ _ e hj, e]
  · exact Array.getElem!_Nat_set_ne _ _ _ _ e

theorem same_array_loop {α : Type} {n : Usize}
    (body : Array α n × Usize → Result (ControlFlow (Array α n × Usize) (Array α n)))
    (a : Array α n)
    (next : ∀ i, i.val < 7 → ∃ j, j.val = i.val+1 ∧ body (a,i) = ok (cont (a,j)))
    (stop : ∀ i, 7 ≤ i.val → body (a,i) = ok (done a))
    (i : Usize) : loop body (a,i) = ok a := by
  generalize h : 7-i.val = fuel
  induction fuel generalizing i with
  | zero => exact loop_last (stop i (by omega))
  | succ fuel ih =>
    obtain ⟨j,e,step⟩ := next i (by omega)
    exact loop_next step (ih j (by omega))

theorem arith_subtract_modulus_spec (a m : Array U64 7#usize) (_hm : 0 < limbsValue m)
    (ha : limbsValue a < 2*limbsValue m) :
    ∃ r, arithmetic.subtract_modulus a m = ok r ∧ limbsValue r = limbsValue a % limbsValue m := by
  obtain ⟨d, ed, hd⟩ := sub_limbs_spec a m
  by_cases h : limbsValue a < limbsValue m
  · let body (s : Array U64 7#usize × Usize) :=
      arithmetic.subtract_modulus_loop.body a 1#u8 s.1 s.2
    obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (out,i)) (fun j => a[j]!)
      (fun out i hi => by
        let j := Usize.ofNat (i.val+1) (Nat.le_trans
          (by change i.val < 7 at hi; omega : i.val+1 ≤ 7) (by decide))
        exact ⟨j,rfl, by
          simp only [body, arithmetic.subtract_modulus_loop.body, show i < 7#usize from hi,
            ite_true, index_ok _ i hi, bind_ok, show
              U64.Insts.SubtleConditionallySelectable.conditional_select out[i.val]! a[i.val]!
                1#u8 = ok a[i.val]! from rfl,
            update_ok out i a[i.val]! hi, show i+1#usize = ok j from next_index _ _ _]⟩)
      (fun out i hi => by
        simp only [body, arithmetic.subtract_modulus_loop.body, show ¬i < 7#usize from Nat.not_lt.mpr hi,
          ite_false])
      d 0#usize (by decide) (fun _ hh => (Nat.not_lt_zero _ hh).elim)
    have ec : r = a := array_ext_of_reads hr
    subst r
    refine ⟨a, ?_, (Nat.mod_eq_of_lt h).symm⟩
    simp only [arithmetic.subtract_modulus, ed, bind_ok, arithmetic.subtract_modulus_loop,
      decide_eq_true_eq.mpr h, choiceOfBool, ite_true]
    exact er
  · let body (s : Array U64 7#usize × Usize) :=
      arithmetic.subtract_modulus_loop.body a 0#u8 s.1 s.2
    have er := same_array_loop body d
      (fun i hi => by
        let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 7) (by decide))
        exact ⟨j,rfl, by
          simp only [body, arithmetic.subtract_modulus_loop.body, show i < 7#usize from hi,
            ite_true, index_ok d i hi, index_ok a i hi, bind_ok, show
              U64.Insts.SubtleConditionallySelectable.conditional_select d[i.val]! a[i.val]!
                0#u8 = ok d[i.val]! from rfl,
            update_ok d i d[i.val]! hi, array_set_self d i hi,
            show i+1#usize = ok j from next_index _ _ _]⟩)
      (fun i hi => by
        simp only [body, arithmetic.subtract_modulus_loop.body, show ¬i < 7#usize from Nat.not_lt.mpr hi,
          ite_false]) 0#usize
    refine ⟨d, ?_, ?_⟩
    · simp only [arithmetic.subtract_modulus, ed, bind_ok, arithmetic.subtract_modulus_loop,
        decide_eq_false_iff_not.mpr h, choiceOfBool, Bool.false_eq_true, ite_false]
      exact er
    · simp only [decide_eq_false_iff_not.mpr h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hd
      have hdm : limbsValue d = limbsValue a-limbsValue m := by omega
      rw [hdm, Nat.mod_eq_sub_mod (by omega : limbsValue m ≤ limbsValue a),
        Nat.mod_eq_of_lt (by omega : limbsValue a-limbsValue m < limbsValue m)]

namespace WideArithmetic

local notation "radix" => (18446744073709551616 : Nat)

private abbrev wideDigit {N : Usize} (a : Std.Array U64 N) (i : Nat) : Nat :=
  a[i]!.val

private abbrev wideDigits (f : Nat → Nat) (n : Nat) : Nat := leDigits radix n f

local notation "digit" => wideDigit
local notation "value" => limbsValue
local notation "decode" => wideDigits

private theorem wideDigits_succ (f : Nat → Nat) (i : Nat) :
    wideDigits f (i + 1) = wideDigits f i + radix ^ i * f i := by
  rw [wideDigits, leDigits_append]
  simp [wideDigits, leDigits]

private theorem limb_lt (x : U64) : x.val < radix := x.bv.isLt

private theorem decode_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i < n, f i = g i) : decode f n = decode g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wideDigits_succ, wideDigits_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem decode_mul (f : Nat → Nat) (c n : Nat) :
    decode (fun i => c * f i) n = c * decode f n := by
  induction n with
  | zero => simp [wideDigits, leDigits]
  | succ n ih => simp only [wideDigits_succ, ih]; ring

private theorem decode_zero (n : Nat) : decode (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wideDigits_succ, ih]

private theorem decode_split (f : Nat → Nat) (lo hi : Nat) :
    decode f (lo + hi) = decode f lo + radix ^ lo * decode (fun j => f (lo + j)) hi :=
  leDigits_append radix lo hi f

private theorem decode_lt {f : Nat → Nat} {n : Nat} (h : ∀ i < n, f i < radix) :
    decode f n < radix ^ n :=
  leDigits_lt radix n f (by decide) h

private theorem prefix_lt {N : Std.Usize} (a : Std.Array Std.U64 N) (n : Nat) :
    decode (digit a) n < radix ^ n := decode_lt (fun _ _ => limb_lt _)

private theorem wideRead {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (h : i.val < N.val) : a.index_usize i = ok a.val[i.val]! := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hi, getElem!_pos a.val i.val hi]

private theorem wideUpdate {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) (h : i.val < N.val) : a.update i x = ok (a.set i x) := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.update, Std.Array.set, List.getElem?_eq_getElem hi]

private theorem digit_set_self {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) (h : i.val < N.val) : digit (a.set i x) i.val = x.val := by
  have hx := Std.Array.getElem!_Nat_set_eq a i i.val x ⟨rfl, by simpa using h⟩
  exact congrArg UScalar.val hx

private theorem digit_set_other {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) {j : Nat} (h : i.val ≠ j) : digit (a.set i x) j = digit a j := by
  exact congrArg UScalar.val (Std.Array.getElem!_Nat_set_ne a i j x h)

private theorem digit_repeat {N : Std.Usize} (i : Nat) (h : i < N.val) :
    digit (Std.Array.repeat N 0#u64) i = 0 := by
  change (Array.repeat N 0#u64)[i]!.val = 0
  rw [read_repeat _ _ h]
  rfl

private theorem value_repeat (N : Std.Usize) : value (Std.Array.repeat N 0#u64) = 0 :=
  (decode_congr digit_repeat).trans (decode_zero _)

-- A checked write changes just one weighted term of the full value.
theorem value_set {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) (h : i.val < N.val) :
    value (a.set i x) + radix ^ i.val * digit a i.val =
      value a + radix ^ i.val * x.val := by
  change decode (digit (a.set i x)) N.val + _ = decode (digit a) N.val + _
  have hbound := h
  generalize N.val = n at h ⊢
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i.val = n
    · subst n
      have hp : decode (digit (a.set i x)) i.val = decode (digit a) i.val :=
        decode_congr (fun j hj => digit_set_other a i x (by omega))
      rw [wideDigits_succ, wideDigits_succ, hp, digit_set_self a i x hbound]
      ac_rfl
    · rw [wideDigits_succ, wideDigits_succ, digit_set_other a i x he]
      have := ih (by omega)
      omega

theorem wideExists {α : Type} {m : Result α} {p : α → Prop}
    (h : spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

private def WideScan {N : Std.Usize} (initial : Std.Array Std.U64 N) (input : Nat)
    (term : Nat → Nat) (offset : Nat)
    (a : Std.Array Std.U64 N) (carry : Std.U64) (j : Nat) : Prop :=
  value a + radix ^ (offset + j) * carry.val =
      input + radix ^ offset * decode term j ∧
    ∀ k, offset + j ≤ k → digit a k = digit initial k

private theorem scan_start {N : Std.Usize} (a : Std.Array Std.U64 N)
    (term : Nat → Nat) (offset : Nat) :
    WideScan a (value a) term offset a 0#u64 0 := by
  simp [WideScan, wideDigits, leDigits]

private theorem scan_write {N : Std.Usize} {initial a : Std.Array Std.U64 N}
    {input offset j : Nat} {term : Nat → Nat} {carry lo hi : Std.U64} {i : Std.Usize}
    (hs : WideScan initial input term offset a carry j)
    (hiIndex : i.val = offset + j) (hin : i.val < N.val)
    (hw : lo.val + radix * hi.val = digit a i.val + term j + carry.val) :
    WideScan initial input term offset (a.set i lo) hi (j + 1) := by
  rcases hs with ⟨hs, htail⟩
  have hset := value_set a i lo hin
  have hw' := congrArg (fun n => radix ^ (offset + j) * n) hw
  change radix ^ (offset + j) * _ = radix ^ (offset + j) * _ at hw'
  rw [hiIndex] at hset
  rw [hiIndex] at hw'
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ] at hw'
  constructor
  · simp only [wideDigits_succ, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_succ]
    omega
  · intro k hk
    rw [digit_set_other a i lo (by omega), htail k (by omega)]

private theorem usize_lt (i j : Std.Usize) : i < j ↔ i.val < j.val := Iff.rfl

private theorem wideNext (i : Std.Usize) (h : i.val < Usize.max) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  wideExists (Usize.add_spec (by change i.val + 1 ≤ Usize.max; omega))

private theorem seven_le_usize : 7 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]

private theorem usize_max (n : Std.Usize) : n.val ≤ Usize.max := by
  have h := n.hBounds
  rw [Usize.max, Usize.numBits]
  omega

private theorem add_index {i j : Std.Usize} (h : i.val + j.val ≤ Usize.max) :
    ∃ k, i + j = ok k ∧ k.val = i.val + j.val :=
  wideExists (Usize.add_spec h)

private theorem schoolbook_row_spec {B N : Std.Usize} (b : Std.Array Std.U64 B)
    (p : Std.Array Std.U64 N) (i : Std.Usize) (a : Std.U64) (hfit : i.val + B.val < N.val) :
    arithmetic.schoolbook_mul_loop0_loop0 b p i a 0#u64 0#usize ⦃ r =>
      WideScan p (value p) (fun j => a.val * digit b j) i.val r.1 r.2 B.val ⦄ := by
  unfold arithmetic.schoolbook_mul_loop0_loop0
  apply loop.spec_decr_nat
    (fun (_, _, j) => B.val - j.val)
    (fun (out, carry, j) => j.val ≤ B.val ∧
      WideScan p (value p) (fun k => a.val * digit b k) i.val out carry j.val)
  · rintro ⟨out, carry, j⟩ ⟨hjb, hs⟩
    by_cases hj : j.val < B.val
    · have hn := usize_max N
      obtain ⟨k, hk, hkv⟩ := add_index (i := i) (j := j) (by omega)
      have hkn : k.val < N.val := by omega
      obtain ⟨j', hj', hjv⟩ := wideNext j (by omega)
      obtain ⟨lo, c, hmac, hsplit⟩ := mac_spec a b.val[j.val]! out.val[k.val]! carry
      have hstep := scan_write hs hkv hkn (lo := lo) (hi := c)
        (by simpa only [wideDigit, Array.getElem!_Nat_eq,
          Nat.add_comm (out.val[k.val]!).val] using hsplit)
      simp only [arithmetic.schoolbook_mul_loop0_loop0.body, usize_lt, hj, ite_true,
        wideRead b j hj, hk, wideRead out k hkn, hmac, bind_ok, hj']
      change spec (Std.bind (out.update k lo) (fun p' => ok (cont (p', c, j')))) _
      rw [wideUpdate out k lo hkn, bind_ok, spec_ok]
      exact ⟨⟨by change j'.val ≤ B.val; omega, by simpa only [Prod.snd, hjv] using hstep⟩,
        by change B.val - j'.val < B.val - j.val; omega⟩
    · have he : j.val = B.val := by omega
      simp only [arithmetic.schoolbook_mul_loop0_loop0.body, usize_lt, hj, ite_false, spec_ok]
      exact he ▸ hs
  · exact ⟨Nat.zero_le _, scan_start p _ _⟩

private theorem schoolbook_spec {A B N : Std.Usize} (start stop : Std.Usize)
    (a : Std.Array Std.U64 A) (b : Std.Array Std.U64 B)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ A.val)
    (hfit : stop.val - start.val + B.val ≤ N.val) :
    arithmetic.schoolbook_mul N start stop a b ⦃ p =>
      value p = decode (fun j => digit a (start.val + j)) (stop.val - start.val) * value b ⦄ := by
  let rows := stop.val - start.val
  obtain ⟨count, hcount, hcountv, _⟩ := wideExists (Usize.sub_spec hstart)
  change count.val = rows at hcountv
  unfold arithmetic.schoolbook_mul arithmetic.schoolbook_mul_loop0
  apply loop.spec_decr_nat
    (fun (_, i) => rows - i.val)
    (fun (p, i) => i.val ≤ rows ∧
      value p = decode (fun j => digit a (start.val + j)) i.val * value b ∧
      ∀ k, i.val + B.val ≤ k → k < N.val → digit p k = 0)
  · rintro ⟨p, i⟩ ⟨hib, hp, htail⟩
    by_cases hi : i.val < rows
    · have hn := usize_max N
      have hstopmax := usize_max stop
      obtain ⟨ai, hai, haiv⟩ := add_index (i := start) (j := i) (by dsimp [rows] at hi; omega)
      have hain : ai.val < A.val := by dsimp [rows] at hi; omega
      obtain ⟨k, hk, hkv⟩ := add_index (i := i) (j := B) (by omega)
      have hkn : k.val < N.val := by omega
      obtain ⟨j, hj, hjv⟩ := wideNext i (by omega)
      let al := a.val[ai.val]!
      obtain ⟨out, hout, hscan⟩ := wideExists (schoolbook_row_spec b p i al (by omega))
      rcases out with ⟨p', carry⟩
      obtain ⟨hval, hunchanged⟩ := hscan
      -- Previous rows cannot have written to i+B. The inner loop can read
      -- and update their carry slots, but leaves the current carry slot zero.
      have hz : digit p' k.val = 0 := (hunchanged _ (by omega)).trans (htail _ (by omega) hkn)
      have hwrite := value_set p' k carry hkn
      rw [hz, Nat.mul_zero, Nat.add_zero, hkv] at hwrite
      have hrow : decode (fun j => al.val * digit b j) B.val = al.val * value b :=
        decode_mul (digit b) al.val B.val
      simp only [hrow] at hval
      have hal : al.val = digit a (start.val + i.val) := by
        simp only [al, wideDigit, Array.getElem!_Nat_eq, haiv]
      simp +zetaHave only [arithmetic.schoolbook_mul_loop0.body, hcount, bind_ok, usize_lt,
        hcountv, hi, ite_true, hai, wideRead a ai hain]
      change spec (do
        let (p', c) ← arithmetic.schoolbook_mul_loop0_loop0 b p i al 0#u64 0#usize
        let slot ← i + B
        let p'' ← p'.update slot c
        let j' ← i + 1#usize
        ok (cont (p'', j'))) _
      simp only [hout, bind_ok]
      change spec (Std.bind (i + B) (fun slot =>
        Std.bind (p'.update slot carry) (fun p'' =>
        Std.bind (i + 1#usize) (fun j' => ok (cont (p'', j')))))) _
      rw [hk, bind_ok, wideUpdate p' k carry hkn, bind_ok, hj, bind_ok, spec_ok]
      refine ⟨⟨by change j.val ≤ rows; omega, ?_, ?_⟩, by change rows - j.val < rows - i.val; omega⟩
      · change value (p'.set k carry) = decode (fun z => digit a (start.val + z)) j.val * value b
        rw [hjv, wideDigits_succ, Nat.add_mul, ← hal]
        calc
          _ = value p' + radix ^ (i.val + B.val) * carry.val := hwrite
          _ = value p + radix ^ i.val * (al.val * value b) := hval
          _ = _ := by rw [hp, Nat.mul_assoc]
      · intro l hl hln
        change j.val + B.val ≤ l at hl
        rw [digit_set_other p' k carry (by omega), hunchanged l (by omega)]
        exact htail l (by omega) hln
    · have he : i.val = rows := by omega
      simp only [arithmetic.schoolbook_mul_loop0.body, hcount, bind_ok, usize_lt, hcountv, hi,
        ite_false, spec_ok]
      rwa [he] at hp
  · refine ⟨Nat.zero_le _, ?_, ?_⟩
    · rw [show (0#usize).val = 0 from rfl, show wideDigits _ 0 = 0 from rfl, Nat.zero_mul]
      exact value_repeat _
    · exact fun k _ hk => digit_repeat k hk

private def lowTerm {A : Std.Usize} (a : Std.Array Std.U64 A) (i : Nat) : Nat :=
  if i < 7 then digit a i else 0

private theorem decode_lowTerm {A : Std.Usize} (a : Std.Array Std.U64 A) {n : Nat} (h : 7 ≤ n) :
    decode (lowTerm a) n = decode (digit a) 7 := by
  rw [← Nat.add_sub_of_le h, decode_split]
  have hlow : decode (lowTerm a) 7 = decode (digit a) 7 :=
    decode_congr (fun i hi => ite_eq_left hi)
  have hhigh : decode (fun j => lowTerm a (7 + j)) (n - 7) = 0 :=
    (decode_congr (fun _ _ => ite_eq_right (by omega))).trans (decode_zero _)
  rw [hlow, hhigh, Nat.mul_zero, Nat.add_zero]

private theorem fold_low_loop_spec {A N : Std.Usize} (a : Std.Array Std.U64 A)
    (p : Std.Array Std.U64 N) (ha : 7 ≤ A.val) (hn : 7 ≤ N.val) :
    arithmetic.fold_448_loop0 a p 0#u64 0#usize ⦃ r =>
      r.2.2.val = 7 ∧ WideScan p (value p) (lowTerm a) 0 r.1 r.2.1 r.2.2.val ⦄ := by
  unfold arithmetic.fold_448_loop0
  apply loop.spec_decr_nat (fun (_, _, i) => 7 - i.val)
    (fun (out, carry, i) => i.val ≤ 7 ∧ WideScan p (value p) (lowTerm a) 0 out carry i.val)
  · rintro ⟨out, carry, i⟩ ⟨hib, hs⟩
    by_cases hi : i.val < 7
    · have hia : i.val < A.val := by omega
      have hin : i.val < N.val := by omega
      obtain ⟨lo, c, hr, hw⟩ := adc_spec out.val[i.val]! a.val[i.val]! carry
      obtain ⟨j, hj, hjv⟩ := wideNext i (by have := seven_le_usize; omega)
      have hs' := scan_write hs (i := i) (by simp) hin (lo := lo) (hi := c)
        (by simpa only [lowTerm, ite_eq_left hi, wideDigit, Array.getElem!_Nat_eq] using hw)
      simp only [arithmetic.fold_448_loop0.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_true, wideRead out i hin, wideRead a i hia, hr, bind_ok]
      change spec (Std.bind (out.update i lo) (fun out' =>
        Std.bind (i + 1#usize) (fun j' => ok (cont (out', c, j'))))) _
      rw [wideUpdate out i lo hin, bind_ok, hj, bind_ok, spec_ok]
      exact ⟨⟨by change j.val ≤ 7; omega, by simpa only [Prod.snd, hjv] using hs'⟩,
        by change 7 - j.val < 7 - i.val; omega⟩
    · simp only [arithmetic.fold_448_loop0.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_false, spec_ok]
      exact ⟨by omega, hs⟩
  · exact ⟨by decide, scan_start p _ _⟩

private theorem fold_high_loop_spec {A N : Std.Usize} {a : Std.Array Std.U64 A}
    {p out : Std.Array Std.U64 N} {carry : Std.U64} {i : Std.Usize} (hi : i.val = 7)
    (hn : 7 ≤ N.val) (hs : WideScan p (value p) (lowTerm a) 0 out carry i.val) :
    arithmetic.fold_448_loop1 out carry i ⦃ r =>
      value r = (value p + decode (digit a) 7) % radix ^ N.val ⦄ := by
  unfold arithmetic.fold_448_loop1
  apply loop.spec_decr_nat (fun (_, _, j) => N.val - j.val)
    (fun (out, carry, j) =>
      (7 ≤ j.val ∧ j.val ≤ N.val) ∧ WideScan p (value p) (lowTerm a) 0 out carry j.val)
  · rintro ⟨out', c, j⟩ ⟨⟨hjlo, hjhi⟩, hscan⟩
    by_cases hj : j.val < N.val
    · obtain ⟨lo, c', hr, hw⟩ := adc_spec out'.val[j.val]! 0#u64 c
      obtain ⟨j', hj', hjv⟩ := wideNext j (by have := usize_max N; omega)
      have hs' := scan_write hscan (i := j) (by simp) hj (lo := lo) (hi := c')
        (by simpa only [lowTerm, ite_eq_right (show ¬ j.val < 7 by omega), wideDigit,
          Array.getElem!_Nat_eq, show (0#u64 : U64).val = 0 from rfl] using hw)
      simp only [arithmetic.fold_448_loop1.body, usize_lt, hj, ite_true, wideRead out' j hj, hr, bind_ok]
      change spec (Std.bind (out'.update j lo) (fun out'' =>
        Std.bind (j + 1#usize) (fun j' => ok (cont (out'', c', j'))))) _
      rw [wideUpdate out' j lo hj, bind_ok, hj', bind_ok, spec_ok]
      exact ⟨⟨⟨by change 7 ≤ j'.val; omega, by change j'.val ≤ N.val; omega⟩,
        by simpa only [Prod.snd, hjv] using hs'⟩,
        by change N.val - j'.val < N.val - j.val; omega⟩
    · have he : j.val = N.val := by omega
      have heq := hscan.1
      simp only [he, Nat.zero_add, Nat.pow_zero, Nat.one_mul, decode_lowTerm a hn] at heq
      simp only [arithmetic.fold_448_loop1.body, usize_lt, hj, ite_false, spec_ok]
      change value out' = _
      rw [← heq, Nat.add_mul_mod_self_left]
      exact (Nat.mod_eq_of_lt (limbsValue_bound out')).symm
  · exact ⟨⟨by omega, by omega⟩, hs⟩

private def foldNat (n base d : Nat) : Nat := n % base + n / base * d

private theorem split_at_word {A : Std.Usize} (a : Std.Array Std.U64 A) {n : Nat}
    (h : 7 ≤ n) :
    let lo := decode (digit a) 7
    let hi := decode (fun j => digit a (7 + j)) (n - 7)
    lo = decode (digit a) n % radix ^ 7 ∧ hi = decode (digit a) n / radix ^ 7 := by
  have he : decode (digit a) n = decode (digit a) 7 +
      radix ^ 7 * decode (fun j => digit a (7 + j)) (n - 7) := by
    conv_lhs => rw [← Nat.add_sub_of_le h, decode_split]
  have hlo := prefix_lt a 7
  constructor
  · rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [he, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem arithmetic_mul_spec (a b : Std.Array U64 7#usize) :
    ∃ r, arithmetic.mul a b = ok r ∧ limbsValue r = limbsValue a * limbsValue b := by
  obtain ⟨r, hr, hv⟩ := wideExists
    (schoolbook_spec (N := 14#usize) 0#usize 7#usize a b (by decide) (by decide) (by decide))
  refine ⟨r, ?_, ?_⟩
  · simp only [arithmetic.mul, hr]
  · exact hv

private theorem fold_448_spec {A : Usize} (endIdx N : Usize) (a : Std.Array U64 A)
    (c : Std.Array U64 4#usize)
    (ha : 7 ≤ endIdx.val) (ha' : endIdx.val ≤ A.val)
    (hn : endIdx.val - 7 + 4 ≤ N.val) (hn₀ : 7 ≤ N.val)
    (hfit : foldNat (decode (digit a) endIdx.val) (radix ^ 7) (value c) < radix ^ N.val) :
    arithmetic.fold_448 endIdx N a c ⦃ r =>
      value r = foldNat (decode (digit a) endIdx.val) (radix ^ 7) (value c) ⦄ := by
  obtain ⟨p, hp, hpv⟩ := wideExists (schoolbook_spec (N := N) 7#usize endIdx a c ha ha' hn)
  obtain ⟨r, hr, hi, hs⟩ := wideExists (fold_low_loop_spec a p (ha.trans ha') hn₀)
  rcases r with ⟨out, carry, i⟩
  obtain ⟨result, he, hv⟩ := wideExists (fold_high_loop_spec hi hn₀ hs)
  obtain ⟨hlo, hhi⟩ := split_at_word a ha
  change value p = decode (fun j => digit a (7 + j)) (endIdx.val - 7) * value c at hpv
  rw [hhi] at hpv
  change value result = _ at hv
  rw [hpv, hlo, Nat.add_comm] at hv
  change value result = foldNat (decode (digit a) endIdx.val) (radix ^ 7) (value c) % radix ^ N.val at hv
  rw [Nat.mod_eq_of_lt hfit] at hv
  simp only [arithmetic.fold_448, hp, hr, bind_ok]
  change spec (arithmetic.fold_448_loop1 out carry i) _
  rw [he, spec_ok]
  exact hv

private def topTerm (high : U64) (c : Std.Array U64 4#usize) (i : Nat) : Nat :=
  if i < 4 then high.val * digit c i else 0

private theorem fold_top_loop0_spec (c : Std.Array U64 4#usize) (high : U64)
    (input : Std.Array U64 7#usize) :
    arithmetic.fold_top_loop0 c high input 0#u64 0#usize ⦃ r =>
      r.2.2.val = 4 ∧
        WideScan input (value input) (topTerm high c) 0 r.1 r.2.1 r.2.2.val ⦄ := by
  unfold arithmetic.fold_top_loop0
  apply loop.spec_decr_nat (fun (_, _, i) => 4 - i.val)
    (fun (out, carry, i) => i.val ≤ 4 ∧
      WideScan input (value input) (topTerm high c) 0 out carry i.val)
  · rintro ⟨out, carry, i⟩ ⟨hib, hs⟩
    by_cases hi : i.val < 4
    · have hi7 : i.val < (7#usize).val := by change i.val < 7; omega
      obtain ⟨lo, carry', hm, hv⟩ := mac_spec high c.val[i.val]! out.val[i.val]! carry
      obtain ⟨j, hj, hjv⟩ := wideNext i (by have := seven_le_usize; omega)
      have hs' := scan_write hs (i := i) (by simp) hi7 (lo := lo) (hi := carry')
        (by simpa only [topTerm, ite_eq_left hi, wideDigit, Array.getElem!_Nat_eq,
          Nat.add_comm (out.val[i.val]!).val] using hv)
      simp +zetaHave only [arithmetic.fold_top_loop0.body, usize_lt,
        show (4#usize).val = 4 from rfl, hi, ite_true, wideRead c i hi,
        bind_ok, wideRead out i hi7, hm, hj]
      change spec (Std.bind (out.update i lo) (fun out' =>
        ok (cont (out', carry', j)))) _
      rw [wideUpdate out i lo hi7, bind_ok, spec_ok]
      exact ⟨⟨by change j.val ≤ 4; omega, by simpa only [hjv] using hs'⟩,
        by change 4 - j.val < 4 - i.val; omega⟩
    · simp only [arithmetic.fold_top_loop0.body, usize_lt, show (4#usize).val = 4 from rfl,
        hi, ite_false, spec_ok]
      exact ⟨by omega, hs⟩
  · exact ⟨by decide, scan_start input _ _⟩

private theorem decode_topTerm (high : U64) (c : Std.Array U64 4#usize) :
    decode (topTerm high c) 7 = high.val * value c := by
  rw [show (7 : Nat) = 4 + 3 by decide, decode_split]
  have hlo : decode (topTerm high c) 4 = decode (fun i => high.val * digit c i) 4 :=
    decode_congr (fun i hi => ite_eq_left hi)
  have hhi : decode (fun j => topTerm high c (4 + j)) 3 = 0 :=
    (decode_congr (fun _ _ => ite_eq_right (by omega))).trans (decode_zero _)
  rw [hlo, hhi, Nat.mul_zero, Nat.add_zero, decode_mul]
  rfl

private theorem fold_top_loop1_spec {c : Std.Array U64 4#usize} {high : U64}
    {input out : Std.Array U64 7#usize} {carry : U64} {i : Usize}
    (hi : i.val = 4)
    (hs : WideScan input (value input) (topTerm high c) 0 out carry i.val) :
    arithmetic.fold_top_loop1 out carry i ⦃ r =>
      value r = (value input + high.val * value c) % radix ^ 7 ⦄ := by
  unfold arithmetic.fold_top_loop1
  apply loop.spec_decr_nat (fun (_, _, j) => 7 - j.val)
    (fun (out, carry, j) => (4 ≤ j.val ∧ j.val ≤ 7) ∧
      WideScan input (value input) (topTerm high c) 0 out carry j.val)
  · rintro ⟨out', carry', j⟩ ⟨⟨hjlo, hjhi⟩, hscan⟩
    by_cases hj : j.val < 7
    · obtain ⟨lo, c', ha, hv⟩ := adc_spec out'.val[j.val]! 0#u64 carry'
      obtain ⟨j', hj', hjv⟩ := wideNext j (by have := seven_le_usize; omega)
      have hs' := scan_write hscan (i := j) (by simp) hj (lo := lo) (hi := c')
        (by simpa only [topTerm, ite_eq_right (show ¬ j.val < 4 by omega), Prod.snd, wideDigit,
          Array.getElem!_Nat_eq, show (0#u64 : U64).val = 0 from rfl] using hv)
      simp +zetaHave only [arithmetic.fold_top_loop1.body, usize_lt,
        show (7#usize).val = 7 from rfl, hj, ite_true,
        bind_ok, wideRead out' j hj, ha, hj']
      change spec (Std.bind (out'.update j lo) (fun out'' =>
        ok (cont (out'', c', j')))) _
      rw [wideUpdate out' j lo hj, bind_ok, spec_ok]
      exact ⟨⟨⟨by change 4 ≤ j'.val; omega, by change j'.val ≤ 7; omega⟩,
        by simpa only [hjv] using hs'⟩, by change 7 - j'.val < 7 - j.val; omega⟩
    · have he : j.val = 7 := by omega
      have hsum := hscan.1
      simp only [he, Nat.zero_add, Nat.pow_zero, Nat.one_mul, decode_topTerm] at hsum
      simp only [arithmetic.fold_top_loop1.body, usize_lt, show (7#usize).val = 7 from rfl,
        hj, ite_false, spec_ok]
      change value out' = _
      rw [← hsum, Nat.add_mul_mod_self_left]
      exact (Nat.mod_eq_of_lt (show value out' < radix^7 from limbsValue_bound out')).symm
  · exact ⟨⟨by omega, by omega⟩, hs⟩

private theorem foldNat_lt (n base d k : Nat) (hbase : 0 < base)
    (hn : n < base * k) :
    foldNat n base d < base + k * d :=
  Nat.add_lt_add_of_lt_of_le (Nat.mod_lt _ hbase)
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.div_lt_of_lt_mul hn)))

private theorem foldNat_mod (n base d order k : Nat) (hbase : k * order + d = base) :
    foldNat n base d % order = n % order := by
  have he : foldNat n base d + order * (k * (n / base)) = n := by
    calc
      _ = n % base + (k * order + d) * (n / base) := by unfold foldNat; ring
      _ = n := by rw [hbase, Nat.mod_add_div]
  rw [← Nat.add_mul_mod_self_left (foldNat n base d) order (k * (n / base)), he]

private def clipped {N : Usize} (a : Std.Array U64 N) (mask : U64) : Std.Array U64 7#usize :=
  Std.Array.make 7#usize [a.val[0]!, a.val[1]!, a.val[2]!, a.val[3]!, a.val[4]!, a.val[5]!,
    a.val[6]! &&& mask]

private theorem clip_value {N : Usize} (a : Std.Array U64 N) (mask : U64)
    (bits : Nat) (hm : mask.val = 2^bits - 1) :
    value (clipped a mask) = decode (digit a) 6 + radix ^ 6 * (digit a 6 % 2^bits) := by
  change decode (digit (clipped a mask)) (6+1) = _
  rw [wideDigits_succ]
  have hlo : decode (digit (clipped a mask)) 6 = decode (digit a) 6 := by
    apply decode_congr
    intro i hi
    change (clipped a mask)[i]!.val = a[i]!.val
    simp only [clipped, Array.getElem!_Nat_eq]
    interval_cases i <;> rfl
  rw [hlo]
  have htop : digit (clipped a mask) 6 = digit a 6 &&& mask.val := by
    simp only [wideDigit, clipped, Array.getElem!_Nat_eq]
    change (a.val[6]! &&& mask).val = a.val[6]!.val &&& mask.val
    exact UScalar.val_and _ _
  rw [htop, hm, Nat.and_two_pow_sub_one_eq_mod]

-- The high word must fit in the vacant top bits of the merged word.
private theorem fold_top_spec {N : Usize} (bits : Usize) (a : Std.Array U64 N)
    (highWord : U64) (c : Std.Array U64 4#usize) (m : Std.Array U64 7#usize)
    (hbits : bits.val = 28 ∨ bits.val = 30) (ha : 7 ≤ N.val)
    (hhighWord : highWord.val < 2^bits.val)
    (hmod : value m + value c = 2^(384+bits.val))
    (hc : value c < 2^208)
    (hinput : decode (digit a) 7 + radix^7 * highWord.val < 2^449) :
    arithmetic.fold_top bits a highWord c m ⦃ r =>
      value r = (decode (digit a) 7 + radix^7 * highWord.val) % value m ⦄ := by
  let input := decode (digit a) 7 + radix^7 * highWord.val
  let base := 2^(384+bits.val)
  have hb : bits.val < 64 := by omega
  have hsize : U64.size = radix := by
    rw [← UScalar.size_UScalarTyU64, UScalar.size_def]
    decide
  obtain ⟨u, hu, huv, _⟩ := wideExists (U64.ShiftRight_spec a.val[6]! bits hb)
  have hu6 : a.val[(6#usize).val]! >>> bits = ok u := hu
  obtain ⟨invBits, hi, hiv, _⟩ :=
    wideExists (Usize.sub_spec (x := 64#usize) (y := bits) (by change bits.val ≤ 64; omega))
  have hiv' : invBits.val = 64 - bits.val := hiv
  have hib : invBits.val < 64 := by omega
  have hpow : 2^bits.val * 2^invBits.val = radix := by
    rw [← Nat.pow_add, show bits.val + invBits.val = 64 by omega]
  obtain ⟨v, hv, hvv, _⟩ := wideExists (U64.ShiftLeft_spec highWord invBits hib)
  have hprod : highWord.val * 2^invBits.val < radix := by
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right hhighWord (Nat.two_pow_pos _)
  rw [Nat.shiftLeft_eq, hsize, Nat.mod_eq_of_lt hprod] at hvv
  rw [Nat.shiftRight_eq_div_pow] at huv
  have hu' : u.val < 2^invBits.val := by
    rw [huv]
    apply Nat.div_lt_of_lt_mul
    rw [hpow]
    exact limb_lt _
  let high := u ||| v
  have hhigh : high.val = highWord.val * 2^invBits.val + digit a 6 / 2^bits.val := by
    change (UScalar.or u v).val = _
    rw [show (UScalar.or u v).val = u.val ||| v.val from rfl, Nat.or_comm, hvv,
      Nat.mul_comm highWord.val, ← Nat.two_pow_add_eq_or_of_lt hu', huv,
      Nat.mul_comm (2^invBits.val)]
    simp only [wideDigit, Array.getElem!_Nat_eq]
  obtain ⟨shifted, hshifted, hshiftedv, _⟩ := wideExists (U64.ShiftLeft_spec 1#u64 bits hb)
  have hshiftlt : 2^bits.val < radix := by
    exact Nat.pow_lt_pow_right (by decide) hb
  have hshiftval : shifted.val = 2^bits.val := by
    rw [hshiftedv, Nat.shiftLeft_eq, hsize, show (1#u64 : U64).val = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt hshiftlt
  obtain ⟨mask, hmask, hmaskv, _⟩ :=
    wideExists (U64.sub_spec (x := shifted) (y := 1#u64) (by rw [hshiftval]; exact Nat.two_pow_pos _))
  change mask.val = shifted.val - 1 at hmaskv
  rw [hshiftval] at hmaskv
  let low := clipped a mask
  have hlow := clip_value a mask bits.val hmaskv
  have hbase : base = radix^6 * 2^bits.val := by
    unfold base
    rw [Nat.pow_add, show (2 : Nat)^384 = radix^6 from by decide]
  have hhighBase : base * 2^invBits.val = radix^7 := by
    rw [hbase, Nat.mul_assoc, hpow]
    exact (Nat.pow_succ radix 6).symm
  have hsum : radix^6 * digit a 6 =
      radix^6 * (digit a 6 % 2^bits.val) + base * (digit a 6 / 2^bits.val) := by
    rw [hbase, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
  have hhighTerm : base * (highWord.val * 2^invBits.val) = radix^7 * highWord.val := by
    rw [Nat.mul_comm highWord.val, ← Nat.mul_assoc, hhighBase]
  have hprefix : decode (digit a) 7 = decode (digit a) 6 + radix^6 * digit a 6 :=
    wideDigits_succ _ _
  have heq : input = value low + base * high.val := by
    unfold input low
    rw [hprefix, hlow, hhigh, Nat.mul_add, hhighTerm, hsum]
    ac_rfl
  have hlo : value low < base := by
    rw [show value low = _ from hlow, hbase]
    have hp := prefix_lt a 6
    have ht := Nat.mod_lt (digit a 6) (Nat.two_pow_pos bits.val)
    have hm := Nat.mul_le_mul_left (radix^6) (Nat.succ_le_of_lt ht)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hm
    omega
  have hrem : value low = input % base := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hquot : high.val = input / base := by
    rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hm : 0 < value m := by
    rcases hbits with h | h <;> rw [h] at hmod <;> omega
  have hbound : base * 2^37 ≥ 2^449 := by
    unfold base
    rcases hbits with h | h <;> rw [h] <;> decide
  have hfit : foldNat input base (value c) < 2 * value m := by
    refine (foldNat_lt _ _ _ (2^37) (Nat.two_pow_pos _) (hinput.trans_le hbound)).trans_le ?_
    have hc' := Nat.mul_le_mul_left (2^37) (Nat.le_of_lt hc)
    rcases hbits with h | h <;> rw [h] at hmod ⊢ <;> omega
  have hfit' : foldNat input base (value c) < radix^7 := by
    refine hfit.trans_le ?_
    rcases hbits with h | h <;> rw [h] at hmod <;> omega
  obtain ⟨part, hpart, hparti, hparts⟩ :=
    wideExists (fold_top_loop0_spec c high low)
  rcases part with ⟨out, carry, i⟩
  obtain ⟨folded, hf, hfv⟩ := wideExists (fold_top_loop1_spec hparti hparts)
  change value folded = _ at hfv
  rw [hrem, hquot] at hfv
  change value folded = foldNat input base (value c) % radix^7 at hfv
  rw [Nat.mod_eq_of_lt hfit'] at hfv
  obtain ⟨r, hr, hrv⟩ := arith_subtract_modulus_spec folded m hm (hfv ▸ hfit)
  have hred : value r = input % value m := by
    rw [hrv, hfv]
    apply foldNat_mod _ _ _ _ 1
    simpa only [Nat.one_mul] using hmod
  simp +zetaHave only [arithmetic.fold_top, lift, bind_ok,
    wideRead a 0#usize (by change 0 < N.val; omega),
    wideRead a 1#usize (by change 1 < N.val; omega),
    wideRead a 2#usize (by change 2 < N.val; omega),
    wideRead a 3#usize (by change 3 < N.val; omega),
    wideRead a 4#usize (by change 4 < N.val; omega),
    wideRead a 5#usize (by change 5 < N.val; omega),
    wideRead a 6#usize (by change 6 < N.val; omega), hu6, hi, hv, hshifted, hmask]
  change spec (do
    let (out, carry, i) ← arithmetic.fold_top_loop0 c high low 0#u64 0#usize
    let folded ← arithmetic.fold_top_loop1 out carry i
    arithmetic.subtract_modulus folded m) _
  rw [hpart]
  simp only [bind_ok]
  change spec (Std.bind (arithmetic.fold_top_loop1 out carry i)
    (fun folded => arithmetic.subtract_modulus folded m)) _
  rw [hf, bind_ok, hr, spec_ok]
  exact hred

theorem arithmetic_reduce_narrow_spec (bits : Usize) (a : Std.Array U64 7#usize)
    (c : Std.Array U64 4#usize) (m : Std.Array U64 7#usize)
    (hbits : bits.val = 28 ∨ bits.val = 30)
    (hmod : limbsValue m + limbsValue c = 2^(384+bits.val)) (hc : limbsValue c < 2^208) :
    ∃ r, arithmetic.reduce_narrow bits a c m = ok r ∧ limbsValue r = limbsValue a % limbsValue m := by
  have ha := prefix_lt a 7
  obtain ⟨r, hr, hv⟩ := wideExists (fold_top_spec bits a 0#u64 c m hbits (by decide)
    (Nat.two_pow_pos _) hmod hc (by change decode (digit a) 7 + radix^7 * 0 < 2^449; omega))
  change value r = (value a + radix^7 * (0#u64 : U64).val) % value m at hv
  exact ⟨r, hr, by simpa only [show (0#u64).val = 0 from rfl, Nat.mul_zero, Nat.add_zero] using hv⟩

private theorem radix_seven : radix^7 = 2^448 := by decide

private theorem radix_thirteen : radix^13 = 2^832 := by decide

theorem arithmetic_reduce_wide_spec (bits : Usize) (a : Std.Array U64 14#usize)
    (c wideC : Std.Array U64 4#usize) (m : Std.Array U64 7#usize)
    (hbits : bits.val = 28 ∨ bits.val = 30)
    (hmod : limbsValue m + limbsValue c = 2^(384+bits.val)) (hc : limbsValue c < 2^208)
    (hwide : limbsValue wideC = 2^(64-bits.val)*limbsValue c) (htop : a[13]!.val = 0) :
    ∃ r, arithmetic.reduce_wide bits a c wideC m = ok r ∧
      limbsValue r = limbsValue a % limbsValue m := by
  let input := decode (digit a) 13
  let n₁ := foldNat input (radix^7) (value wideC)
  let n₂ := foldNat n₁ (radix^7) (value wideC)
  have hin : value a = input := by
    have expand : value a = decode (digit a) 13 + radix^13 * digit a 13 := limbPrefix_succ a 13
    rw [expand, show digit a 13 = 0 from htop, Nat.mul_zero, Nat.add_zero]
  have hw : value wideC < 2^244 := by
    rw [hwide]
    have hscale : 2^(64-bits.val) ≤ 2^36 := by
      rcases hbits with h | h
      · rw [h]
      · rw [h]
        decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hscale)
      (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 2^36))
  have hn : input < radix^7 * 2^384 := by
    rw [radix_seven, ← Nat.pow_add, show 448 + 384 = 832 from rfl, ← radix_thirteen]
    exact prefix_lt a 13
  have hn₁ : n₁ < 2^629 := by
    have h := foldNat_lt input (radix^7) (value wideC) (2^384) (by decide) hn
    have hw' := Nat.mul_le_mul_left (2^384) (Nat.le_of_lt hw)
    change n₁ < _ at h
    omega
  have hn₂ : n₂ < 2^449 := by
    have h₁ : n₁ < radix^7 * 2^181 := by
      simpa only [radix_seven, ← Nat.pow_add] using hn₁
    have h := foldNat_lt n₁ (radix^7) (value wideC) (2^181) (by decide) h₁
    have hw' := Nat.mul_le_mul_left (2^181) (Nat.le_of_lt hw)
    change n₂ < _ at h
    omega
  obtain ⟨first, hf, hfv⟩ := wideExists
    (fold_448_spec 13#usize 10#usize a wideC (by decide) (by decide) (by decide) (by decide)
      (hn₁.trans_le (by decide : 2^629 ≤ radix^(10#usize).val)))
  change value first = n₁ at hfv
  obtain ⟨second, hs, hsv⟩ := wideExists
    (fold_448_spec 10#usize 8#usize first wideC (by decide) (by decide) (by decide) (by decide)
      (by change foldNat (value first) _ _ < _; rw [hfv]
          exact hn₂.trans_le (by decide : 2^449 ≤ radix^(8#usize).val)))
  have hv : value second = n₂ := by
    change value second = foldNat (value first) (radix^7) (value wideC) at hsv
    rw [hfv] at hsv
    exact hsv
  have he : decode (digit second) 7 + radix^7 * digit second 7 = value second :=
    (wideDigits_succ _ _).symm
  have hword : digit second 7 = (second.val[7]!).val :=
    congrArg UScalar.val (Array.getElem!_Nat_eq second 7)
  have hhi : (second.val[7]!).val < 2^bits.val := by
    rw [← hword]
    have h : decode (digit second) 7 + radix^7 * digit second 7 < 2^449 := by
      rwa [he, hv]
    rw [radix_seven] at h
    rcases hbits with hb | hb <;> rw [hb] <;> omega
  obtain ⟨r, hr, hrv⟩ := wideExists
    (fold_top_spec bits second second.val[7]! c m hbits (by decide) hhi hmod hc
      (by
        rw [← hword, he, hv]
        exact hn₂))
  have hfold : ∀ x, foldNat x (radix^7) (value wideC) % value m = x % value m := by
    intro x
    apply foldNat_mod _ _ _ _ (2^(64-bits.val))
    rw [hwide, ← Nat.mul_add, hmod, ← Nat.pow_add]
    rcases hbits with hb | hb <;> rw [hb] <;> decide
  refine ⟨r, ?_, ?_⟩
  · simp +zetaHave only [arithmetic.reduce_wide, hf, hs, bind_ok,
      wideRead second 7#usize (by decide)]
    exact hr
  · change limbsValue r = _ at hrv
    have e : limbsValue r = (decode (digit second) 7 + radix^7 * digit second 7) % value m := by
      rw [hword]
      exact hrv
    rw [e, he, hv]
    change foldNat n₁ (radix^7) (value wideC) % value m = _
    rw [hfold]
    change foldNat input (radix^7) (value wideC) % value m = _
    rw [hfold, hin]

end WideArithmetic

export WideArithmetic (arithmetic_mul_spec arithmetic_reduce_narrow_spec arithmetic_reduce_wide_spec)

end Liquidus416Core.FieldProofs
