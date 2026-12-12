import Liquidus416Core.FieldProofs

/-! Fixed-window exponentiation, field inversion, square ratios, and batch inversion. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open liquidus416
open liquidus416.field (FieldElement)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 1024

namespace Liquidus416Core.FieldProofs

open Lean.Grind (Semiring Field)
open Solidus416Math.ECPP (pow_times)

private theorem field_usize_capacity : 2^32 ≤ 2^UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) System.Platform.le_numBits

private theorem field_cast_to_usize (x : U64) (i : Usize) (h : x.val = i.val) :
    UScalar.cast .Usize x = i := by
  apply UScalar.eq_of_val_eq
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [h]
    exact i.bv.isLt
  exact (UScalar.cast_val_mod_pow_of_inBounds_eq .Usize x hx).trans h

private def FieldPowerTable (a : FieldElement) (powers : Array FieldElement 16#usize)
    (endIndex : Nat) : Prop :=
  ∀ j < endIndex, ValidRust powers[j]! ∧ toField powers[j]! = toField a ^ j

private theorem field_power_table_loop (a : FieldElement) (ha : ValidRust a)
    (powers : Array FieldElement 16#usize) (i : Usize)
    (hi : 1 ≤ i.val) (hib : i.val ≤ 16)
    (ht : FieldPowerTable a powers i.val) :
    ∃ out, FieldElement.pow_p_minus_5_div_8_loop0 a powers i = ok out ∧
      FieldPowerTable a out 16 := by
  unfold FieldElement.pow_p_minus_5_div_8_loop0
  generalize hm : 16 - i.val = m
  induction m generalizing i powers with
  | zero =>
    have stop : ¬ i < 16#usize := by change ¬ i.val < 16; omega
    have hEnd : i.val = 16 := by omega
    exact ⟨powers, loop_last (by
      simp only [FieldElement.pow_p_minus_5_div_8_loop0.body, stop, ite_false]),
      hEnd ▸ ht⟩
  | succ m ih =>
    have hib' : i.val < 16 := by omega
    let k := Usize.ofNatCore (i.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hk : k.val = i.val - 1 := rfl
    have ek : i - 1#usize = ok k := sub_ok _ _ hi
    have hkb : k.val < 16 := by omega
    obtain ⟨hb, nb⟩ := ht k.val (by omega)
    obtain ⟨prod, ep, hp, np⟩ := rust_mul_spec powers[k.val]! a hb ha
    have hnext : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
      Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ 16)
        (Nat.lt_of_lt_of_le (by decide : 16 < 2^32) field_usize_capacity)
    let next : Usize := UScalar.ofNatCore (i.val + 1) hnext
    have hnext' : next.val = i.val + 1 := rfl
    have enext : i + 1#usize = ok next := add_ok _ _ hnext
    let powers' := powers.set i prod
    have ht' : FieldPowerTable a powers' next.val := by
      intro j hj
      by_cases h : i.val = j
      · have hj16 : j < 16 := by omega
        rw [show powers'[j]! = prod from read_set powers i prod j h hj16]
        refine ⟨hp, ?_⟩
        rw [np, nb, ← Semiring.pow_succ, show k.val + 1 = j by omega]
      · rw [Array.getElem!_Nat_set_ne powers i j prod h]
        exact ht j (by omega)
    obtain ⟨out, eout, hout⟩ := ih powers' next (by omega) (by omega) ht' (by omega)
    refine ⟨out, loop_next (y := (powers', next)) ?_ eout, hout⟩
    simp only [FieldElement.pow_p_minus_5_div_8_loop0.body,
      show i < 16#usize from hib', ite_true, bind_ok, ek, index_ok powers k hkb, ep]
    change (do
      let a' ← Array.update powers i prod
      let j ← i + 1#usize
      ok (cont (a', j))) = _
    simp only [update_ok powers i prod hib', enext, bind_tc_ok, powers']

private theorem field_i32_succ (j next : I32) (h : j.val + 1 = next.val)
    (hb : IScalar.check_bounds .I32 (j.val + 1)) : j + 1#i32 = ok next := by
  change IScalar.tryMk .I32 (j.val + 1) = _
  simp only [IScalar.tryMk, IScalar.tryMkOpt, dite_eq_left hb, Result.ofOption]
  apply congrArg Result.ok
  apply IScalar.eq_of_val_eq
  exact (IScalar.ofInt_val_eq _).trans h

private theorem square_loop_spec (n i : Usize) (a : FieldElement)
    (hi : i.val ≤ n.val) (ha : ValidRust a) :
    ∃ r, FieldElement.square_n_loop n a i = ok r ∧ ValidRust r ∧
      toField r = toField a ^ (2 ^ (n.val - i.val)) := by
  unfold FieldElement.square_n_loop
  generalize hm : n.val - i.val = m
  induction m generalizing i a with
  | zero =>
    have stop : ¬ i < n := by change ¬ i.val < n.val; omega
    exact ⟨a, loop_last (by simp only [FieldElement.square_n_loop.body, stop, ite_false]), ha, by
      rw [Nat.pow_zero, Semiring.pow_one]⟩
  | succ m ih =>
    have ilt : i.val < n.val := by omega
    have bound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
      Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ n.val) n.bv.isLt
    let j : Usize := UScalar.ofNatCore (i.val + 1) bound
    have jv : j.val = i.val + 1 := rfl
    obtain ⟨s, es, hs, ls⟩ := rust_square_spec a ha
    obtain ⟨r, er, hr, lr⟩ := ih j s (by omega) hs (by omega)
    refine ⟨r, loop_next (y := (s, j)) ?_ er, hr, ?_⟩
    · simp only [FieldElement.square_n_loop.body, show i < n from ilt, ite_true, es, bind_ok, add_ok i 1#usize bound, j]
      rfl
    · rw [lr, ls, ← pow_times, Nat.pow_succ, Nat.mul_comm]

private theorem rust_square_n_spec (a : FieldElement) (n : Usize) (ha : ValidRust a) :
    ∃ r, FieldElement.square_n a n = ok r ∧ ValidRust r ∧
      toField r = toField a ^ (2 ^ n.val) := by
  obtain ⟨r, er, hv, hn⟩ := square_loop_spec n 0#usize a (Nat.zero_le _) ha
  exact ⟨r, by simp only [FieldElement.square_n, er], hv, hn⟩

private abbrev fieldWindowExponent : Nat := (p - 5) / 8

private def fieldWindowIndex (k : Fin 53) : Usize :=
  Usize.ofNat (4 * k.val) (by
    have hk := k.isLt
    change 4 * k.val ≤ 4294967295
    omega)

private def fieldNibbleIndex (k : Nat) : Usize :=
  Usize.ofNat (fieldWindowExponent / 16^k % 16)
    (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (by decide : 16 ≤ 4294967295))

private theorem field_exponent_words : limbsValue field.P_MINUS_5_DIV_8 = fieldWindowExponent := by
  rw [field.P_MINUS_5_DIV_8.eq_def]
  decide +kernel

private theorem limb_digit (a : Array U64 7#usize) (j : Nat) (hj : j < 7) :
    limbsValue a / B^j % B = a[j]!.val := by
  have split := leDigits_append B j (7-j) (fun i => a[i]!.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hj)] at split
  have quotient : limbsValue a / B^j = leDigits B (7-j) (fun i => a[j+i]!.val) := by
    change leDigits B 7 (fun i => a[i]!.val) / B^j = _
    have low : leDigits B j (fun i => a[i]!.val) < B^j := limbPrefix_bound a j
    rw [split, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt low, Nat.zero_add]
  rw [quotient]
  cases h : 7-j with
  | zero => omega
  | succ count =>
    change (a[j]!.val + B * leDigits B count _) % B = _
    have digitBound : a[j]!.val < B := a[j]!.bv.isLt
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt digitBound]

private theorem field_nibble_mass (k : Fin 52) :
    (field.P_MINUS_5_DIV_8[(4 * k.val) / 64]!).val / 2^((4 * k.val) % 64) % 16 =
      fieldWindowExponent / 16^k.val % 16 := by
  let j := (4*k.val) / 64
  let offset := (4*k.val) % 64
  let quotient := limbsValue field.P_MINUS_5_DIV_8 / B^j
  have kBound := k.isLt
  have hj : j < 7 := by dsimp only [j]; omega
  have parts : 64*j + offset = 4*k.val := Nat.div_add_mod (4*k.val) 64
  have aligned : offset = 4*(k.val % 16) := Nat.mul_mod_mul_left 4 k.val 16
  have room : offset ≤ 60 := by
    have small := Nat.mod_lt k.val (by decide : 0 < 16)
    omega
  have radix : B = 2^offset * (16 * 2^(60-offset)) := by
    change (2 : Nat)^64 = _
    rw [show (16 : Nat) = 2^4 from rfl, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have scale : B^j * 2^offset = 16^k.val := by
    change ((2 : Nat)^64)^j * 2^offset = (2^4)^k.val
    rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
    exact congrArg ((2 : Nat) ^ ·) parts
  have digit : field.P_MINUS_5_DIV_8[j]!.val = quotient % B :=
    (limb_digit field.P_MINUS_5_DIV_8 j hj).symm
  change field.P_MINUS_5_DIV_8[j]!.val / 2^offset % 16 = _
  rw [digit]
  have step : (quotient % B) / 2^offset % 16 = quotient / 2^offset % 16 := by
    rw [radix, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rw [step]
  change ((limbsValue field.P_MINUS_5_DIV_8 / B^j) / 2^offset) % 16 = _
  rw [Nat.div_div_eq_div_mul, scale, field_exponent_words]

private theorem field_nibble_certificate (k : Fin 52) :
    let i := fieldWindowIndex ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    ∃ w : Usize, ∃ s : U64,
      i >>> 6#i32 = ok w ∧
      field.P_MINUS_5_DIV_8.index_usize w = ok field.P_MINUS_5_DIV_8[w.val]! ∧
      field.P_MINUS_5_DIV_8[w.val]! >>> (i &&& 63#usize) = ok s ∧
      UScalar.cast .Usize (s &&& 15#u64) = fieldNibbleIndex k.val := by
  let i := fieldWindowIndex ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let w : Usize := UScalar.mk (i.bv >>> (6 : Nat))
  let off := i &&& 63#usize
  let word := field.P_MINUS_5_DIV_8[w.val]!
  let s : U64 := UScalar.mk (word.bv >>> off.val)
  change ∃ w' : Usize, ∃ s' : U64,
    i >>> 6#i32 = ok w' ∧
    field.P_MINUS_5_DIV_8.index_usize w' = ok field.P_MINUS_5_DIV_8[w'.val]! ∧
    field.P_MINUS_5_DIV_8[w'.val]! >>> off = ok s' ∧
    UScalar.cast .Usize (s' &&& 15#u64) = fieldNibbleIndex k.val
  have hw : w.val = (4 * k.val) / 64 := shifted_val i 6
  have hwBound : w.val < (7#usize).val := by
    change w.val < 7
    rw [hw]
    have hk := k.isLt
    omega
  have hoff : off.val = (4 * k.val) % 64 := Nat.and_two_pow_sub_one_eq_mod i.val 6
  have hoffBound : off.val < UScalarTy.U64.numBits := by
    change off.val < 64
    rw [hoff]
    exact Nat.mod_lt _ (by decide)
  have hshift : (6#i32 : I32).toNat < UScalarTy.Usize.numBits :=
    Nat.lt_of_lt_of_le (by decide : 6 < 32) System.Platform.le_numBits
  refine ⟨w, s, shr_signed i 6#i32 (by decide) hshift, index_ok _ w hwBound,
    shr_unsigned word off hoffBound, field_cast_to_usize _ _ ?_⟩
  have hmask : (s &&& 15#u64).val = s.val % 16 := Nat.and_two_pow_sub_one_eq_mod s.val 4
  rw [hmask, show s.val = word.val / 2^off.val from shifted_val word off.val, hoff]
  change (field.P_MINUS_5_DIV_8[w.val]!).val / 2^((4 * k.val) % 64) % 16 =
    fieldWindowExponent / 16^k.val % 16
  rw [hw]
  exact field_nibble_mass k

private theorem field_window_index_previous (k : Fin 52) :
    fieldWindowIndex ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ - 4#usize =
      ok (fieldWindowIndex ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) := by
  have hi : (4#usize : Usize).val ≤
      (fieldWindowIndex ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩).val := by
    change 4 ≤ 4 * (k.val + 1)
    omega
  rw [sub_ok _ _ hi]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change 4 * (k.val + 1) - 4 = 4 * k.val
  omega

private theorem field_nibble_step (k : Nat) :
    fieldWindowExponent / 16^k = (fieldWindowExponent / 16^(k+1)) * 16 +
      (fieldNibbleIndex k).val := by
  change fieldWindowExponent / 16^k = (fieldWindowExponent / 16^(k+1)) * 16 +
    fieldWindowExponent / 16^k % 16
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod']

private theorem field_window_loop (a : FieldElement) (table : Array FieldElement 16#usize)
    (ht : FieldPowerTable a table 16) (k : Nat) (hk : k < 53)
    (r : FieldElement) (hr : ValidRust r)
    (nr : toField r = toField a ^ (fieldWindowExponent / 16^k)) :
    ∃ out, FieldElement.pow_p_minus_5_div_8_loop1 r table (fieldWindowIndex ⟨k, hk⟩) =
      ok out ∧ ValidRust out ∧ toField out = toField a ^ fieldWindowExponent := by
  unfold FieldElement.pow_p_minus_5_div_8_loop1
  induction k generalizing r with
  | zero =>
    exact ⟨r, loop_last (by
      change FieldElement.pow_p_minus_5_div_8_loop1.body table r 0#usize = _
      simp only [FieldElement.pow_p_minus_5_div_8_loop1.body, bne_self_eq_false,
        Bool.false_eq_true, ite_false]), hr, by simpa only [Nat.pow_zero, Nat.div_one] using nr⟩
  | succ k ih =>
    let index : Fin 52 := ⟨k, by omega⟩
    let j := fieldWindowIndex ⟨k, by omega⟩
    let digit := fieldNibbleIndex k
    have hj : fieldWindowIndex ⟨k + 1, hk⟩ - 4#usize = ok j :=
      field_window_index_previous index
    obtain ⟨w, shift, ew, eword, eshift, edigit⟩ := field_nibble_certificate index
    have hdb : digit.val < 16 := Nat.mod_lt _ (by decide)
    have cond : (fieldWindowIndex ⟨k+1, hk⟩ != 0#usize) = true := by
      apply bne_iff_ne.mpr
      intro h
      have hval := congrArg UScalar.val h
      change 4 * (k + 1) = 0 at hval
      omega
    obtain ⟨s, es, hs, ns⟩ := rust_square_n_spec r 4#usize hr
    obtain ⟨hdv, nd⟩ := ht digit.val hdb
    obtain ⟨p', ep, hp, np⟩ := rust_mul_spec s table[digit.val]! hs hdv
    have np' : toField p' = toField a ^ (fieldWindowExponent / 16^k) := by
      rw [np, ns, nr, ← pow_times, nd, ← Semiring.pow_add]
      exact congrArg (fun e : Nat => toField a ^ e) (field_nibble_step k).symm
    obtain ⟨out, eout, hout, nout⟩ := ih (by omega) p' hp np'
    refine ⟨out, loop_next (y := (p', j)) ?_ eout, hout, nout⟩
    simp only [FieldElement.pow_p_minus_5_div_8_loop1.body, cond, ite_true, hj, es, lift, bind_ok]
    change (do
      let wordIndex ← j >>> 6#i32
      let word ← field.P_MINUS_5_DIV_8.index_usize wordIndex
      let shifted ← word >>> (j &&& 63#usize)
      let elem ← table.index_usize (UScalar.cast .Usize (shifted &&& 15#u64))
      let product ← s.mul elem
      ok (cont (product, j))) = _
    change j >>> 6#i32 = ok w at ew
    change field.P_MINUS_5_DIV_8[w.val]! >>> (j &&& 63#usize) = ok shift at eshift
    change UScalar.cast .Usize (shift &&& 15#u64) = digit at edigit
    simp only [ew, bind_tc_ok, eword, eshift, edigit, index_ok table digit hdb, ep]

theorem rust_pow_p_minus_5_div_8_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.pow_p_minus_5_div_8 a = ok r ∧ ValidRust r ∧
      toField r = toField a ^ ((p - 5) / 8) := by
  obtain ⟨s1, es1, hs1, ns1⟩ := rust_square_spec a ha
  obtain ⟨x2, e2, h2, n2⟩ := rust_mul_spec s1 a hs1 ha
  obtain ⟨s2, es2, hs2, ns2⟩ := rust_square_spec x2 h2
  obtain ⟨x3, e3, h3, n3⟩ := rust_mul_spec s2 a hs2 ha
  obtain ⟨s3, es3, hs3, ns3⟩ := rust_square_n_spec x3 2#usize h3
  obtain ⟨x5, e5, h5, n5⟩ := rust_mul_spec s3 x2 hs3 h2
  obtain ⟨s5, es5, hs5, ns5⟩ := rust_square_n_spec x5 5#usize h5
  obtain ⟨x10, e10, h10, n10⟩ := rust_mul_spec s5 x5 hs5 h5
  obtain ⟨s10, es10, hs10, ns10⟩ := rust_square_n_spec x10 10#usize h10
  obtain ⟨x20, e20, h20, n20⟩ := rust_mul_spec s10 x10 hs10 h10
  obtain ⟨s20, es20, hs20, ns20⟩ := rust_square_n_spec x20 5#usize h20
  obtain ⟨x25, e25, h25, n25⟩ := rust_mul_spec s20 x5 hs20 h5
  obtain ⟨s25, es25, hs25, ns25⟩ := rust_square_n_spec x25 25#usize h25
  obtain ⟨x50, e50, h50, n50⟩ := rust_mul_spec s25 x25 hs25 h25
  obtain ⟨s50, es50, hs50, ns50⟩ := rust_square_n_spec x50 50#usize h50
  obtain ⟨x100, e100, h100, n100⟩ := rust_mul_spec s50 x50 hs50 h50
  obtain ⟨s100, es100, hs100, ns100⟩ := rust_square_n_spec x100 100#usize h100
  obtain ⟨x200, e200, h200, n200⟩ := rust_mul_spec s100 x100 hs100 h100
  obtain ⟨s200, es200, hs200, ns200⟩ := rust_square_n_spec x200 3#usize h200
  obtain ⟨x203, e203, h203, n203⟩ := rust_mul_spec s200 x3 hs200 h3
  have nStart : toField x203 = toField a ^ (fieldWindowExponent / 16^52) := by
    have append (x : F) (j n k : Nat) : (x^j)^n * x^k = x^(j*n+k) := by
      rw [← pow_times, Semiring.pow_add]
    have appendBase (x : F) (j : Nat) : (x^j)^2 * x = x^(j*2+1) :=
      (congrArg (· * x) (pow_times x j 2).symm).trans (Semiring.pow_succ x (j*2)).symm
    have mulBase (x : F) (j : Nat) : x^j * x = x^(j+1) := (Semiring.pow_succ x j).symm
    rw [n203, ns200, n200, ns100, n100, ns50, n50, ns25, n25, ns20, n20, ns10,
      n10, ns5, n5, ns3, n3, ns2, n2, ns1]
    simp only [appendBase, append, mulBase]
    congr 1
  obtain ⟨one, eo, ho, no⟩ := rust_one_spec
  let table := Array.repeat 16#usize one
  let initial := table.set 1#usize a
  have start : FieldPowerTable a initial (2#usize).val := by
    intro j hj
    change j < 2 at hj
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl
    · rw [Array.getElem!_Nat_set_ne table 1#usize 0 a (by decide)]
      rw [read_repeat one _ (by decide), Semiring.pow_zero]
      exact ⟨ho, no⟩
    · rw [show initial[1]! = a from read_set table 1#usize a 1 rfl (by decide),
        Semiring.pow_one]
      exact ⟨ha, rfl⟩
  obtain ⟨powers, et, ht⟩ := field_power_table_loop a ha initial 2#usize (by decide) (by decide) start
  obtain ⟨r, er, hr, nr⟩ := field_window_loop a powers ht 52 (by decide) x203 h203 nStart
  rw [show fieldWindowIndex ⟨52, by decide⟩ = 208#usize from rfl] at er
  refine ⟨r, ?_, hr, nr⟩
  simp only [FieldElement.pow_p_minus_5_div_8, es1, e2, es2, e3, es3, e5, es5, e10,
    es10, e20, es20, e25, es25, e50, es50, e100, es100, e200, es200, e203, eo,
    bind_ok, ← show table = Array.repeat 16#usize one from rfl,
    update_ok table 1#usize a (by decide), ← show initial = table.set 1#usize a from rfl, et, er]

private theorem field_square_three (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.invert_loop a 0#i32 = ok r ∧
      ValidRust r ∧ toField r = toField a ^ (8 : Nat) := by
  obtain ⟨a₁, e₁, h₁, n₁⟩ := rust_square_spec a ha
  obtain ⟨a₂, e₂, h₂, n₂⟩ := rust_square_spec a₁ h₁
  obtain ⟨a₃, e₃, h₃, n₃⟩ := rust_square_spec a₂ h₂
  refine ⟨a₃, ?_, h₃, by rw [n₃, n₂, n₁, ← pow_times, ← pow_times]⟩
  unfold FieldElement.invert_loop
  refine loop_next (y := (a₁, 1#i32)) ?_ (loop_next (y := (a₂, 2#i32)) ?_
    (loop_next (y := (a₃, 3#i32)) ?_ (loop_last ?_)))
  all_goals
    simp only [FieldElement.invert_loop.body, show (0#i32 : I32) < 3#i32 by decide,
      show (1#i32 : I32) < 3#i32 by decide, show (2#i32 : I32) < 3#i32 by decide,
      show ¬ (3#i32 : I32) < 3#i32 by decide, ite_true, ite_false,
      bind_ok, e₁, e₂, e₃]
  · change Std.bind (0#i32 + 1#i32) (fun j => ok (cont (a₁, j))) = _
    rw [field_i32_succ 0#i32 1#i32 (by decide) (by decide), bind_ok]
  · change Std.bind (1#i32 + 1#i32) (fun j => ok (cont (a₂, j))) = _
    rw [field_i32_succ 1#i32 2#i32 (by decide) (by decide), bind_ok]
  · change Std.bind (2#i32 + 1#i32) (fun j => ok (cont (a₃, j))) = _
    rw [field_i32_succ 2#i32 3#i32 (by decide) (by decide), bind_ok]

theorem rust_invert_power_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.invert a = ok r ∧ ValidRust r ∧ toField r = toField a ^ (p - 2) := by
  obtain ⟨square, es, hs, ns⟩ := rust_square_spec a ha
  obtain ⟨cube, ec, hc, nc⟩ := rust_mul_spec square a hs ha
  obtain ⟨power, ep, hp, np⟩ := rust_pow_p_minus_5_div_8_spec a ha
  obtain ⟨raised, eu, hu, nu⟩ := field_square_three power hp
  obtain ⟨r, er, hr, nr⟩ := rust_mul_spec raised cube hu hc
  refine ⟨r, by simp only [FieldElement.invert, es, ec, ep, eu, er, bind_ok], hr, ?_⟩
  rw [nr, nu, np, nc, ns, ← Semiring.pow_succ, ← pow_times, ← Semiring.pow_add,
    show ((p - 5) / 8) * 8 + (2 + 1) = p - 2 by decide]

theorem rust_invert_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.invert a = ok r ∧ ValidRust r ∧ toField r = (toField a)⁻¹ := by
  obtain ⟨r, er, hr, nr⟩ := rust_invert_power_spec a ha
  refine ⟨r, er, hr, ?_⟩
  by_cases h : toField a = 0
  · rw [nr, h]
    calc
      (0 : F) ^ (p - 2) = 0 := by
        change (0 : F) ^ ((p - 3) + 1) = 0
        rw [Semiring.pow_succ, Lean.Grind.Semiring.mul_zero]
      _ = (0 : F)⁻¹ := (show (0 : F)⁻¹ = 0 from Lean.Grind.Field.inv_zero).symm
  · apply Field.eq_inv_of_mul_eq_one
    rw [nr, ← Semiring.pow_succ, show p - 2 + 1 = p - 1 by decide]
    exact Solidus416Math.fermatN h

/-! ### Square-root ratio -/

theorem rust_sqrt_ratio_i_spec (u v : FieldElement) (hu : ValidRust u) (hv : ValidRust v) :
    ∃ flag r, FieldElement.sqrt_ratio_i u v = ok (flag, r) ∧ ValidRust r ∧
      flag = choiceOfBool (Solidus416Math.Liquidus416.sqrt_ratio_i (toField u) (toField v)).1 ∧
      toField r = (Solidus416Math.Liquidus416.sqrt_ratio_i (toField u) (toField v)).2 := by
  obtain ⟨v₂, ev₂, hv₂, nv₂⟩ := rust_square_spec v hv
  obtain ⟨v₃, ev₃, hv₃, nv₃⟩ := rust_mul_spec v₂ v hv₂ hv
  obtain ⟨v₄, ev₄, hv₄, nv₄⟩ := rust_square_spec v₂ hv₂
  obtain ⟨v₇, ev₇, hv₇, nv₇⟩ := rust_mul_spec v₃ v₄ hv₃ hv₄
  obtain ⟨base, eb, hb, nb⟩ := rust_mul_spec u v₇ hu hv₇
  obtain ⟨power, ep, hp, np⟩ := rust_pow_p_minus_5_div_8_spec base hb
  obtain ⟨uv₃, ev, hv', nv'⟩ := rust_mul_spec u v₃ hu hv₃
  obtain ⟨root, eRoot, hRoot, nRoot⟩ := rust_mul_spec uv₃ power hv' hp
  obtain ⟨s, es, hs, ns⟩ := rust_square_spec root hRoot
  obtain ⟨check, eCheck, hCheck, nCheck⟩ := rust_mul_spec v s hv hs
  obtain ⟨minusU, em, hm, nm⟩ := rust_neg_spec u hu
  obtain ⟨hI, nI⟩ := rust_sqrt_m1_spec
  obtain ⟨minusUI, emi, hmi, nmi⟩ := rust_mul_spec minusU FieldElement.SQRT_M1 hm hI
  obtain ⟨rotated, eRot, hRot, nRot⟩ := rust_mul_spec root FieldElement.SQRT_M1 hRoot hI
  let eqU := decide (toField check = toField u)
  let eqMinusU := decide (toField check = toField minusU)
  let eqMinusUI := decide (toField check = toField minusUI)
  let rotate := eqMinusU || eqMinusUI
  let corrected := if rotate then rotated else root
  have hCorrected : ValidRust corrected := by
    unfold corrected
    split
    · exact hRot
    · exact hRoot
  obtain ⟨even, eEven, hEven, nEven⟩ := rust_ct_abs_spec corrected hCorrected
  obtain ⟨zero, eZero, hZero, nZero⟩ := rust_zero_spec
  let nonzero := !(decide (toField v = 0))
  let square := eqU || eqMinusU
  let r := if nonzero then even else zero
  have cRoot : toField root = (toField u * (toField v)^3) *
      (toField u * (toField v)^7)^((p - 5) / 8) := by
    rw [nRoot, nv', np, nb, nv₇, nv₄, nv₃, nv₂, ← Semiring.pow_succ,
      ← pow_times, ← Semiring.pow_add]
  have cCheck : toField check = toField v * (toField root)^2 := by rw [nCheck, ns]
  have model (h : toField v ≠ 0) :
      Solidus416Math.Liquidus416.sqrt_ratio_i (toField u) (toField v) =
        (decide (toField check = toField u ∨ toField check = -toField u),
          Solidus416Math.Liquidus416.ct_abs
            (if toField check = -toField u ∨
                toField check = -toField u * Solidus416Math.SQRT_M1 then
              toField root * Solidus416Math.SQRT_M1 else toField root)) := by
    rw [Solidus416Math.Liquidus416.sqrt_ratio_i, ite_eq_right h]
    change
      (let candidate := (toField u * (toField v)^3) *
          (toField u * (toField v)^7)^((p - 5) / 8)
       let c := toField v * candidate^2
       (decide (c = toField u ∨ c = -toField u),
         Solidus416Math.Liquidus416.ct_abs
           (if c = -toField u ∨ c = -toField u * Solidus416Math.SQRT_M1 then
             candidate * Solidus416Math.SQRT_M1 else candidate))) = _
    simp only [← cRoot, ← cCheck]
  refine ⟨choiceOfBool (square && nonzero), r, ?_, ?_, ?_, ?_⟩
  · simp only [FieldElement.sqrt_ratio_i, ev₂, ev₃, ev₄, ev₇, eb, ep, ev, eRoot, es,
      eCheck, em, emi, eRot, eEven, eZero, rust_ct_eq_spec check u hCheck hu,
      rust_ct_eq_spec check minusU hCheck hm, rust_ct_eq_spec check minusUI hCheck hmi,
      rust_is_zero_spec v hv, choice_and_bool, choice_or_bool, choice_not_bool,
      rust_conditional_select_bool, bind_ok, r, nonzero, square, corrected, rotate, eqU,
      eqMinusU, eqMinusUI]
  · unfold r
    split
    · exact hEven
    · exact hZero
  · by_cases h : toField v = 0
    · rw [h, Solidus416Math.Liquidus416.sqrt_ratio_i_zero_denom]
      simp only [nonzero, h, decide_true, Bool.not_true, Bool.and_false]
    · rw [model h]
      simp only [square, nonzero, h, decide_false, Bool.not_false, Bool.and_true, eqU,
        eqMinusU, nm, Bool.decide_or]
  · by_cases h : toField v = 0
    · rw [h, Solidus416Math.Liquidus416.sqrt_ratio_i_zero_denom]
      simpa only [r, nonzero, h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] using nZero
    · have hRotate : rotate = decide (toField check = -toField u ∨
          toField check = -toField u * Solidus416Math.SQRT_M1) := by
        simp only [rotate, eqMinusU, eqMinusUI, nmi, nI, nm, Bool.decide_or]
      simp only [r, nonzero, h, decide_false, Bool.not_false, ite_true, nEven, model h]
      apply congrArg Solidus416Math.Liquidus416.ct_abs
      by_cases rotateCase : toField check = -toField u ∨
          toField check = -toField u * Solidus416Math.SQRT_M1
      · simp only [corrected, hRotate, rotateCase, decide_true, ite_true, nRot, nI]
      · simp only [corrected, hRotate, rotateCase, decide_false, Bool.false_eq_true, ite_false]

/-! ### Chunked batch inversion -/

private def nonzeroValue (a : FieldElement) : F :=
  if toField a = 0 then 1 else toField a

private theorem nonzeroValue_ne (a : FieldElement) : nonzeroValue a ≠ 0 := by
  unfold nonzeroValue
  split
  · decide
  · assumption

private def prefixProduct (chunk : Slice FieldElement) : Nat → F
  | 0 => 1
  | i + 1 => prefixProduct chunk i * nonzeroValue chunk.val[i]!

private theorem prefixProduct_ne (chunk : Slice FieldElement) (i : Nat) :
    prefixProduct chunk i ≠ 0 := by
  induction i with
  | zero => change (1 : F) ≠ 0; decide
  | succ i ih => exact Solidus416Math.ECPP.mul_ne₀ ih (nonzeroValue_ne _)

private theorem batch_slice_index_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val]! := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h,
    getElem!_pos s.val i.val h]

private theorem select_nonzero (oneEl a : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1) (ha : ValidRust a) :
    ∃ x c, FieldElement.is_zero a = ok c ∧
      FieldElement.Insts.SubtleConditionallySelectable.conditional_select a oneEl c = ok x ∧
      ValidRust x ∧ toField x = nonzeroValue a ∧
      c = (if toField a = 0 then 1#u8 else 0#u8) := by
  let isZero := decide (toField a = 0)
  refine ⟨if isZero then oneEl else a, choiceOfBool isZero, rust_is_zero_spec a ha,
    rust_conditional_select_bool a oneEl isZero, ?_, ?_, ?_⟩
  · by_cases h : toField a = 0 <;> simp [isZero, *]
  · by_cases h : toField a = 0 <;> simp [isZero, nonzeroValue, h, eone]
  · simp only [isZero, choiceOfBool, decide_eq_true_eq]

private def PrefixesMatch (chunk : Slice FieldElement) (buf : Array FieldElement 64#usize)
    (i : Nat) : Prop :=
  ∀ j < i, ValidRust buf[j]! ∧ toField buf[j]! = prefixProduct chunk j

private theorem batch_prefixes (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (chunk : Slice FieldElement) (hv : ∀ j < chunk.val.length, ValidRust chunk.val[j]!)
    (len : Usize) (hlen : len.val = chunk.val.length) (hcap : len.val ≤ 64)
    (buf : Array FieldElement 64#usize) (i : Usize) (hi : i.val ≤ len.val)
    (product : FieldElement) (hp : ValidRust product)
    (ep : toField product = prefixProduct chunk i.val)
    (hm : PrefixesMatch chunk buf i.val) :
    ∃ buf' product', FieldElement.batch_invert_loop0_loop0 oneEl ⟨buf⟩ len chunk product i =
      ok (⟨buf'⟩, product', len) ∧ ValidRust product' ∧
      toField product' = prefixProduct chunk len.val ∧ PrefixesMatch chunk buf' len.val := by
  by_cases h : i.val < len.val
  · have hic : i.val < chunk.val.length := by omega
    obtain ⟨x, c, ez, ex, hx, nx, _⟩ := select_nonzero oneEl chunk.val[i.val]!
      hone eone (hv _ hic)
    obtain ⟨product', eprod, hprod, nprod⟩ := rust_mul_spec product x hp hx
    let buf' := buf.set i product
    let j := Usize.ofNatCore (i.val + 1)
      (Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ len.val) len.bv.isLt)
    have hj : j.val = i.val + 1 := rfl
    have hm' : PrefixesMatch chunk buf' j.val := by
      intro k hk
      by_cases eq : i.val = k
      · subst k
        have index : i.val < (64#usize).val := by change i.val < 64; omega
        rw [show buf'[i.val]! = product from read_set _ _ _ _ rfl index]
        exact ⟨hp, ep⟩
      · have ek : buf'[k]! = buf[k]! := by
          simp only [buf', Array.getElem!_Nat_set_ne _ _ _ _ eq]
        rw [ek]
        exact hm _ (by omega)
    obtain ⟨out, final, er, hf, ef, mf⟩ := batch_prefixes oneEl hone eone chunk hv
      len hlen hcap buf' j (by omega) product' hprod
      (by rw [nprod, ep, nx, hj, prefixProduct]) hm'
    refine ⟨out, final, ?_, hf, ef, mf⟩
    unfold FieldElement.batch_invert_loop0_loop0 at er ⊢
    apply loop_next (y := (⟨buf'⟩, product', j)) _ er
    have index : i.val < (64#usize).val := by change i.val < 64; omega
    simp +zetaHave only [FieldElement.batch_invert_loop0_loop0.body, show i < len from h, ite_true,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok]
    change (do
      let stored ← Array.update buf i product
      let a ← Slice.index_usize chunk i
      let c ← FieldElement.is_zero a
      let x ← FieldElement.Insts.SubtleConditionallySelectable.conditional_select a oneEl c
      let product' ← FieldElement.mul product x
      let j ← i + 1#usize
      ok (cont (zeroize.Zeroizing.mk stored, product', j))) = _
    have next : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    simp only [update_ok buf i product index, batch_slice_index_ok chunk i hic, ez, ex, eprod,
      next, bind_tc_ok]
    rfl
  · have ei : i = len := UScalar.eq_of_val_eq (by omega)
    subst i
    refine ⟨buf, product, ?_, hp, ep, hm⟩
    unfold FieldElement.batch_invert_loop0_loop0
    apply loop_last
    unfold FieldElement.batch_invert_loop0_loop0.body
    exact ite_eq_right (lt_irrefl len)
termination_by len.val - i.val
decreasing_by change len.val - (i.val+1) < len.val - i.val; omega

private def IsInverse (a b : FieldElement) : Prop :=
  ValidRust b ∧ toField b = (toField a)⁻¹

private theorem batch_suffix (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (original : Slice FieldElement)
    (hv : ∀ j < original.val.length, ValidRust original.val[j]!)
    (hcap : original.val.length ≤ 64)
    (buf : Array FieldElement 64#usize) (hm : PrefixesMatch original buf original.val.length)
    (chunk : Slice FieldElement) (hlen : chunk.val.length = original.val.length)
    (i : Usize) (hi : i.val ≤ original.val.length)
    (inverse : FieldElement) (hinv : ValidRust inverse)
    (einv : toField inverse * prefixProduct original i.val = 1)
    (head : ∀ j < i.val, chunk.val[j]! = original.val[j]!)
    (tail : ∀ j, i.val ≤ j → j < original.val.length →
      IsInverse original.val[j]! chunk.val[j]!) :
    ∃ out, FieldElement.batch_invert_loop0_loop1 oneEl ⟨buf⟩ chunk i inverse = ok out ∧
      out.val.length = original.val.length ∧
      ∀ j < original.val.length, IsInverse original.val[j]! out.val[j]! := by
  by_cases h : 0 < i.val
  · let k := Usize.ofNatCore (i.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hk : k.val = i.val - 1 := rfl
    have hk' : k.val + 1 = i.val := by omega
    have hko : k.val < original.val.length := by omega
    have hkc : k.val < chunk.val.length := by omega
    have ek : i - 1#usize = ok k := sub_ok _ _ (by change 1 ≤ i.val; omega)
    have read := (batch_slice_index_ok chunk k hkc).trans
      (congrArg ok (head _ (by omega)))
    obtain ⟨x, c, ez, ex, hx, nx, ec⟩ := select_nonzero oneEl original.val[k.val]!
      hone eone (hv _ hko)
    obtain ⟨hpre, epre⟩ := hm _ hko
    obtain ⟨r, er, hr, nr⟩ := rust_mul_spec inverse buf[k.val]! hinv hpre
    obtain ⟨zero, ezero, hzero, nzero⟩ := rust_zero_spec
    have flag : c = 0#u8 ∨ c = 1#u8 := by rw [ec]; split <;> simp
    obtain ⟨b, eb, hb, e0, e1⟩ := rust_conditional_select_spec r zero c hr hzero flag
    obtain ⟨inverse', ei, hii, ni⟩ := rust_mul_spec inverse x hinv hx
    have prod : toField inverse * (prefixProduct original k.val *
        nonzeroValue original.val[k.val]!) = 1 := by
      change toField inverse * prefixProduct original (k.val+1) = 1
      rw [hk']
      exact einv
    have nextInv : toField inverse' * prefixProduct original k.val = 1 := by
      rw [ni, nx]
      calc
        _ = toField inverse * (prefixProduct original k.val *
          nonzeroValue original.val[k.val]!) := by
            rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (nonzeroValue _)]
        _ = 1 := prod
    have output : IsInverse original.val[k.val]! b := by
      refine ⟨hb, ?_⟩
      by_cases nz : toField original.val[k.val]! = 0
      · rw [e1 (ec.trans (ite_eq_left nz)), nz, Lean.Grind.Field.inv_zero, nzero]
      · rw [e0 (ec.trans (ite_eq_right nz))]
        have eq : toField original.val[k.val]! * toField r = 1 := by
          rw [nr, epre]
          rw [nonzeroValue, ite_eq_right nz] at prod
          calc
            _ = toField inverse * (prefixProduct original k.val *
              toField original.val[k.val]!) := by
                rw [Lean.Grind.CommSemiring.mul_comm (toField original.val[k.val]!), Lean.Grind.Semiring.mul_assoc]
            _ = 1 := prod
        exact Lean.Grind.Field.eq_inv_of_mul_eq_one
          ((Lean.Grind.CommSemiring.mul_comm _ _).trans eq)
    let chunk' := chunk.set k b
    have len' : chunk'.val.length = original.val.length := by
      simp only [chunk', Slice.set_val_eq, List.length_set, hlen]
    have changed (j : Nat) :
        chunk'.val[j]! = if j = k.val then b else chunk.val[j]! := by
      exact Slice.getElem!_Nat_setAtNat chunk k.val j b hkc
    obtain ⟨out, eo, lo, so⟩ := batch_suffix oneEl hone eone original hv hcap buf hm
      chunk' len' k (by omega) inverse' hii nextInv
      (by intro j hj; rw [changed, ite_eq_right (by omega)]; exact head _ (by omega))
      (by
        intro j hj hjo
        rw [changed]
        split
        · rename_i eq
          simpa only [eq] using output
        · exact tail _ (by omega) hjo)
    refine ⟨out, ?_, lo, so⟩
    unfold FieldElement.batch_invert_loop0_loop1 at eo ⊢
    apply loop_next (y := (chunk', k, inverse')) _ eo
    have update : Slice.update chunk k b = ok chunk' := by
      simp only [Slice.update, List.getElem?_eq_getElem hkc]
      rfl
    have index : k.val < (64#usize).val := by change k.val < 64; omega
    have nonzero : i ≠ 0#usize := fun he => Nat.ne_of_gt h (congrArg UScalar.val he)
    simp only [FieldElement.batch_invert_loop0_loop1.body, bne_iff_ne.mpr nonzero, ite_true,
      ek, read, ez, ex, bind_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      index_ok buf k index, er, ezero, eb, update, ei]
  · have hz : i = 0#usize := UScalar.eq_of_val_eq (by change i.val = 0; omega)
    refine ⟨chunk, ?_, hlen, fun j hj => tail j (by omega) hj⟩
    unfold FieldElement.batch_invert_loop0_loop1
    apply loop_last
    simp [FieldElement.batch_invert_loop0_loop1.body, hz]
termination_by i.val
decreasing_by change i.val - 1 < i.val; omega

private theorem batch_chunk (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (chunk : Slice FieldElement) (hv : ∀ j < chunk.val.length, ValidRust chunk.val[j]!)
    (len : Usize) (hlen : len.val = chunk.val.length) (hcap : len.val ≤ 64)
    (buf : Array FieldElement 64#usize) :
    ∃ buf' product inverse out,
      FieldElement.batch_invert_loop0_loop0 oneEl ⟨buf⟩ len chunk oneEl 0#usize =
        ok (⟨buf'⟩, product, len) ∧ FieldElement.invert product = ok inverse ∧
      FieldElement.batch_invert_loop0_loop1 oneEl ⟨buf'⟩ chunk len inverse = ok out ∧
      out.val.length = chunk.val.length ∧
      ∀ j < chunk.val.length, IsInverse chunk.val[j]! out.val[j]! := by
  obtain ⟨buf', product, ef, hp, ep, hm⟩ := batch_prefixes oneEl hone eone chunk hv
    len hlen hcap buf 0#usize (Nat.zero_le _) oneEl hone eone
    (fun j hj => (Nat.not_lt_zero j hj).elim)
  obtain ⟨inverse, ei, hi, einv⟩ := rust_invert_spec product hp
  have enz : toField product ≠ 0 := fun h => prefixProduct_ne chunk len.val (ep.symm.trans h)
  have eq : toField inverse * prefixProduct chunk len.val = 1 := by
    rw [← ep, einv]
    exact Lean.Grind.Field.inv_mul_cancel enz
  obtain ⟨out, eo, hlen', ho⟩ := batch_suffix oneEl hone eone chunk hv
    (by omega) buf' (hlen ▸ hm) chunk rfl len (by omega) inverse hi eq
    (fun _ _ => rfl) (fun j hj hlt => by omega)
  exact ⟨buf', product, inverse, out, ef, ei, eo, hlen', ho⟩


private theorem batch_split_success {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

private theorem batch_loop (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (back : Slice FieldElement → Slice FieldElement)
    (inputs : Slice FieldElement) (hv : ∀ j < inputs.val.length, ValidRust inputs.val[j]!)
    (buf : Array FieldElement 64#usize) :
    ∃ out, FieldElement.batch_invert_loop0 oneEl back inputs ⟨buf⟩ = ok (back out) ∧
      out.val.length = inputs.val.length ∧
      ∀ j < inputs.val.length, IsInverse inputs.val[j]! out.val[j]! := by
  by_cases h : inputs.val.length = 0
  · refine ⟨inputs, ?_, rfl, fun j hj => (Nat.not_lt_zero j (h ▸ hj)).elim⟩
    unfold FieldElement.batch_invert_loop0
    apply loop_last
    simp [FieldElement.batch_invert_loop0.body, core.slice.Slice.is_empty, h]
  · let n := core.cmp.impls.OrdUsize.min (Slice.len inputs) (Slice.len buf.to_slice)
    have hn : n.val = min inputs.val.length 64 := by
      simp [n, core.cmp.impls.OrdUsize.min_val]
    have hle : n.val ≤ inputs.val.length := by rw [hn]; exact Nat.min_le_left ..
    have hcap : n.val ≤ 64 := by rw [hn]; exact Nat.min_le_right ..
    have hnpos : 0 < n.val := by rw [hn]; exact Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero h, by decide⟩
    obtain ⟨⟨⟨chunk, rest⟩, merge⟩, es, scl, srl, scv, srv, sm⟩ :=
      batch_split_success (core.slice.Slice.split_at_mut.spec inputs n hle)
    change chunk.val.length = n.val at scl
    change rest.val.length = inputs.val.length - n.val at srl
    change chunk.val = inputs.val.take n.val at scv
    change rest.val = inputs.val.drop n.val at srv
    have cv (i : Nat) (hi : i < chunk.val.length) :
        chunk.val[i]! = inputs.val[i]! := by
      have hs : i < inputs.val.length := by omega
      have ht : i < (inputs.val.take n.val).length := scv ▸ hi
      simp only [scv, getElem!_pos (inputs.val.take n.val) i ht, getElem!_pos inputs.val i hs,
        List.getElem_take]
    have rv (i : Nat) (hi : i < rest.val.length) :
        rest.val[i]! = inputs.val[n.val + i]! := by
      have hs : n.val + i < inputs.val.length := by omega
      have ht : i < (inputs.val.drop n.val).length := srv ▸ hi
      simp only [srv, getElem!_pos (inputs.val.drop n.val) i ht,
        getElem!_pos inputs.val (n.val+i) hs, List.getElem_drop]
    obtain ⟨buf₁, product, inverse, chunk', ef, ei, ec, lc, hc⟩ :=
      batch_chunk oneEl hone eone chunk (fun i hi => cv i hi ▸ hv i (by omega))
        n scl.symm hcap buf
    let back' (s : Slice FieldElement) := back (merge (chunk', s))
    have shorter : rest.val.length < inputs.val.length := by omega
    obtain ⟨rest', er, lr, hr⟩ := batch_loop oneEl hone eone back' rest
      (fun i hi => rv i hi ▸ hv _ (by omega)) buf₁
    let out := merge (chunk', rest')
    obtain ⟨out_val, out_len⟩ := sm chunk' rest' (lc.trans scl) (lr.trans srl)
    refine ⟨out, ?_, out_len, ?_⟩
    · unfold FieldElement.batch_invert_loop0 at er ⊢
      apply loop_next (y := (back', rest, ⟨buf₁⟩)) _ er
      simp +zetaHave only [FieldElement.batch_invert_loop0.body, core.slice.Slice.is_empty,
        show inputs.length ≠ 0 from h, decide_false, lift, bind_ok, Bool.false_eq_true,
        ite_false, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        ← show n = core.cmp.impls.OrdUsize.min (Slice.len inputs)
          (Slice.len buf.to_slice) from rfl, es]
      change (do
        let (prefixes, product, i) ←
          FieldElement.batch_invert_loop0_loop0 oneEl ⟨buf⟩ n chunk oneEl 0#usize
        let inv ← FieldElement.invert product
        let updated ← FieldElement.batch_invert_loop0_loop1 oneEl prefixes chunk i inv
        ok (cont (fun s => back (merge (updated, s)), rest, prefixes))) = _
      simp only [ef, bind_tc_ok]
      simp only [ei, ec, bind_tc_ok]
      rfl
    · intro i hi
      by_cases il : i < n.val
      · have ic : i < chunk.val.length := by omega
        have ic' : i < chunk'.val.length := by omega
        rw [← cv i ic]
        have append_lt : i < (chunk'.val ++ rest'.val).length := by
          rw [List.length_append]
          omega
        simpa only [show out.val = chunk'.val ++ rest'.val from out_val,
          getElem!_pos (chunk'.val ++ rest'.val) i append_lt, List.getElem_append_left ic',
          getElem!_pos chunk'.val i ic'] using hc i ic
      · let j := i - n.val
        have ij : n.val + j = i := by dsimp [j]; omega
        have jr : j < rest.val.length := by dsimp [j]; omega
        have jr' : j < rest'.val.length := by omega
        rw [← ij, ← rv j jr]
        have append_lt : n.val+j < (chunk'.val ++ rest'.val).length := by
          rw [List.length_append]
          omega
        have after_chunk : chunk'.val.length ≤ n.val+j := by omega
        have ej : n.val + j - chunk'.val.length = j := by omega
        simpa only [show out.val = chunk'.val ++ rest'.val from out_val,
          getElem!_pos (chunk'.val ++ rest'.val) (n.val+j) append_lt,
          List.getElem_append_right after_chunk, ej, getElem!_pos rest'.val j jr'] using hr j jr
termination_by inputs.val.length
decreasing_by exact shorter

theorem rust_batch_invert_spec (inputs : Slice FieldElement)
    (hv : ∀ i < inputs.val.length, ValidRust inputs.val[i]!) :
    ∃ out, FieldElement.batch_invert inputs = ok out ∧ out.val.length = inputs.val.length ∧
      (∀ i < out.val.length, ValidRust out.val[i]!) ∧
      ∀ i < inputs.val.length, toField out.val[i]! = (toField inputs.val[i]!)⁻¹ := by
  obtain ⟨oneEl, eo, ho, no⟩ := rust_one_spec
  obtain ⟨out, er, len, spec⟩ := batch_loop oneEl ho no (fun s => s) inputs hv
    (Array.repeat 64#usize oneEl)
  exact ⟨out, by simp only [FieldElement.batch_invert, eo, er, bind_ok, zeroize.Zeroizing.new],
    len, fun i hi => (spec i (len ▸ hi)).1, fun i hi => (spec i hi).2⟩

end Liquidus416Core.FieldProofs
