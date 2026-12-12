import Liquidus416Core.FieldProofs
import Solidus416Math.PrimeN

/-! Refinement of the extracted scalar API modulo the Liquidus416 subgroup order. -/

open Aeneas Aeneas.Std Result ControlFlow WP liquidus416

namespace Liquidus416Core.ScalarProofs

open Liquidus416Core.FieldProofs
  (limbsValue limbPrefix limbPrefix_succ limbsValue_inj leDigits leDigits_append
   leDigits_lt bytesToNat index_ok update_ok choiceOfBool array_ct_eq_spec
   arithmetic_add_spec arithmetic_sub_spec arithmetic_mul_spec arithmetic_square_spec
   arithmetic_reduce_narrow_spec arithmetic_reduce_wide_spec arithmetic_encode_spec
   arithmetic_decode_spec arithmetic_decode_wide_spec canonical_decode_wrapper_spec
   arithmetic_select_spec)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

local notation "radix" => (18446744073709551616 : Nat)
private abbrev order := Solidus416Math.nL

/-- The integer represented by the seven little-endian scalar limbs. -/
def toNatRust (s : scalar.Scalar) : Nat := limbsValue s

/-- An extracted scalar is canonical if its value is below the subgroup order. -/
def ValidRust (s : scalar.Scalar) : Prop := toNatRust s < Solidus416Math.nL

theorem scalar_value_injective : Function.Injective toNatRust :=
  fun _ _ h => limbsValue_inj h

private theorem spec_exists {α : Type} {m : Result α} {p : α → Prop}
    (h : spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

private theorem order_value : limbsValue scalar.N = order := by
  rw [scalar.N]
  decide

private theorem modulus_split : limbsValue scalar.N + limbsValue scalar.C = 2^(384+(28#usize).val) := by
  rw [scalar.N, scalar.C]
  decide

private theorem delta_bound : limbsValue scalar.C < 2^208 := by
  rw [scalar.C]
  decide

private theorem wide_delta : limbsValue scalar.WIDE_C = 2^(64-(28#usize).val) * limbsValue scalar.C := by
  rw [scalar.WIDE_C, scalar.C]
  decide

private theorem bits_result : scalar.BITS = ok 412#usize := by
  rw [scalar.BITS, scalar.TOP_BITS]
  exact FieldProofs.next_index 384#usize 28#usize (by decide)

theorem rust_scalar_from_u64_spec (v : U64) :
    ∃ r, scalar.Scalar.from_u64 v = ok r ∧ ValidRust r ∧ toNatRust r = v.val := by
  obtain ⟨r, e, _, hv⟩ := FieldProofs.rust_from_u64_spec v
  change limbsValue r = v.val at hv
  refine ⟨r, e, ?_, hv⟩
  change limbsValue r < order
  rw [hv]
  exact Nat.lt_trans v.bv.isLt (by decide : radix < order)

theorem rust_scalar_zero_spec :
    ∃ r, scalar.Scalar.ZERO = ok r ∧ ValidRust r ∧ toNatRust r = 0 := by
  obtain ⟨r, hr, hv, hn⟩ := rust_scalar_from_u64_spec 0#u64
  exact ⟨r, by simpa only [scalar.Scalar.ZERO] using hr, hv, hn⟩

theorem rust_scalar_minus_one_spec :
    ∃ r, scalar.Scalar.MINUS_ONE = ok r ∧ ValidRust r ∧ toNatRust r = order - 1 := by
  let r := scalar.N.set 0#usize 3411449252492177260#u64
  have hsub : scalar.N[(0#usize).val]! - 1#u64 = ok 3411449252492177260#u64 := by
    let head := scalar.N[(0#usize).val]!
    have bound : head.val ≥ 1 := by unfold head; rw [scalar.N]; decide +kernel
    rw [FieldProofs.sub_ok head 1#u64 bound]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    unfold head
    rw [scalar.N]
    decide
  have hr : scalar.N_MINUS_ONE = ok r := by
    simp only [scalar.N_MINUS_ONE, index_ok scalar.N 0#usize (by decide), bind_ok, hsub,
      update_ok scalar.N 0#usize _ (by decide), r]
  have hv : toNatRust r = order - 1 := by
    unfold r
    rw [scalar.N]
    decide
  exact ⟨r, by simp only [scalar.Scalar.MINUS_ONE, hr, bind_ok],
    by rw [ValidRust, hv]; decide, hv⟩

theorem rust_scalar_add_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.add a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a + toNatRust b) % order := by
  obtain ⟨r, hr, hv⟩ := arithmetic_add_spec a b scalar.N
    (by rw [order_value]; exact ha) (by rw [order_value]; exact hb) (by rw [order_value]; decide)
  rw [order_value] at hv
  exact ⟨r, by simp only [scalar.Scalar.add, hr, bind_ok],
    by rw [ValidRust, toNatRust, hv]; exact Nat.mod_lt _ Solidus416Math.nL_pos, hv⟩

theorem rust_scalar_sub_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.sub a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a + order - toNatRust b) % order := by
  obtain ⟨r, hr, hv⟩ := arithmetic_sub_spec a b scalar.N
    (by rw [order_value]; exact ha) (by rw [order_value]; exact hb)
  rw [order_value] at hv
  exact ⟨r, by simp only [scalar.Scalar.sub, hr, bind_ok],
    by rw [ValidRust, toNatRust, hv]; exact Nat.mod_lt _ Solidus416Math.nL_pos, hv⟩

theorem rust_scalar_neg_spec {a : scalar.Scalar} (ha : ValidRust a) :
    ∃ r, scalar.Scalar.neg a = ok r ∧ ValidRust r ∧ toNatRust r = (order - toNatRust a) % order := by
  obtain ⟨z, hz, hzv, hz0⟩ := rust_scalar_zero_spec
  obtain ⟨r, hr, hv, hn⟩ := rust_scalar_sub_spec hzv ha
  exact ⟨r, by simp only [scalar.Scalar.neg, hz, bind_ok, hr], hv, by simpa only [hz0, Nat.zero_add] using hn⟩

theorem rust_scalar_reduce_wide_spec (a : Std.Array U64 14#usize) (ha : limbsValue a < 2^832) :
    ∃ r, scalar.Scalar.reduce_wide a = ok r ∧ ValidRust r ∧ toNatRust r = limbsValue a % order := by
  obtain ⟨r, hr, hv⟩ := arithmetic_reduce_wide_spec 28#usize a scalar.C scalar.WIDE_C scalar.N
    (Or.inl rfl) modulus_split delta_bound wide_delta (FieldProofs.last_zero_of_wide_bound a ha)
  rw [order_value] at hv
  exact ⟨r, by simp only [scalar.Scalar.reduce_wide, hr, bind_ok],
    by rw [ValidRust, toNatRust, hv]; exact Nat.mod_lt _ Solidus416Math.nL_pos, hv⟩

private theorem mul_bound {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    toNatRust a * toNatRust b < 2^832 := by
  rw [show (832 : Nat) = 416+416 by decide, Nat.pow_add]
  exact Nat.mul_lt_mul'' (ha.trans (by decide : order < 2^416)) (hb.trans (by decide : order < 2^416))

theorem rust_scalar_mul_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.mul a b = ok r ∧ ValidRust r ∧ toNatRust r = (toNatRust a * toNatRust b) % order := by
  obtain ⟨p, hp, hv⟩ := arithmetic_mul_spec a b
  obtain ⟨r, hr, hrv, hn⟩ := rust_scalar_reduce_wide_spec p (by rw [hv]; exact mul_bound ha hb)
  refine ⟨r, ?_, hrv, by simpa only [toNatRust, hv] using hn⟩
  simp +zetaHave only [scalar.Scalar.mul, hp, hr, bind_ok]

theorem rust_scalar_double_spec (a : scalar.Scalar) (ha : ValidRust a) :
    ∃ r, scalar.Scalar.double a = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a + toNatRust a) % order :=
  rust_scalar_add_spec ha ha

theorem rust_scalar_square_spec (a : scalar.Scalar) (ha : ValidRust a) :
    ∃ r, scalar.Scalar.square a = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a * toNatRust a) % order :=
  rust_scalar_mul_spec ha ha

theorem rust_scalar_to_bytes_spec (a : scalar.Scalar) (ha : ValidRust a) :
    ∃ bs, scalar.Scalar.to_bytes a = ok bs ∧ bytesToNat bs = toNatRust a := by
  obtain ⟨bs, hr, hv⟩ := arithmetic_encode_spec a (ha.trans (by decide : order < 2^416))
  exact ⟨bs, by simpa only [scalar.Scalar.to_bytes] using hr, hv⟩

theorem rust_scalar_from_canonical_bytes_spec (bs : Std.Array U8 52#usize) :
    ∃ out, scalar.Scalar.from_canonical_bytes bs = ok out ∧ ValidRust out.value ∧
      out.flag = choiceOfBool (decide (bytesToNat bs < order)) ∧
      toNatRust out.value = if bytesToNat bs < order then bytesToNat bs else 0 := by
  exact canonical_decode_wrapper_spec bs scalar.N order order_value Solidus416Math.nL_pos
    (scalar.Scalar.from_canonical_bytes bs) rfl

theorem rust_scalar_from_bytes_mod_order_spec (bs : Std.Array U8 52#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs % order := by
  obtain ⟨a, ha, hv⟩ := arithmetic_decode_spec bs
  obtain ⟨r, hr, hrv⟩ := arithmetic_reduce_narrow_spec 28#usize a scalar.C scalar.N
    (Or.inl rfl) modulus_split delta_bound
  rw [order_value, hv] at hrv
  refine ⟨r, ?_, by rw [ValidRust, toNatRust, hrv]; exact Nat.mod_lt _ Solidus416Math.nL_pos, hrv⟩
  simp +zetaHave only [scalar.Scalar.from_bytes_mod_order, ha, hr, bind_ok]

theorem rust_scalar_from_bytes_mod_order_wide_spec (bs : Std.Array U8 104#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order_wide bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs % order := by
  obtain ⟨a, ha, hv, high⟩ := arithmetic_decode_wide_spec bs
  obtain ⟨r, hr, hn⟩ := arithmetic_reduce_wide_spec 28#usize a scalar.C scalar.WIDE_C scalar.N
    (Or.inl rfl) modulus_split delta_bound wide_delta high
  have reduced : scalar.Scalar.reduce_wide a = ok r := by
    simp only [scalar.Scalar.reduce_wide, hr, bind_ok]
  rw [order_value] at hn
  have valid : ValidRust r := by
    change limbsValue r < order
    rw [hn]
    exact Nat.mod_lt _ Solidus416Math.nL_pos
  refine ⟨r, ?_, valid, by change limbsValue r = _; rw [hn, hv]⟩
  simp +zetaHave only [scalar.Scalar.from_bytes_mod_order_wide, ha, reduced, bind_ok]

theorem rust_scalar_ct_eq_spec (a b : scalar.Scalar) :
    scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if toNatRust a = toNatRust b then 1#u8 else 0#u8) := by
  have hv : (a = b) ↔ toNatRust a = toNatRust b :=
    ⟨congrArg toNatRust, fun h => scalar_value_injective h⟩
  have cmp (x y : U64) :
      _root_.U64.Insts.SubtleConstantTimeEq.ct_eq x y = ok (if x = y then 1#u8 else 0#u8) := by
    simp [_root_.U64.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]
  simp only [scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok,
    array_ct_eq_spec U64.Insts.SubtleConstantTimeEq cmp, hv]

theorem rust_scalar_is_zero_spec (a : scalar.Scalar) :
    scalar.Scalar.is_zero a = ok (if toNatRust a = 0 then 1#u8 else 0#u8) := by
  obtain ⟨z, hz, _, hzv⟩ := rust_scalar_zero_spec
  simp only [scalar.Scalar.is_zero, hz, bind_ok, rust_scalar_ct_eq_spec, hzv]

theorem rust_scalar_conditional_select_spec (a b : scalar.Scalar) (flag : Bool) :
    scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b (choiceOfBool flag) =
      ok (if flag then b else a) := by
  simp only [scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select,
    arithmetic_select_spec, bind_ok]

private abbrev word {N : Usize} (a : Std.Array U64 N) (i : Nat) : Nat := a[i]!.val

private abbrev digits (base : Nat) (f : Nat → Nat) (n : Nat) : Nat := leDigits base n f

private theorem digits_split (b : Nat) (f : Nat → Nat) (m n : Nat) :
    digits b f (m + n) = digits b f m + b^m * digits b (fun j => f (m + j)) n :=
  leDigits_append b m n f

private theorem digits_lt {b : Nat} (hb : 0 < b) {f : Nat → Nat} {n : Nat}
    (h : ∀ j < n, f j < b) : digits b f n < b^n :=
  leDigits_lt b n f hb h

private theorem bit_index (i : Usize) :
    ∃ j : Usize, (i >>> 6#i32) = ok j ∧ j.val = i.val / 64 ∧
      (i &&& 63#usize).val = i.val % 64 := by
  have hsize : (6#i32).val < (UScalarTy.Usize.numBits : Int) := by
    have bound := System.Platform.le_numBits
    change 6 < (System.Platform.numBits : Int)
    omega
  obtain ⟨j, hj, hjv, _⟩ :=
    spec_exists (UScalar.ShiftRight_IScalar_spec i 6#i32 (by decide) hsize)
  exact ⟨j, hj, by simpa only [Nat.shiftRight_eq_div_pow, show (6#i32).toNat = 6 from rfl,
    Nat.reducePow] using hjv,
    Nat.and_two_pow_sub_one_eq_mod i.val 6⟩

private theorem shift_mask (x : U64) (k : Usize) (hk : k.val < 64) :
    ∃ z : U64, x >>> k = ok z ∧ (z &&& 1#u64).val = (x.val / 2 ^ k.val) % 2 := by
  obtain ⟨z, hz, hv, _⟩ := spec_exists (U64.ShiftRight_spec x k hk)
  refine ⟨z, hz, ?_⟩
  rw [UScalar.val_and, hv, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

private theorem digit_bit (a : scalar.Scalar) (j k : Nat) (hj : j < 7) (hk : k < 64) :
    (toNatRust a / 2 ^ (64 * j + k)) % 2 = (word a j / 2 ^ k) % 2 := by
  have hlo : digits radix (word a) j < radix ^ j :=
    digits_lt (by decide) (fun i _ => a[i]!.bv.isLt)
  have hs := digits_split radix (word a) j (7 - j)
  rw [show j + (7 - j) = 7 by omega] at hs
  have hdiv : toNatRust a / radix ^ j = digits radix (fun n => word a (j + n)) (7 - j) := by
    change digits radix (word a) 7 / radix ^ j = _
    rw [hs, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlo, zero_add]
  have hup := digits_split radix (fun n => word a (j + n)) 1 (7 - j - 1)
  rw [show 1 + (7 - j - 1) = 7 - j by omega] at hup
  have hd : digits radix (fun n => word a (j + n)) 1 = word a j := by
    simp [digits, leDigits]
  have hr : radix = 2 ^ k * (2 * 2 ^ (64 - (k + 1))) := by
    have he : k + (64 - (k + 1) + 1) = 64 := by omega
    rw [← pow_succ' 2 (64 - (k + 1)), ← pow_add, he]
    rfl
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
  change (toNatRust a / radix ^ j / 2 ^ k) % 2 = _
  rw [hdiv, hup, hd, pow_one, hr, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    mul_assoc, Nat.add_mul_mod_self_left]

/-- Every index is accepted, and the extracted operation reads zero at and above bit 412. -/
theorem rust_scalar_bit_raw_spec (a : scalar.Scalar) (i : Usize) :
    scalar.Scalar.bit a i =
      ok (if i.val < 412 ∧ (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  obtain ⟨j, hj, hjv, hkv⟩ := bit_index i
  let k := i &&& 63#usize
  have hk64 : k.val < 64 := hkv ▸ Nat.mod_lt _ (by decide)
  have ix : i < 412#usize ↔ i.val < 412 := Iff.rfl
  by_cases hi : i.val < 412
  · have hj7 : j.val < 7 := by omega
    obtain ⟨z, hz, hv⟩ := shift_mask a[j.val]! k hk64
    have hidx : 64 * j.val + k.val = i.val := by rw [hjv, show k.val = _ from hkv, Nat.div_add_mod]
    have hm : (z &&& 1#u64).val = (toNatRust a / 2 ^ i.val) % 2 := by
      rw [hv, ← digit_bit a j.val k.val hj7 hk64, hidx]
    have hmval : z &&& 1#u64 =
        if (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u64 else 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [hm]
      split <;> simp_all
    simp only [scalar.Scalar.bit, bits_result, bind_ok, ix, hi, true_and, ite_true, hj, index_ok a j hj7,
      lift, subtle.Choice.Insts.CoreConvertFromU8.from,
      show i &&& 63#usize = k from rfl, hz, hmval]
    split <;> rfl
  · obtain ⟨z, hz, hv⟩ := shift_mask 0#u64 k hk64
    have hm : z &&& 1#u64 = 0#u64 := by
      apply UScalar.eq_of_val_eq
      simpa using hv
    simp only [scalar.Scalar.bit, bits_result, bind_ok, ix, hi, false_and, ite_false, lift,
      subtle.Choice.Insts.CoreConvertFromU8.from, show i &&& 63#usize = k from rfl, hz, hm]
    rfl

theorem rust_scalar_bit_spec (a : scalar.Scalar) (ha : ValidRust a) (i : Usize) :
    scalar.Scalar.bit a i =
      ok (if (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  rw [rust_scalar_bit_raw_spec]
  by_cases hi : i.val < 412
  · simp only [hi, true_and]
  · have hlt : toNatRust a < 2 ^ i.val :=
      (ha.trans (by decide : order < 2 ^ 412)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.div_eq_of_lt hlt]

theorem order_minus_two_spec :
    ∃ e : scalar.Scalar, scalar.N_MINUS_TWO = ok e ∧ ValidRust e ∧ toNatRust e = order - 2 := by
  let e := scalar.N.set 0#usize 3411449252492177259#u64
  have value_eq : toNatRust e = order - 2 := by
    unfold e
    rw [scalar.N]
    decide
  refine ⟨e, ?_, ?_, value_eq⟩
  · rw [scalar.N_MINUS_TWO]
    simp only [index_ok scalar.N 0#usize (by decide), bind_ok]
    have hsub : scalar.N[(0#usize).val]! - 2#u64 = ok 3411449252492177259#u64 := by
      let head := scalar.N[(0#usize).val]!
      have bound : head.val ≥ 2 := by unfold head; rw [scalar.N]; decide +kernel
      rw [FieldProofs.sub_ok head 2#u64 bound]
      apply congrArg Result.ok
      apply UScalar.eq_of_val_eq
      unfold head
      rw [scalar.N]
      decide
    rw [hsub, bind_ok, update_ok scalar.N 0#usize _ (by decide)]
  · rw [ValidRust, value_eq]
    decide

theorem rust_scalar_invert_power_spec (a : scalar.Scalar) (ha : ValidRust a) :
    scalar.Scalar.invert a ⦃ r =>
      ValidRust r ∧ toNatRust r = toNatRust a ^ (order - 2) % order ⦄ := by
  obtain ⟨e, he, _, hev⟩ := order_minus_two_spec
  have hstart : (412#usize) - 1#usize = ok 411#usize := FieldProofs.sub_ok _ _ (by decide)
  simp only [scalar.Scalar.invert, bits_result, hstart, zeroize.Zeroizing.new, bind_ok]
  have run : scalar.Scalar.invert_loop a ⟨a⟩ 411#usize ⦃ r =>
      ValidRust r.value ∧ toNatRust r.value = toNatRust a ^ (order - 2) % order ⦄ := by
    unfold scalar.Scalar.invert_loop
    -- The accumulator represents the exponent prefix above the next bit.
    apply loop.spec_decr_nat (fun (_, i) => i.val)
      (fun (r, i) => i.val ≤ 411 ∧ ValidRust r.value ∧
        toNatRust r.value = toNatRust a ^ (toNatRust e / 2 ^ i.val) % order)
    · rintro ⟨⟨r⟩, i⟩ ⟨hi, hr, hrv⟩
      by_cases hz : i = 0#usize
      · subst i
        simpa only [scalar.Scalar.invert_loop.body, bne_self_eq_false, Bool.false_eq_true,
          ite_false, spec_ok, show (0#usize).val = 0 from rfl, pow_zero, Nat.div_one, hev] using
          And.intro hr hrv
      · have hib : 0 < i.val := by
          by_contra! h
          exact hz (UScalar.eq_of_val_eq (show i.val = 0 by omega))
        obtain ⟨j, hj, hjv, _⟩ := spec_exists (Usize.sub_spec (x := i) (y := 1#usize) hib)
        have hj' : j.val + 1 = i.val := by change j.val = i.val - 1 at hjv; omega
        obtain ⟨product, hp, hpv⟩ := arithmetic_square_spec r
        have hpBound : limbsValue product < 2^832 := by
          rw [hpv, pow_two]
          exact mul_bound hr hr
        obtain ⟨sq, hsq, hsv, hsqv⟩ := rust_scalar_reduce_wide_spec product hpBound
        have hsval : toNatRust sq = (toNatRust r * toNatRust r) % order := by
          simpa only [toNatRust, hpv, pow_two] using hsqv
        obtain ⟨w, hw, hwv, hkv⟩ := bit_index j
        let k := j &&& 63#usize
        have hw7 : w.val < 7 := by omega
        have hk64 : k.val < 64 := by
          rw [show k.val = j.val % 64 from hkv]
          exact Nat.mod_lt _ (by decide)
        obtain ⟨shifted, hshift, hmask⟩ := shift_mask e[w.val]! k hk64
        have hidx : 64 * w.val + k.val = j.val := by rw [hwv, show k.val = _ from hkv, Nat.div_add_mod]
        have hbit : (shifted &&& 1#u64).val = (toNatRust e / 2 ^ j.val) % 2 := by
          rw [hmask, ← digit_bit e w.val k.val hw7 hk64, hidx]
        let processed := toNatRust e / 2 ^ i.val
        let bit := (toNatRust e / 2 ^ j.val) % 2
        have hprefix : toNatRust e / 2 ^ j.val = 2 * processed + bit := by
          dsimp only [processed, bit]
          rw [← hj', pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
        have hsquare : toNatRust sq = toNatRust a ^ (2 * processed) % order := by
          calc
            _ = (toNatRust a ^ processed * toNatRust a ^ processed) % order := by
              rw [hsval, hrv, ← Nat.mul_mod]
            _ = _ := by rw [← pow_add, two_mul]
        have hcond : (i != 0#usize) = true := by simpa using hz
        simp +zetaHave only [scalar.Scalar.invert_loop.body, hcond, ite_true, hj, he,
          hw, index_ok e w hw7, show j &&& 63#usize = k from rfl, hshift, bind_ok, lift,
          hp, hsq, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        change spec (if (shifted &&& 1#u64) = 1#u64 then
          Std.bind (sq.mul a) (fun res => ok (cont (zeroize.Zeroizing.mk res, j)))
          else ok (cont (zeroize.Zeroizing.mk sq, j))) _
        by_cases h : (shifted &&& 1#u64) = 1#u64
        · obtain ⟨res, hres, hvalid, hv⟩ := rust_scalar_mul_spec hsv ha
          rw [ite_eq_left h, hres, bind_ok, spec_ok]
          refine ⟨⟨by change j.val ≤ 411; omega, hvalid, ?_⟩, by change j.val < i.val; omega⟩
          · have h1 : bit = 1 := hbit.symm.trans (congrArg UScalar.val h)
            change toNatRust res = toNatRust a ^ (toNatRust e / 2 ^ j.val) % order
            rw [hprefix, h1, pow_succ, hv, hsquare, Nat.mod_mul_mod]
        · rw [ite_eq_right h, spec_ok]
          refine ⟨⟨by change j.val ≤ 411; omega, hsv, ?_⟩, by change j.val < i.val; omega⟩
          · have hn : bit ≠ 1 := fun hb => h (UScalar.eq_of_val_eq (hbit.trans hb))
            have h0 : bit = 0 := by dsimp only [bit] at hn ⊢; omega
            change toNatRust sq = toNatRust a ^ (toNatRust e / 2 ^ j.val) % order
            rw [hprefix, h0, add_zero, hsquare]
    · refine ⟨by decide, ha, ?_⟩
      have hb : toNatRust e / 2 ^ 411 = 1 := by rw [hev]; decide
      change toNatRust a = toNatRust a ^ (toNatRust e / 2 ^ 411) % order
      rw [hb, pow_one, Nat.mod_eq_of_lt ha]
  obtain ⟨r, hr, hv⟩ := spec_exists run
  simp only [hr, bind_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, spec_ok]
  exact hv

/-- Inversion succeeds and returns zero on zero, and an inverse modulo nL otherwise. -/
theorem rust_scalar_invert_spec (a : scalar.Scalar) (ha : ValidRust a) :
    ∃ r, scalar.Scalar.invert a = ok r ∧ ValidRust r ∧
      (if toNatRust a = 0 then toNatRust r = 0
       else (toNatRust r * toNatRust a) % order = 1) := by
  obtain ⟨r, hr, hv, hn⟩ := spec_exists (rust_scalar_invert_power_spec a ha)
  refine ⟨r, hr, hv, ?_⟩
  split
  · rename_i hz
    have zeroPower (k : Nat) (hk : k ≠ 0) : (0 : Nat)^k % order = 0 := by
      rw [zero_pow hk, Nat.zero_mod]
    exact hn.trans ((congrArg (fun v : Nat => v ^ (order - 2) % order) hz).trans
      (zeroPower (order - 2) (by decide)))
  · rename_i hz
    let x : Fin order := ⟨toNatRust a, ha⟩
    have hx : x ≠ 0 := fun h => hz (congrArg Fin.val h)
    have hf := congrArg Fin.val (Solidus416Math.fermatNL hx)
    rw [Fin.val_pow] at hf
    change toNatRust a ^ (order - 1) % order = 1 at hf
    rw [hn, Nat.mod_mul_mod, ← pow_succ]
    rw [show order - 2 + 1 = order - 1 by decide]
    exact hf

open scalar (Scalar)
open Liquidus416Core.FieldProofs (add_ok sub_ok read_set loop_next loop_last)

/-! ### Chunked batch inversion -/

private abbrev F := Fin order

private def toResidue (a : Scalar) : F := Fin.ofNat order (toNatRust a)

private theorem residue_val {a : Scalar} (ha : ValidRust a) :
    (toResidue a).val = toNatRust a :=
  Nat.mod_eq_of_lt ha

private theorem residue_zero_iff {a : Scalar} (ha : ValidRust a) :
    toResidue a = 0 ↔ toNatRust a = 0 := by
  constructor
  · intro h
    exact (residue_val ha).symm.trans (congrArg Fin.val h)
  · intro h
    exact Fin.ext ((residue_val ha).trans h)

private theorem batch_mul_spec (a b : Scalar) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, Scalar.mul a b = ok r ∧ ValidRust r ∧ toResidue r = toResidue a * toResidue b := by
  obtain ⟨r, hr, hv, hn⟩ := rust_scalar_mul_spec ha hb
  exact ⟨r, hr, hv, Fin.ext (by rw [Fin.val_mul, residue_val hv, residue_val ha, residue_val hb, hn])⟩

private theorem batch_select_spec (a b : Scalar) (c : U8) (ha : ValidRust a) (hb : ValidRust b)
    (bit : c = 0#u8 ∨ c = 1#u8) :
    ∃ r, Scalar.Insts.SubtleConditionallySelectable.conditional_select a b c = ok r ∧
      ValidRust r ∧ (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) := by
  have ne : (0#u8 : U8) ≠ 1#u8 := by decide
  rcases bit with rfl | rfl
  · exact ⟨a, rust_scalar_conditional_select_spec a b false, ha, fun _ => rfl,
      fun h => (ne h).elim⟩
  · exact ⟨b, rust_scalar_conditional_select_spec a b true, hb,
      fun h => (ne h.symm).elim, fun _ => rfl⟩

private theorem rust_scalar_one_spec :
    ∃ r, Scalar.ONE = ok r ∧ ValidRust r ∧ toNatRust r = 1 := by
  obtain ⟨r, hr, hv, hn⟩ := rust_scalar_from_u64_spec 1#u64
  exact ⟨r, by simpa only [Scalar.ONE] using hr, hv, hn⟩

private def nonzeroValue (a : Scalar) : F :=
  if toResidue a = 0 then 1 else toResidue a

private theorem nonzeroValue_ne (a : Scalar) : nonzeroValue a ≠ 0 := by
  unfold nonzeroValue
  split
  · decide
  · assumption

private def prefixProduct (chunk : Slice Scalar) : Nat → F
  | 0 => 1
  | i + 1 => prefixProduct chunk i * nonzeroValue chunk.val[i]!

private theorem prefixProduct_ne (chunk : Slice Scalar) (i : Nat) :
    prefixProduct chunk i ≠ 0 := by
  induction i with
  | zero => change (1 : F) ≠ 0; decide
  | succ i ih => exact Solidus416Math.ECPP.mul_ne₀ ih (nonzeroValue_ne _)

private theorem batch_slice_index_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val]! := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h,
    getElem!_pos s.val i.val h]

private theorem select_nonzero (oneEl a : Scalar)
    (hone : ValidRust oneEl) (eone : toResidue oneEl = 1) (ha : ValidRust a) :
    ∃ x c, Scalar.is_zero a = ok c ∧
      Scalar.Insts.SubtleConditionallySelectable.conditional_select a oneEl c = ok x ∧
      ValidRust x ∧ toResidue x = nonzeroValue a ∧
      c = (if toResidue a = 0 then 1#u8 else 0#u8) := by
  let c : U8 := if toResidue a = 0 then 1#u8 else 0#u8
  have bit : c = 0#u8 ∨ c = 1#u8 := by unfold c; split <;> simp
  obtain ⟨x, ex, hx, e0, e1⟩ := batch_select_spec a oneEl c ha hone bit
  refine ⟨x, c, ?_, ex, hx, ?_, rfl⟩
  · simpa only [c, residue_zero_iff ha] using rust_scalar_is_zero_spec a
  · by_cases h : toResidue a = 0
    · rw [e1 (ite_eq_left h), eone, nonzeroValue, ite_eq_left h]
    · rw [e0 (ite_eq_right h), nonzeroValue, ite_eq_right h]


private def PrefixesMatch (chunk : Slice Scalar) (buf : Array Scalar 64#usize)
    (i : Nat) : Prop :=
  ∀ j < i, ValidRust buf[j]! ∧ toResidue buf[j]! = prefixProduct chunk j

private theorem batch_prefixes (oneEl : Scalar)
    (hone : ValidRust oneEl) (eone : toResidue oneEl = 1)
    (chunk : Slice Scalar) (hv : ∀ j < chunk.val.length, ValidRust chunk.val[j]!)
    (len : Usize) (hlen : len.val = chunk.val.length) (hcap : len.val ≤ 64)
    (buf : Array Scalar 64#usize) (i : Usize) (hi : i.val ≤ len.val)
    (product : Scalar) (hp : ValidRust product)
    (ep : toResidue product = prefixProduct chunk i.val)
    (hm : PrefixesMatch chunk buf i.val) :
    ∃ buf' product', Scalar.batch_invert_loop0_loop0 oneEl ⟨buf⟩ len chunk product i =
      ok (⟨buf'⟩, product', len) ∧ ValidRust product' ∧
      toResidue product' = prefixProduct chunk len.val ∧ PrefixesMatch chunk buf' len.val := by
  by_cases h : i.val < len.val
  · have hic : i.val < chunk.val.length := by omega
    obtain ⟨x, c, ez, ex, hx, nx, _⟩ := select_nonzero oneEl chunk.val[i.val]!
      hone eone (hv _ hic)
    obtain ⟨product', eprod, hprod, nprod⟩ := batch_mul_spec product x hp hx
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
    unfold Scalar.batch_invert_loop0_loop0 at er ⊢
    apply loop_next (y := (⟨buf'⟩, product', j)) _ er
    have index : i.val < (64#usize).val := by change i.val < 64; omega
    simp +zetaHave only [Scalar.batch_invert_loop0_loop0.body, show i < len from h, ite_true,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok]
    change (do
      let stored ← Array.update buf i product
      let a ← Slice.index_usize chunk i
      let c ← Scalar.is_zero a
      let x ← Scalar.Insts.SubtleConditionallySelectable.conditional_select a oneEl c
      let product' ← Scalar.mul product x
      let j ← i + 1#usize
      ok (cont (zeroize.Zeroizing.mk stored, product', j))) = _
    have next : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    simp only [update_ok buf i product index, batch_slice_index_ok chunk i hic, ez, ex, eprod,
      next, bind_tc_ok]
    rfl
  · have ei : i = len := UScalar.eq_of_val_eq (by omega)
    subst i
    refine ⟨buf, product, ?_, hp, ep, hm⟩
    unfold Scalar.batch_invert_loop0_loop0
    apply loop_last
    unfold Scalar.batch_invert_loop0_loop0.body
    exact ite_eq_right (lt_irrefl len)
termination_by len.val - i.val
decreasing_by change len.val - (i.val+1) < len.val - i.val; omega

private def IsInverse (a b : Scalar) : Prop :=
  ValidRust b ∧ (toResidue a = 0 → toResidue b = 0) ∧
    (toResidue a ≠ 0 → toResidue b * toResidue a = 1)

private theorem batch_suffix (oneEl : Scalar)
    (hone : ValidRust oneEl) (eone : toResidue oneEl = 1)
    (original : Slice Scalar)
    (hv : ∀ j < original.val.length, ValidRust original.val[j]!)
    (hcap : original.val.length ≤ 64)
    (buf : Array Scalar 64#usize) (hm : PrefixesMatch original buf original.val.length)
    (chunk : Slice Scalar) (hlen : chunk.val.length = original.val.length)
    (i : Usize) (hi : i.val ≤ original.val.length)
    (inverse : Scalar) (hinv : ValidRust inverse)
    (einv : toResidue inverse * prefixProduct original i.val = 1)
    (head : ∀ j < i.val, chunk.val[j]! = original.val[j]!)
    (tail : ∀ j, i.val ≤ j → j < original.val.length →
      IsInverse original.val[j]! chunk.val[j]!) :
    ∃ out, Scalar.batch_invert_loop0_loop1 oneEl ⟨buf⟩ chunk i inverse = ok out ∧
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
    obtain ⟨r, er, hr, nr⟩ := batch_mul_spec inverse buf[k.val]! hinv hpre
    obtain ⟨zero, ezero, hzero, nzero⟩ := rust_scalar_zero_spec
    have flag : c = 0#u8 ∨ c = 1#u8 := by rw [ec]; split <;> simp
    obtain ⟨b, eb, hb, e0, e1⟩ := batch_select_spec r zero c hr hzero flag
    obtain ⟨inverse', ei, hii, ni⟩ := batch_mul_spec inverse x hinv hx
    have prod : toResidue inverse * (prefixProduct original k.val *
        nonzeroValue original.val[k.val]!) = 1 := by
      change toResidue inverse * prefixProduct original (k.val+1) = 1
      rw [hk']
      exact einv
    have nextInv : toResidue inverse' * prefixProduct original k.val = 1 := by
      rw [ni, nx]
      calc
        _ = toResidue inverse * (prefixProduct original k.val *
          nonzeroValue original.val[k.val]!) := by
            rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (nonzeroValue _)]
        _ = 1 := prod
    have output : IsInverse original.val[k.val]! b := by
      refine ⟨hb, ?_, ?_⟩
      · intro hz
        rw [e1 (ec.trans (ite_eq_left hz))]
        exact Fin.ext ((residue_val hzero).trans nzero)
      · intro hn
        rw [e0 (ec.trans (ite_eq_right hn)), nr, epre, Lean.Grind.Semiring.mul_assoc]
        rwa [nonzeroValue, ite_eq_right hn] at prod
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
    unfold Scalar.batch_invert_loop0_loop1 at eo ⊢
    apply loop_next (y := (chunk', k, inverse')) _ eo
    have update : Slice.update chunk k b = ok chunk' := by
      simp only [Slice.update, List.getElem?_eq_getElem hkc]
      rfl
    have index : k.val < (64#usize).val := by change k.val < 64; omega
    have nonzero : i ≠ 0#usize := fun he => Nat.ne_of_gt h (congrArg UScalar.val he)
    simp only [Scalar.batch_invert_loop0_loop1.body, bne_iff_ne.mpr nonzero, ite_true,
      ek, read, ez, ex, bind_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      index_ok buf k index, er, ezero, eb, update, ei]
  · have hz : i = 0#usize := UScalar.eq_of_val_eq (by change i.val = 0; omega)
    refine ⟨chunk, ?_, hlen, fun j hj => tail j (by omega) hj⟩
    unfold Scalar.batch_invert_loop0_loop1
    apply loop_last
    simp [Scalar.batch_invert_loop0_loop1.body, hz]
termination_by i.val
decreasing_by change i.val - 1 < i.val; omega

private theorem batch_chunk (oneEl : Scalar)
    (hone : ValidRust oneEl) (eone : toResidue oneEl = 1)
    (chunk : Slice Scalar) (hv : ∀ j < chunk.val.length, ValidRust chunk.val[j]!)
    (len : Usize) (hlen : len.val = chunk.val.length) (hcap : len.val ≤ 64)
    (buf : Array Scalar 64#usize) :
    ∃ buf' product inverse out,
      Scalar.batch_invert_loop0_loop0 oneEl ⟨buf⟩ len chunk oneEl 0#usize =
        ok (⟨buf'⟩, product, len) ∧ Scalar.invert product = ok inverse ∧
      Scalar.batch_invert_loop0_loop1 oneEl ⟨buf'⟩ chunk len inverse = ok out ∧
      out.val.length = chunk.val.length ∧
      ∀ j < chunk.val.length, IsInverse chunk.val[j]! out.val[j]! := by
  obtain ⟨buf', product, ef, hp, ep, hm⟩ := batch_prefixes oneEl hone eone chunk hv
    len hlen hcap buf 0#usize (Nat.zero_le _) oneEl hone eone
    (fun j hj => (Nat.not_lt_zero j hj).elim)
  obtain ⟨inverse, ei, hi, einv⟩ := rust_scalar_invert_spec product hp
  have enz : toResidue product ≠ 0 := fun h => prefixProduct_ne chunk len.val (ep.symm.trans h)
  have eq : toResidue inverse * prefixProduct chunk len.val = 1 := by
    rw [← ep]
    have hn := mt (residue_zero_iff hp).mpr enz
    apply Fin.ext
    rw [Fin.val_mul, residue_val hi, residue_val hp]
    rw [ite_eq_right hn] at einv
    exact einv
  obtain ⟨out, eo, hlen', ho⟩ := batch_suffix oneEl hone eone chunk hv
    (by omega) buf' (hlen ▸ hm) chunk rfl len (by omega) inverse hi eq
    (fun _ _ => rfl) (fun j hj hlt => by omega)
  exact ⟨buf', product, inverse, out, ef, ei, eo, hlen', ho⟩


private theorem batch_loop (oneEl : Scalar)
    (hone : ValidRust oneEl) (eone : toResidue oneEl = 1)
    (back : Slice Scalar → Slice Scalar)
    (inputs : Slice Scalar) (hv : ∀ j < inputs.val.length, ValidRust inputs.val[j]!)
    (buf : Array Scalar 64#usize) :
    ∃ out, Scalar.batch_invert_loop0 oneEl back inputs ⟨buf⟩ = ok (back out) ∧
      out.val.length = inputs.val.length ∧
      ∀ j < inputs.val.length, IsInverse inputs.val[j]! out.val[j]! := by
  by_cases h : inputs.val.length = 0
  · refine ⟨inputs, ?_, rfl, fun j hj => (Nat.not_lt_zero j (h ▸ hj)).elim⟩
    unfold Scalar.batch_invert_loop0
    apply loop_last
    simp [Scalar.batch_invert_loop0.body, core.slice.Slice.is_empty, h]
  · let n := core.cmp.impls.OrdUsize.min (Slice.len inputs) (Slice.len buf.to_slice)
    have hn : n.val = min inputs.val.length 64 := by
      simp [n, core.cmp.impls.OrdUsize.min_val]
    have hle : n.val ≤ inputs.val.length := by rw [hn]; exact Nat.min_le_left ..
    have hcap : n.val ≤ 64 := by rw [hn]; exact Nat.min_le_right ..
    have hnpos : 0 < n.val := by rw [hn]; exact Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero h, by decide⟩
    obtain ⟨⟨⟨chunk, rest⟩, merge⟩, es, scl, srl, scv, srv, sm⟩ :=
      spec_exists (core.slice.Slice.split_at_mut.spec inputs n hle)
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
    let back' (s : Slice Scalar) := back (merge (chunk', s))
    have shorter : rest.val.length < inputs.val.length := by omega
    obtain ⟨rest', er, lr, hr⟩ := batch_loop oneEl hone eone back' rest
      (fun i hi => rv i hi ▸ hv _ (by omega)) buf₁
    let out := merge (chunk', rest')
    obtain ⟨out_val, out_len⟩ := sm chunk' rest' (lc.trans scl) (lr.trans srl)
    refine ⟨out, ?_, out_len, ?_⟩
    · unfold Scalar.batch_invert_loop0 at er ⊢
      apply loop_next (y := (back', rest, ⟨buf₁⟩)) _ er
      simp +zetaHave only [Scalar.batch_invert_loop0.body, core.slice.Slice.is_empty,
        show inputs.length ≠ 0 from h, decide_false, lift, bind_ok, Bool.false_eq_true,
        ite_false, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        ← show n = core.cmp.impls.OrdUsize.min (Slice.len inputs)
          (Slice.len buf.to_slice) from rfl, es]
      change (do
        let (prefixes, product, i) ←
          Scalar.batch_invert_loop0_loop0 oneEl ⟨buf⟩ n chunk oneEl 0#usize
        let inv ← Scalar.invert product
        let updated ← Scalar.batch_invert_loop0_loop1 oneEl prefixes chunk i inv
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

/-- Every canonical input is inverted modulo the subgroup order, with zeros preserved. -/
theorem rust_scalar_batch_invert_spec (inputs : Slice Scalar)
    (hv : ∀ i < inputs.val.length, ValidRust inputs.val[i]!) :
    ∃ out, Scalar.batch_invert inputs = ok out ∧ out.val.length = inputs.val.length ∧
      (∀ i < out.val.length, ValidRust out.val[i]!) ∧
      ∀ i < inputs.val.length,
        if toNatRust inputs.val[i]! = 0 then toNatRust out.val[i]! = 0
        else (toNatRust out.val[i]! * toNatRust inputs.val[i]!) % order = 1 := by
  obtain ⟨oneEl, eo, ho, no⟩ := rust_scalar_one_spec
  have one : toResidue oneEl = 1 := Fin.ext ((residue_val ho).trans no)
  obtain ⟨out, er, len, spec⟩ := batch_loop oneEl ho one (fun s => s) inputs hv
    (Array.repeat 64#usize oneEl)
  refine ⟨out, by simp only [Scalar.batch_invert, eo, er, bind_ok, zeroize.Zeroizing.new],
    len, fun i hi => (spec i (len ▸ hi)).1, ?_⟩
  intro i hi
  obtain ⟨valid, zero, inv⟩ := spec i hi
  have inputZero := residue_zero_iff (hv i hi)
  by_cases h : toNatRust inputs.val[i]! = 0
  · rw [ite_eq_left h]
    exact (residue_zero_iff valid).mp (zero (inputZero.mpr h))
  · rw [ite_eq_right h]
    have eq := congrArg Fin.val (inv (mt inputZero.mp h))
    rw [Fin.val_mul, residue_val valid, residue_val (hv i hi)] at eq
    exact eq

end Liquidus416Core.ScalarProofs
