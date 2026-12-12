import Solidus416Core.FieldCompleteProofs
import Solidus416Core.ScalarProofs
import Solidus416Math.PrimeN

open Aeneas Aeneas.Std Result ControlFlow WP solidus416
open Solidus416Core.ScalarProofs
open Solidus416Core.FieldProofs (decodeBytes fromLEBytes_nat)

namespace Solidus416Core.ScalarCompleteProofs

set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

export Solidus416Core.FieldCompleteProofs (array_ct_eq_spec)
export Solidus416Core.FieldProofs (array_ext_of_reads array_write_loop_spec loop_next loop_last)
export Solidus416Core.ScalarProofs (spec_exists)

local notation "radix" => (18446744073709551616 : Nat)
private abbrev order := Solidus416Math.n

def digits (base : Nat) (digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => digits base digit n + base ^ n * digit n

private abbrev word {N : Usize} (a : Std.Array U64 N) (i : Nat) : Nat :=
  a.val[i]!.val

abbrev byte {N : Usize} (a : Std.Array U8 N) (i : Nat) : Nat :=
  a.val[i]!.val

/-- Interpret the Rust array as an unsigned little-endian byte string. -/
def bytesToNat {N : Usize} (bs : Std.Array U8 N) : Nat := digits 256 (byte bs) N.val

private theorem digits_congr {b n : Nat} {f g : Nat → Nat}
    (h : ∀ k < n, f k = g k) : digits b f n = digits b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits, digits, ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem digits_split (b : Nat) (f : Nat → Nat) (m n : Nat) :
    digits b f (m + n) = digits b f m + b ^ m * digits b (fun k => f (m + k)) n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    change digits b f (m + n) + b ^ (m + n) * f (m + n) = _
    rw [ih, Nat.pow_add, digits]
    ring

private theorem digits_lt {b : Nat} (hb : 0 < b) {f : Nat → Nat} {n : Nat}
    (h : ∀ k < n, f k < b) : digits b f n < b ^ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have hlo := ih (fun k hk => h k (by omega))
    have hm := Nat.mul_le_mul_left (b ^ n) (Nat.le_sub_one_of_lt (h n (by omega)))
    have he : b ^ n * (b - 1) + b ^ n = b ^ n * b := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    rw [digits, pow_succ]
    omega

private theorem word_lt (x : U64) : x.val < radix := limb_lt x

private theorem read_eq {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N)
    (i : Usize) (h : i.val < N.val) : a.index_usize i = ok a.val[i.val]! := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hi, getElem!_pos a.val i.val hi]

private theorem update_eq {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize)
    (x : T) (h : i.val < N.val) : a.update i x = ok (a.set i x) := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.update, Std.Array.set, List.getElem?_eq_getElem hi]

private theorem set_at {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N)
    (i : Usize) (x : T) (h : i.val < N.val) : (a.set i x).val[i.val]! = x := by
  simpa only [Std.Array.getElem!_Nat_eq] using
    Std.Array.getElem!_Nat_set_eq a i i.val x ⟨rfl, by simpa using h⟩

private theorem set_other {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N)
    (i : Usize) (x : T) {j : Nat} (h : i.val ≠ j) :
    (a.set i x).val[j]! = a.val[j]! := by
  simpa only [Std.Array.getElem!_Nat_eq] using Std.Array.getElem!_Nat_set_ne a i j x h

private theorem repeat_at {T : Type} [Inhabited T] {N : Usize} (x : T)
    (i : Nat) (hi : i < N.val) : (Std.Array.repeat N x).val[i]! = x := by
  have h : i < (List.replicate N.val x).length := by simpa using hi
  rw [Std.Array.repeat_val, getElem!_pos (List.replicate N.val x) i h, List.getElem_replicate]

private theorem array_ext {T : Type} [Inhabited T] {N : Usize} {a b : Std.Array T N}
    (h : ∀ k < N.val, a.val[k]! = b.val[k]!) : a = b := by
  apply Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro k ha hb
    rw [← getElem!_pos a.val k ha, ← getElem!_pos b.val k hb]
    exact h k (by simpa using ha)

private theorem usize_lt (i j : Usize) : i < j ↔ i.val < j.val := Iff.rfl

private theorem small_usize : 1024 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]

private theorem next_index (i : Usize) (h : i.val < 1024) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  spec_exists (Usize.add_spec (by have := small_usize; change i.val + 1 ≤ Usize.max; omega))

private theorem word_offset (i : Usize) (h : i.val < 15) :
    ∃ j, 8#usize * i = ok j ∧ j.val = 8 * i.val :=
  spec_exists (Usize.mul_spec (by have := small_usize; change 8 * i.val ≤ Usize.max; omega))

private theorem add_offset (j k : Usize) (h : j.val + k.val ≤ 1024) :
    ∃ m, j + k = ok m ∧ m.val = j.val + k.val :=
  spec_exists (Usize.add_spec (h.trans small_usize))

private theorem zero_value : toNatRust (Std.Array.repeat 7#usize 0#u64) = 0 := by decide

private theorem zero_result : scalar.Scalar.ZERO = ok (Std.Array.repeat 7#usize 0#u64) := by
  rw [scalar.Scalar.ZERO]
  rfl

private theorem one_result : scalar.Scalar.ONE =
    ok (Std.Array.make 7#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]) := by
  rw [scalar.Scalar.ONE]
  rfl

theorem rust_scalar_sub_trait_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.Insts.CoreOpsArithSubShared0ScalarScalar.sub a b = ok r ∧ ValidRust r ∧
      (toNatRust r + toNatRust b) % Solidus416Math.n = toNatRust a % Solidus416Math.n :=
  rust_scalar_sub_spec ha hb

theorem rust_scalar_mul_trait_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a * toNatRust b) % Solidus416Math.n :=
  rust_scalar_mul_spec ha hb

theorem rust_scalar_sub_value_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.sub a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a + order - toNatRust b) % order := by
  obtain ⟨r, hr, hv, h⟩ := rust_scalar_sub_spec ha hb
  let difference := toNatRust a + order - toNatRust b
  have sum_eq : difference + toNatRust b = toNatRust a + order :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_left ..))
  have both : (toNatRust r + toNatRust b) % order = (difference + toNatRust b) % order := by
    rw [h, sum_eq, Nat.add_mod_right]
  have cancel : toNatRust r % order = difference % order := by
    have eq := congrArg (fun x => (x + (order - toNatRust b)) % order) both
    have add_back : toNatRust b + (order - toNatRust b) = order :=
      Nat.add_sub_of_le (Nat.le_of_lt hb)
    simpa only [Nat.mod_add_mod, Nat.add_assoc, add_back, Nat.add_mod_right] using eq
  exact ⟨r, hr, hv, (Nat.mod_eq_of_lt hv).symm.trans cancel⟩

theorem rust_scalar_neg_trait_spec {a : scalar.Scalar} (ha : ValidRust a) :
    ∃ r, scalar.Scalar.Insts.CoreOpsArithNegScalar.neg a = ok r ∧ ValidRust r ∧
      (toNatRust r + toNatRust a) % order = 0 :=
  rust_scalar_neg_spec ha

theorem rust_scalar_zero_spec :
    ∃ r, scalar.Scalar.ZERO = ok r ∧ ValidRust r ∧ toNatRust r = 0 :=
  ⟨Std.Array.repeat 7#usize 0#u64, zero_result,
    by rw [ValidRust, zero_value]; exact Solidus416Math.n_pos, zero_value⟩

theorem rust_scalar_one_spec :
    ∃ r, scalar.Scalar.ONE = ok r ∧ ValidRust r ∧ toNatRust r = 1 :=
  by
    obtain ⟨r, hr, hv, hn⟩ := rust_scalar_from_u64_spec 1#u64
    exact ⟨r, by simpa only [scalar.Scalar.ONE] using hr, hv, hn⟩

theorem order_minus_one_spec :
    ∃ r, scalar.ORDER_MINUS_ONE = ok r ∧ ValidRust r ∧ toNatRust r = order - 1 := by
  let r := scalar.ORDER.set 0#usize 12872805364538678348#u64
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [scalar.ORDER_MINUS_ONE, read_eq scalar.ORDER 0#usize (by decide), bind_ok]
    have hsub : scalar.ORDER.val[(0#usize).val]! - 1#u64 = ok 12872805364538678348#u64 := by
      rw [scalar.ORDER]
      rfl
    rw [hsub, bind_ok, update_eq scalar.ORDER 0#usize _ (by decide)]
  · change toNatRust r < order
    unfold r
    rw [scalar.ORDER]
    decide
  · unfold r
    rw [scalar.ORDER]
    decide

theorem rust_scalar_minus_one_spec :
    ∃ r, scalar.Scalar.MINUS_ONE = ok r ∧ ValidRust r ∧ toNatRust r = order - 1 := by
  obtain ⟨r, hr, hv, hn⟩ := order_minus_one_spec
  exact ⟨r, by simp only [scalar.Scalar.MINUS_ONE, hr, bind_ok], hv, hn⟩

theorem rust_scalar_zeroize_spec (a : scalar.Scalar) :
    ∃ r, scalar.Scalar.Insts.ZeroizeZeroize.zeroize a = ok r ∧ ValidRust r ∧ toNatRust r = 0 :=
  ⟨Std.Array.repeat 7#usize 0#u64,
    by simp only [scalar.Scalar.Insts.ZeroizeZeroize.zeroize,
      Solidus416Core.FieldProofs.zeroize_u64_array, bind_ok],
    by rw [ValidRust, zero_value]; exact Solidus416Math.n_pos, zero_value⟩

private theorem digits_cons (x : U8) (xs : List U8) :
    digits 256 (fun k => (x :: xs)[k]!.val) (xs.length + 1) =
      x.val + 256 * digits 256 (fun k => xs[k]!.val) xs.length := by
  rw [show xs.length + 1 = 1 + xs.length by omega, digits_split]
  have hd : digits 256 (fun k => (x :: xs)[k]!.val) 1 = x.val := by
    simp only [digits, List.getElem!_cons_zero, pow_zero, one_mul, zero_add]
  rw [hd, pow_one]
  congr 1
  exact congrArg (256 * ·) (digits_congr (fun k _ => by rw [Nat.add_comm 1, List.getElem!_cons_succ]))

theorem decodeBytes_digits (xs : List U8) :
    decodeBytes xs = digits 256 (fun k => xs[k]!.val) xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [decodeBytes, ih, List.length_cons, digits_cons]

private def chunk {N : Usize} (bs : Std.Array U8 N) (i : Nat) : Std.Array U8 8#usize :=
  Std.Array.make 8#usize
    [bs.val[8 * i]!, bs.val[8 * i + 1]!, bs.val[8 * i + 2]!, bs.val[8 * i + 3]!,
     bs.val[8 * i + 4]!, bs.val[8 * i + 5]!, bs.val[8 * i + 6]!, bs.val[8 * i + 7]!]

private theorem chunk_value {N : Usize} (bs : Std.Array U8 N) (i : Nat) :
    (core.num.U64.from_le_bytes (chunk bs i)).val =
      digits 256 (fun k => byte bs (8 * i + k)) 8 := by
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_nat,
    decodeBytes_digits, Std.Array.property]
  rfl

private theorem digits_group (f : Nat → Nat) (n : Nat) :
    digits radix (fun i => digits 256 (fun k => f (8 * i + k)) 8) n =
      digits 256 f (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits, ih, Nat.mul_succ, digits_split]
    rw [show radix = 256 ^ 8 from rfl, ← pow_mul]

private theorem read_chunk_byte {N : Usize} (bs : Std.Array U8 N)
    (i : Usize) (hbytes : 8 * (i.val + 1) ≤ N.val)
    (off : Usize) (hoff : off.val = 8 * i.val) (k : Usize) (hk : k.val < 8)
    (hi : i.val < 15) {T : Type} (next : U8 → Result T) :
    (do
      let j ← off + k
      let x ← bs.index_usize j
      next x) = next bs.val[8 * i.val + k.val]! := by
  obtain ⟨j, hj, hjv⟩ := add_offset off k (by omega)
  rw [hj, bind_ok, read_eq bs j (by omega), bind_ok, hjv, hoff]

private theorem unpack_spec {N B : Usize} (words : Usize) (bs : Std.Array U8 B)
    (hw : words.val ≤ N.val) (hmax : words.val ≤ 15) (hbytes : 8 * words.val ≤ B.val) :
    scalar.unpack_words N words bs ⦃ r =>
      digits radix (word r) words.val = digits 256 (byte bs) (8 * words.val) ∧
      (∀ k, words.val ≤ k → k < N.val → r.val[k]! = 0#u64) ⦄ := by
  unfold scalar.unpack_words scalar.unpack_words_loop
  apply loop.spec_decr_nat (fun (_, i) => words.val - i.val)
    (fun (p, i) => i.val ≤ words.val ∧
      (∀ k < i.val, word p k = (core.num.U64.from_le_bytes (chunk bs k)).val) ∧
      (∀ k, i.val ≤ k → k < N.val → p.val[k]! = 0#u64))
  · rintro ⟨p, i⟩ ⟨hi, hlo, hhi⟩
    by_cases h : i.val < words.val
    · have hib : 8 * (i.val + 1) ≤ B.val := by omega
      have himax : i.val < 15 := by omega
      have hin : i.val < N.val := by omega
      obtain ⟨off, hoff, hoffv⟩ := word_offset i himax
      obtain ⟨next, hn, hnv⟩ := next_index i (by omega)
      let x := core.num.U64.from_le_bytes (chunk bs i.val)
      have rd (k : Usize) (hk : k.val < 8) {T : Type} (f : U8 → Result T) :=
        read_chunk_byte bs i hib off hoffv k hk himax f
      simp +zetaHave only [scalar.unpack_words_loop.body, usize_lt, h, ite_true, hoff, bind_ok,
        read_eq bs off (by omega : off.val < B.val),
        rd 1#usize (by decide), rd 2#usize (by decide), rd 3#usize (by decide),
        rd 4#usize (by decide), rd 5#usize (by decide), rd 6#usize (by decide),
        rd 7#usize (by decide), hoffv, lift]
      change spec (Std.bind (p.update i x) (fun p' =>
        Std.bind (i + 1#usize) (fun i' => ok (cont (p', i'))))) _
      rw [update_eq p i x hin, bind_ok, hn, bind_ok, spec_ok]
      refine ⟨⟨by change next.val ≤ words.val; omega, ?_, ?_⟩, ?_⟩
      · intro k hk
        change k < next.val at hk
        by_cases he : i.val = k
        · subst k
          exact congrArg UScalar.val (set_at p i x hin)
        · exact (congrArg UScalar.val (set_other p i x he)).trans (hlo k (by omega))
      · intro k hk hkn
        change next.val ≤ k at hk
        rw [set_other p i x (by omega), hhi k (by omega) hkn]
      · change words.val - next.val < words.val - i.val
        omega
    · simp only [scalar.unpack_words_loop.body, usize_lt, h, ite_false, spec_ok]
      have he : i.val = words.val := by omega
      rw [he] at hlo hhi
      refine ⟨?_, hhi⟩
      rw [← digits_group]
      exact digits_congr (fun k hk => (hlo k hk).trans (chunk_value bs k))
  · exact ⟨Nat.zero_le _, fun k hk => (Nat.not_lt_zero k hk).elim, fun k _ hk => repeat_at _ k hk⟩

private theorem unpack52_spec (bs : Std.Array U8 52#usize) :
    ∃ a, scalar.unpack_52 bs = ok a ∧ toNatRust a = bytesToNat bs := by
  obtain ⟨a, ha, hv, _⟩ := spec_exists
    (unpack_spec (N := 7#usize) 6#usize bs (by decide) (by decide) (by decide))
  let chunk := Std.Array.make 4#usize [bs.val[48]!, bs.val[49]!, bs.val[50]!, bs.val[51]!]
  let w := core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes chunk)
  let out := a.set 6#usize w
  refine ⟨out, ?_, ?_⟩
  · simp only [scalar.unpack_52, ha, read_eq bs 48#usize (by decide), read_eq bs 49#usize (by decide),
      read_eq bs 50#usize (by decide), read_eq bs 51#usize (by decide), lift, bind_ok, w, chunk, out,
      update_eq a 6#usize _ (by decide)]
    rfl
  · change digits radix (word a) 6 = digits 256 (byte bs) 48 at hv
    have hlow : digits radix (word out) 6 = digits radix (word a) 6 :=
      digits_congr (fun k hk => congrArg UScalar.val (set_other a 6#usize w (by change 6 ≠ k; omega)))
    have htop : word out 6 = digits 256 (fun k => byte bs (48+k)) 4 := by
      have e : out.val[6]! = w := set_at a 6#usize w (by decide)
      change (out.val[6]!).val = _
      rw [e]
      change (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes chunk)).val = _
      rw [core.convert.num.FromU64U32.from_val_eq]
      change (BitVec.fromLEBytes (chunk.val.map U8.bv)).toNat = _
      rw [fromLEBytes_nat, decodeBytes_digits, Std.Array.property]
      rfl
    change digits radix (word out) 7 = digits 256 (byte bs) (48+4)
    rw [digits, hlow, htop, hv, digits_split]
    rfl

theorem rust_scalar_from_bytes_mod_order_wide_spec (bs : Std.Array U8 104#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order_wide bs = ok r ∧
      ValidRust r ∧ toNatRust r = bytesToNat bs % order := by
  obtain ⟨a, ha, hn, _⟩ := spec_exists
    (unpack_spec (N := 14#usize) 13#usize bs (by decide) (by decide) (by decide))
  obtain ⟨r, hr, hv, hm⟩ := rust_scalar_reduce_wide_prefix_spec a
  refine ⟨r, ?_, hv, ?_⟩
  · simpa only [scalar.Scalar.from_bytes_mod_order_wide, scalar.unpack_104, ha, bind_ok] using hr
  · rw [hm]
    exact congrArg (· % order) hn

private theorem widen_scalar (a : scalar.Scalar) :
    ∃ wide,
      scalar.Scalar.from_bytes_mod_order_loop (Std.Array.repeat 14#usize 0#u64) a 0#usize =
        ok wide ∧ decode (digit wide) 13 = toNatRust a := by
  have hrun : scalar.Scalar.from_bytes_mod_order_loop (Std.Array.repeat 14#usize 0#u64)
      a 0#usize ⦃ r => ∀ k < 14, r.val[k]! = if k < 7 then a.val[k]! else 0#u64 ⦄ := by
    unfold scalar.Scalar.from_bytes_mod_order_loop
    apply loop.spec_decr_nat (fun (_, i) => 7 - i.val)
      (fun (out, i) => i.val ≤ 7 ∧ ∀ k < 14, out.val[k]! = if k < i.val then a.val[k]! else 0#u64)
    · rintro ⟨out, i⟩ ⟨hi, hwords⟩
      by_cases h : i.val < 7
      · obtain ⟨j, hj, hjv⟩ := next_index i (by omega)
        have h14 : i.val < (14#usize).val := by change i.val < 14; omega
        simp +zetaHave only [scalar.Scalar.from_bytes_mod_order_loop.body, show i < 7#usize from h,
          ite_true, read_eq a i h, bind_ok]
        change spec (do
          let out' ← out.update i a.val[i.val]!
          let j' ← i + 1#usize
          ok (cont (out', j'))) _
        rw [update_eq out i _ h14, bind_ok, hj, bind_ok, spec_ok]
        refine ⟨⟨by change j.val ≤ 7; omega, ?_⟩, by change 7-j.val < 7-i.val; omega⟩
        intro k hk
        change (out.set i _).val[k]! = if k < j.val then a.val[k]! else 0#u64
        by_cases eq : i.val = k
        · subst k
          rw [set_at out i _ h14, ite_eq_left (by omega)]
        · rw [set_other out i _ eq, hwords k hk]
          have same : k < i.val ↔ k < j.val := by omega
          by_cases hc : k < i.val
          · rw [ite_eq_left hc, ite_eq_left (same.mp hc)]
          · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (same.mpr h'))]
      · simp only [scalar.Scalar.from_bytes_mod_order_loop.body, show ¬ i < 7#usize from h,
          ite_false, spec_ok]
        have eq : i.val = 7 := by omega
        simpa only [eq] using hwords
    · refine ⟨by decide, ?_⟩
      intro k hk
      exact repeat_at 0#u64 k hk
  obtain ⟨wide, hw, hn⟩ := spec_exists hrun
  refine ⟨wide, hw, ?_⟩
  change decode (digit wide) (7+6) = decode (digit a) 7
  rw [decode_split]
  have hlo : decode (digit wide) 7 = decode (digit a) 7 :=
    decode_congr (fun k hk => congrArg UScalar.val ((hn k (by omega)).trans (ite_eq_left hk)))
  have hhi : decode (fun k => digit wide (7+k)) 6 = 0 := by
    have hz : ∀ m ≤ 6, decode (fun k => digit wide (7+k)) m = 0 := by
      intro m
      induction m with
      | zero => intro; rfl
      | succ m ih =>
        intro hm
        have eq : digit wide (7+m) = 0 :=
          congrArg UScalar.val ((hn (7+m) (by omega)).trans (ite_eq_right (by omega)))
        rw [decode, ih (by omega), eq, Nat.mul_zero, Nat.add_zero]
    exact hz 6 (by decide)
  rw [hlo, hhi, Nat.mul_zero, Nat.add_zero]

theorem rust_scalar_from_bytes_mod_order_spec (bs : Std.Array U8 52#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order bs = ok r ∧
      ValidRust r ∧ toNatRust r = bytesToNat bs % order := by
  obtain ⟨a, ha, hn⟩ := unpack52_spec bs
  obtain ⟨wide, hw, hwide⟩ := widen_scalar a
  obtain ⟨r, hr, hv, hm⟩ := rust_scalar_reduce_wide_prefix_spec wide
  refine ⟨r, ?_, hv, by rw [hm, hwide, hn]⟩
  simp only [scalar.Scalar.from_bytes_mod_order, ha, hw, hr, bind_ok]

private def selectWord (a b : U64) (choice : U8) : U64 :=
  if choice == 1#u8 then b
  else if choice == 0#u8 then a
  else a ^^^ (U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice) &&& (a ^^^ b))

/-- The raw extracted choice byte always gives a successful limbwise selection. -/
theorem rust_scalar_conditional_select_raw_spec (a b : scalar.Scalar) (choice : U8) :
    ∃ r, scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      ∀ k < 7, r.val[k]! =
        (if choice == 1#u8 then b.val[k]!
         else if choice == 0#u8 then a.val[k]!
         else a.val[k]! ^^^ (U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice) &&&
           (a.val[k]! ^^^ b.val[k]!))) := by
  apply spec_exists
  unfold scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select
    scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select_loop
  simp only [Std.bind_pure]
  apply loop.spec_decr_nat (fun (_, _, _, i) => 7 - i.val)
    (fun (a', b', p, i) => a' = a ∧ b' = b ∧ i.val ≤ 7 ∧
      (∀ k < i.val, p.val[k]! = selectWord a.val[k]! b.val[k]! choice))
  · rintro ⟨a', b', p, i⟩ ⟨hea, heb, hi, hp⟩
    subst a'
    subst b'
    by_cases h : i.val < 7
    · obtain ⟨next, hn, hnv⟩ := next_index i (by omega)
      let x := selectWord a.val[i.val]! b.val[i.val]! choice
      have hsel : U64.Insts.SubtleConditionallySelectable.conditional_select
          a.val[i.val]! b.val[i.val]! choice = ok x := by
        unfold U64.Insts.SubtleConditionallySelectable.conditional_select x selectWord
        split
        · rfl
        · split <;> rfl
      simp +zetaHave only [scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        usize_lt, show (7#usize).val = 7 from rfl, h, ite_true, read_eq a i h, read_eq b i h,
        bind_ok, hsel, update_eq p i x h, hn, spec_ok]
      refine ⟨⟨trivial, trivial, by omega, ?_⟩, ?_⟩
      · intro k hk
        change k < next.val at hk
        by_cases he : i.val = k
        · subst k
          exact set_at p i x h
        · rw [set_other p i x he, hp k (by omega)]
      · omega
    · simp only [scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        usize_lt, show (7#usize).val = 7 from rfl, h, ite_false, spec_ok]
      exact fun k hk => hp k (by omega)
  · exact ⟨rfl, rfl, by decide, fun k hk => (Nat.not_lt_zero k hk).elim⟩

/-- A Rust `Choice` carries 0 or 1. The raw extracted byte type admits other values. -/
theorem rust_scalar_conditional_select_spec {a b : scalar.Scalar} (ha : ValidRust a)
    (hb : ValidRust b) {choice : subtle.Choice} (hc : choice = 0#u8 ∨ choice = 1#u8) :
    ∃ r, scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ∧ ValidRust r := by
  obtain ⟨r, hr, hx⟩ := rust_scalar_conditional_select_raw_spec a b choice
  have ha' (h : choice = 0#u8) : r = a := by
    apply array_ext
    intro k hk
    simpa only [h, show (0#u8 == 1#u8) = false from rfl, Bool.false_eq_true, ite_false,
      show (0#u8 == 0#u8) = true from rfl, ite_true] using hx k hk
  have hb' (h : choice = 1#u8) : r = b := by
    apply array_ext
    intro k hk
    simpa only [h, show (1#u8 == 1#u8) = true from rfl, ite_true] using hx k hk
  exact ⟨r, hr, ha', hb', hc.elim (fun h => ha' h ▸ ha) (fun h => hb' h ▸ hb)⟩


theorem rust_scalar_from_canonical_bytes_spec (bs : Std.Array U8 52#usize) :
    ∃ opt, scalar.Scalar.from_canonical_bytes bs = ok opt ∧ ValidRust opt.value ∧
      opt.flag = (if bytesToNat bs < order then 1#u8 else 0#u8) ∧
      toNatRust opt.value = (if bytesToNat bs < order then bytesToNat bs else 0) ∧
      (order ≤ bytesToNat bs → opt.value = Std.Array.repeat 7#usize 0#u64) := by
  obtain ⟨a, ha, hn⟩ := unpack52_spec bs
  obtain ⟨⟨d, c⟩, he, borrow, hc, mass⟩ := spec_exists (sub_limbs_spec a scalar.ORDER)
  change c = choice borrow at hc
  subst c
  have hd := prefix_lt d 7
  change toNatRust d < radix ^ 7 at hd
  change toNatRust d + toNatRust scalar.ORDER = toNatRust a + radix ^ 7 * borrow.toNat at mass
  rw [show toNatRust scalar.ORDER = order from order_value, hn] at mass
  obtain ⟨r, hr, words⟩ := rust_scalar_conditional_select_raw_spec
    (Std.Array.repeat 7#usize 0#u64) a (choice borrow)
  obtain ⟨_, hw⟩ := _root_.Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨0#u64, rfl⟩) d
  refine ⟨⟨r, choice borrow⟩, ?_, ?_⟩
  · simp only [scalar.Scalar.from_canonical_bytes, ha, he, zero_result, subtle.CtOption.new, bind_ok]
    change Std.bind (Array.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) d) (fun _ =>
        Std.bind (scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select
          (Std.Array.repeat 7#usize 0#u64) a (choice borrow))
          (fun result => ok (subtle.CtOption.mk result (choice borrow)))) = _
    rw [hw, bind_ok, hr, bind_ok]
  · change ValidRust r ∧ choice borrow = _ ∧ toNatRust r = _ ∧
      (order ≤ bytesToNat bs → r = Std.Array.repeat 7#usize 0#u64)
    cases borrow
    · have h : ¬ bytesToNat bs < order := by
        change toNatRust d + order = bytesToNat bs at mass
        omega
      have eq : r = Std.Array.repeat 7#usize 0#u64 := by
        apply array_ext
        intro k hk
        simpa only [show choice false = 0#u8 from rfl, show (0#u8 == 1#u8) = false from rfl,
          show (0#u8 == 0#u8) = true from rfl, Bool.false_eq_true, ite_false, ite_true] using words k hk
      rw [eq, ite_eq_right h, ite_eq_right h]
      exact ⟨by rw [ValidRust, zero_value]; exact Solidus416Math.n_pos, rfl, zero_value, fun _ => rfl⟩
    · have h : bytesToNat bs < order := by
        change toNatRust d + order = bytesToNat bs + radix ^ 7 at mass
        omega
      have eq : r = a := by
        apply array_ext
        intro k hk
        simpa only [show choice true = 1#u8 from rfl, show (1#u8 == 1#u8) = true from rfl,
          ite_true] using words k hk
      rw [eq, ite_eq_left h, ite_eq_left h]
      exact ⟨by rwa [ValidRust, hn], rfl, hn, fun le => (Nat.not_lt_of_ge le h).elim⟩

private theorem digits_injective {f g : Nat → Nat} (n : Nat)
    (hf : ∀ k < n, f k < radix) (hg : ∀ k < n, g k < radix)
    (h : digits radix f n = digits radix g n) : ∀ k < n, f k = g k := by
  induction n with
  | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    have hfp : ∀ k < n, f k < radix := fun k hk => hf k (by omega)
    have hgp : ∀ k < n, g k < radix := fun k hk => hg k (by omega)
    have hf' := digits_lt (by decide : 0 < radix) hfp
    have hg' := digits_lt (by decide : 0 < radix) hgp
    rw [digits, digits] at h
    have he := congrArg (· % radix ^ n) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf', Nat.mod_eq_of_lt hg'] at he
    intro k hk
    by_cases hk' : k < n
    · exact ih hfp hgp he k hk'
    · have hk'' : k = n := by omega
      rw [hk'']
      rw [he] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < radix)) (Nat.add_left_cancel h)

theorem scalar_value_injective : Function.Injective toNatRust := by
  intro a b h
  apply array_ext
  intro k hk
  apply UScalar.eq_of_val_eq
  exact digits_injective 7 (fun _ _ => word_lt _) (fun _ _ => word_lt _) h k hk

/-- Limb comparison computes equality of the represented integers. -/
theorem rust_scalar_ct_eq_spec (a b : scalar.Scalar) :
    scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if toNatRust a = toNatRust b then 1#u8 else 0#u8) := by
  have hv : (a = b) ↔ toNatRust a = toNatRust b :=
    ⟨congrArg toNatRust, fun h => scalar_value_injective h⟩
  have cmp (x y : U64) :
      _root_.U64.Insts.SubtleConstantTimeEq.ct_eq x y = ok (if x = y then 1#u8 else 0#u8) := by
    simp [_root_.U64.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]
  simp only [scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok,
    array_ct_eq_spec solidus416.U64.Insts.SubtleConstantTimeEq cmp, hv]

theorem rust_scalar_is_zero_spec (a : scalar.Scalar) :
    scalar.Scalar.is_zero a = ok (if toNatRust a = 0 then 1#u8 else 0#u8) := by
  simp only [scalar.Scalar.is_zero, zero_result, bind_ok, rust_scalar_ct_eq_spec, zero_value]

private theorem bytes_digits (base n : Nat) (f : Nat → Nat) :
    digits base f n = Solidus416Core.FieldProofs.leDigits base n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 = 1+n by omega, digits_split]
    simp only [digits, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.zero_add, ih]
    rw [show 1+n = n+1 by omega, Solidus416Core.FieldProofs.leDigits]
    apply congrArg (fun x => f 0 + base*x)
    apply Solidus416Core.FieldProofs.leDigits_congr
    intro k _
    rw [Nat.add_comm]

private theorem scalar_byte_digit (a : scalar.Scalar) (j k : Nat) (hj : j < 7) (hk : k < 8) :
    toNatRust a / 256 ^ (8*j+k) % 256 = word a j / 256 ^ k % 256 := by
  have hlo : digits radix (word a) j < radix^j :=
    digits_lt (by decide) (fun _ _ => word_lt _)
  have hs := digits_split radix (word a) j (7-j)
  rw [show j+(7-j)=7 by omega] at hs
  have hdiv : toNatRust a / radix^j = digits radix (fun z => word a (j+z)) (7-j) := by
    change digits radix (word a) 7 / radix^j = _
    rw [hs, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hup := digits_split radix (fun z => word a (j+z)) 1 (7-j-1)
  rw [show 1+(7-j-1)=7-j by omega] at hup
  have hd : digits radix (fun z => word a (j+z)) 1 = word a j := by simp [digits]
  have hr : radix = 256^k * (256 * 256^(7-k)) := by
    rw [← pow_succ' 256 (7-k), ← pow_add, show k + (7-k+1) = 8 by omega]
    rfl
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
  change (toNatRust a / radix^j / 256^k) % 256 = _
  rw [hdiv, hup, hd, pow_one, hr, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
    mul_assoc, Nat.add_mul_mod_self_left]

private theorem scalar_byte_step (a : scalar.Scalar) (out : Std.Array U8 52#usize)
    (i : Usize) (hi : i.val < 52) :
    ∃ v j, scalar.Scalar.to_bytes_loop.body a out i = ok (cont (a, out.set i v, j)) ∧
      j.val = i.val + 1 ∧ v.val = toNatRust a / 256 ^ i.val % 256 := by
  have hsize : (3#i32).val < (UScalarTy.Usize.numBits : Int) := by
    have bound := System.Platform.le_numBits
    change 3 < (System.Platform.numBits : Int)
    omega
  obtain ⟨w, hw, hwv, _⟩ :=
    spec_exists (UScalar.ShiftRight_IScalar_spec i 3#i32 (by decide) hsize)
  have hword : w.val = i.val / 8 := by
    simpa only [Nat.shiftRight_eq_div_pow, show (3#i32).toNat = 3 from rfl,
      Nat.reducePow] using hwv
  let k := i &&& 7#usize
  have hk : k.val = i.val % 8 := Nat.and_two_pow_sub_one_eq_mod i.val 3
  have hmax := small_usize
  obtain ⟨b, hb, hbv⟩ := spec_exists
    (Usize.mul_spec (x := 8#usize) (y := k) (by change 8*k.val ≤ Usize.max; omega))
  have hbval : b.val = 8*k.val := hbv
  have h7 : w.val < 7 := by omega
  have h64 : b.val < 64 := by omega
  obtain ⟨shifted, hs, hsv, _⟩ :=
    spec_exists (U64.ShiftRight_spec a.val[w.val]! b h64)
  obtain ⟨j, hj, hjv⟩ := next_index i (by omega)
  refine ⟨UScalar.cast .U8 shifted, j, ?_, hjv, ?_⟩
  · simp +zetaHave only [scalar.Scalar.to_bytes_loop.body, show i < 52#usize from hi, ite_true,
      hw, read_eq a w h7, lift, bind_ok, show i &&& 7#usize = k from rfl, hb, hs,
      update_eq out i _ hi, hj]
  · rw [UScalar.cast_val_eq, hsv, Nat.shiftRight_eq_div_pow, hbval]
    change word a w.val / 2^(8*k.val) % 256 = _
    rw [pow_mul, show 2^8 = 256 by decide]
    have eq : 8*w.val+k.val = i.val := by rw [hword, hk, Nat.div_add_mod]
    rw [← eq, scalar_byte_digit a _ _ h7 (by omega)]

theorem rust_scalar_to_bytes_spec (a : scalar.Scalar) (ha : ValidRust a) :
    ∃ bs, scalar.Scalar.to_bytes a = ok bs ∧ bytesToNat bs = toNatRust a := by
  let body := fun (a', out, i) => scalar.Scalar.to_bytes_loop.body a' out i
  have run (out : Std.Array U8 52#usize) (i : Usize) (hi : i.val ≤ 52)
      (prefix_eq : ∀ k < i.val, out.val[k]!.val = toNatRust a / 256^k % 256) :
      ∃ bs, loop body (a, out, i) = ok bs ∧
        ∀ k < 52, bs.val[k]!.val = toNatRust a / 256^k % 256 := by
    generalize hf : 52-i.val = fuel
    induction fuel generalizing out i with
    | zero =>
      refine ⟨out, loop_last ?_, fun k hk => prefix_eq k (by omega)⟩
      simp only [body, scalar.Scalar.to_bytes_loop.body, show ¬ i < 52#usize by
        change ¬ i.val < 52; omega, ite_false]
    | succ fuel ih =>
      have h : i.val < 52 := by omega
      obtain ⟨v, j, e, hj, hv⟩ := scalar_byte_step a out i h
      obtain ⟨bs, eb, hbs⟩ := ih (out.set i v) j (by omega) (by
        intro k hk
        by_cases eq : i.val = k
        · subst k
          rw [set_at out i v h, hv]
        · rw [set_other out i v eq, prefix_eq k (by omega)]) (by omega)
      exact ⟨bs, loop_next e eb, hbs⟩
  obtain ⟨bs, eb, hbs⟩ := run (Std.Array.repeat 52#usize 0#u8) 0#usize (by decide)
    (fun k h => (Nat.not_lt_zero k h).elim)
  refine ⟨bs, eb, ?_⟩
  rw [bytesToNat, bytes_digits, show (52#usize).val = 52 from rfl,
    Solidus416Core.FieldProofs.leDigits_congr _ _ hbs]
  exact Solidus416Core.FieldProofs.leDigits_encode _ _ _ (by decide)
    (ha.trans (by decide : order < 256^52))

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
  exact Nat.and_one_is_mod _

private theorem digit_bit (a : scalar.Scalar) (j k : Nat) (hj : j < 7) (hk : k < 64) :
    (toNatRust a / 2 ^ (64 * j + k)) % 2 = (word a j / 2 ^ k) % 2 := by
  have hlo : digits radix (word a) j < radix ^ j :=
    digits_lt (by decide) (fun _ _ => word_lt _)
  have hs := digits_split radix (word a) j (7 - j)
  rw [show j + (7 - j) = 7 by omega] at hs
  have hdiv : toNatRust a / radix ^ j = digits radix (fun n => word a (j + n)) (7 - j) := by
    change digits radix (word a) 7 / radix ^ j = _
    rw [hs, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlo, zero_add]
  have hup := digits_split radix (fun n => word a (j + n)) 1 (7 - j - 1)
  rw [show 1 + (7 - j - 1) = 7 - j by omega] at hup
  have hd : digits radix (fun n => word a (j + n)) 1 = word a j := by
    simp only [digits, pow_zero, one_mul, zero_add, add_zero]
  have hr : radix = 2 ^ k * (2 * 2 ^ (64 - (k + 1))) := by
    have he : k + (64 - (k + 1) + 1) = 64 := by omega
    rw [← pow_succ' 2 (64 - (k + 1)), ← pow_add, he]
    rfl
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
  change (toNatRust a / radix ^ j / 2 ^ k) % 2 = _
  rw [hdiv, hup, hd, pow_one, hr, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    mul_assoc, Nat.add_mul_mod_self_left]

/-- Every index is accepted, and the extracted operation reads zero at and above bit 414. -/
theorem rust_scalar_bit_raw_spec (a : scalar.Scalar) (i : Usize) :
    scalar.Scalar.bit a i =
      ok (if i.val < 414 ∧ (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  obtain ⟨j, hj, hjv, hkv⟩ := bit_index i
  let k := i &&& 63#usize
  have hk64 : k.val < 64 := hkv ▸ Nat.mod_lt _ (by decide)
  have ix : i < 414#usize ↔ i.val < 414 := Iff.rfl
  by_cases hi : i.val < 414
  · have hj7 : j.val < 7 := by omega
    obtain ⟨z, hz, hv⟩ := shift_mask a.val[j.val]! k hk64
    have hidx : 64 * j.val + k.val = i.val := by rw [hjv, show k.val = _ from hkv, Nat.div_add_mod]
    have hm : (z &&& 1#u64).val = (toNatRust a / 2 ^ i.val) % 2 := by
      rw [hv, ← digit_bit a j.val k.val hj7 hk64, hidx]
    have hmval : z &&& 1#u64 =
        if (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u64 else 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [hm]
      split <;> simp_all
    simp only [scalar.Scalar.bit, ix, hi, true_and, ite_true, hj, read_eq a j hj7,
      bind_ok, lift, subtle.Choice.Insts.CoreConvertFromU8.from,
      show i &&& 63#usize = k from rfl, hz, hmval]
    split <;> rfl
  · obtain ⟨z, hz, hv⟩ := shift_mask 0#u64 k hk64
    have hm : z &&& 1#u64 = 0#u64 := by
      apply UScalar.eq_of_val_eq
      simpa using hv
    simp only [scalar.Scalar.bit, ix, hi, false_and, ite_false, bind_ok, lift,
      subtle.Choice.Insts.CoreConvertFromU8.from, show i &&& 63#usize = k from rfl, hz, hm]
    rfl

theorem rust_scalar_bit_spec (a : scalar.Scalar) (ha : ValidRust a) (i : Usize) :
    scalar.Scalar.bit a i =
      ok (if (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  rw [rust_scalar_bit_raw_spec]
  by_cases hi : i.val < 414
  · simp only [hi, true_and]
  · have hlt : toNatRust a < 2 ^ i.val :=
      (ha.trans (by decide : order < 2 ^ 414)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.div_eq_of_lt hlt]

theorem order_minus_two_spec :
    ∃ e : scalar.Scalar, scalar.ORDER_MINUS_TWO = ok e ∧ ValidRust e ∧ toNatRust e = order - 2 := by
  let e := scalar.ORDER.set 0#usize 12872805364538678347#u64
  have value_eq : toNatRust e = order - 2 := by
    unfold e
    rw [scalar.ORDER]
    decide
  refine ⟨e, ?_, ?_, value_eq⟩
  · rw [scalar.ORDER_MINUS_TWO]
    simp only [read_eq scalar.ORDER 0#usize (by decide), bind_ok]
    have hsub : scalar.ORDER.val[(0#usize).val]! - 2#u64 = ok 12872805364538678347#u64 := by
      rw [scalar.ORDER]
      rfl
    rw [hsub, bind_ok, update_eq scalar.ORDER 0#usize _ (by decide)]
  · rw [ValidRust, value_eq]
    decide

theorem rust_scalar_invert_power_spec (a : scalar.Scalar) (ha : ValidRust a) :
    scalar.Scalar.invert a ⦃ r =>
      ValidRust r ∧ toNatRust r = toNatRust a ^ (order - 2) % order ⦄ := by
  obtain ⟨e, he, _, hev⟩ := order_minus_two_spec
  simp only [scalar.Scalar.invert, one_result, zeroize.Zeroizing.new, bind_ok]
  let one := Std.Array.make 7#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]
  have run : scalar.Scalar.invert_loop a ⟨one⟩ 414#usize ⦃ r =>
      ValidRust r.value ∧ toNatRust r.value = toNatRust a ^ (order - 2) % order ⦄ := by
    unfold scalar.Scalar.invert_loop
    -- The accumulator represents the exponent prefix above the next bit.
    apply loop.spec_decr_nat (fun (_, i) => i.val)
      (fun (r, i) => i.val ≤ 414 ∧ ValidRust r.value ∧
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
        obtain ⟨sq, hsq, hsv, hsval⟩ := rust_scalar_mul_spec hr hr
        change scalar.Scalar.mul r r = ok sq at hsq
        obtain ⟨w, hw, hwv, hkv⟩ := bit_index j
        let k := j &&& 63#usize
        have hw7 : w.val < 7 := by omega
        have hk64 : k.val < 64 := by change (j &&& 63#usize).val < 64; omega
        obtain ⟨shifted, hshift, hmask⟩ := shift_mask e.val[w.val]! k hk64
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
          hw, read_eq e w hw7, show j &&& 63#usize = k from rfl, hshift, bind_ok, lift,
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        change spec (Std.bind (scalar.Scalar.mul r r) (fun square =>
          if (shifted &&& 1#u64) = 1#u64 then
            Std.bind (scalar.Scalar.mul square a) (fun result =>
              ok (cont (zeroize.Zeroizing.mk result,j)))
          else ok (cont (zeroize.Zeroizing.mk square,j)))) _
        rw [hsq, bind_ok]
        by_cases h : (shifted &&& 1#u64) = 1#u64
        · obtain ⟨res, hres, hvalid, hv⟩ := rust_scalar_mul_spec hsv ha
          rw [ite_eq_left h, hres, bind_ok, spec_ok]
          refine ⟨⟨by change j.val ≤ 414; omega, hvalid, ?_⟩, by change j.val < i.val; omega⟩
          · have h1 : bit = 1 := hbit.symm.trans (congrArg UScalar.val h)
            change toNatRust res = toNatRust a ^ (toNatRust e / 2 ^ j.val) % order
            rw [hprefix, h1, pow_succ, hv, hsquare, Nat.mod_mul_mod]
        · rw [ite_eq_right h, spec_ok]
          refine ⟨⟨by change j.val ≤ 414; omega, hsv, ?_⟩, by change j.val < i.val; omega⟩
          · have hn : bit ≠ 1 := fun hb => h (UScalar.eq_of_val_eq (hbit.trans hb))
            have h0 : bit = 0 := by dsimp only [bit] at hn ⊢; omega
            change toNatRust sq = toNatRust a ^ (toNatRust e / 2 ^ j.val) % order
            rw [hprefix, h0, add_zero, hsquare]
    · refine ⟨by decide, by unfold ValidRust; decide, ?_⟩
      have hb : toNatRust e < 2 ^ 414 := by rw [hev]; decide
      change 1 = toNatRust a ^ (toNatRust e / 2 ^ 414) % order
      rw [Nat.div_eq_of_lt hb, pow_zero, Nat.mod_eq_of_lt (by decide : 1 < order)]

  obtain ⟨r, hr, hv⟩ := spec_exists run
  change spec (Std.bind (scalar.Scalar.invert_loop a ⟨one⟩ 414#usize)
    (fun r => ok r.value)) _
  rw [hr, bind_ok, spec_ok]
  exact hv

open Lean.Grind (Semiring Field)

theorem rust_scalar_invert_spec (a : scalar.Scalar) (ha : ValidRust a) :
    ∃ r, scalar.Scalar.invert a = ok r ∧ ValidRust r ∧
      Solidus416Math.residueN (toNatRust r) = Solidus416Math.invN (Solidus416Math.residueN (toNatRust a)) := by
  obtain ⟨r, hr, hv, hn⟩ := spec_exists (rust_scalar_invert_power_spec a ha)
  refine ⟨r, hr, hv, ?_⟩
  let x := Solidus416Math.residueN (toNatRust a)
  have hpow : Solidus416Math.residueN (toNatRust r) = x ^ (order - 2) := by
    apply Fin.ext
    rw [show (Solidus416Math.residueN (toNatRust r)).val = toNatRust r % order from rfl,
      Nat.mod_eq_of_lt hv, hn]
    rw [Fin.val_pow]
    have hx : x.val = toNatRust a := Nat.mod_eq_of_lt ha
    rw [hx]
  rw [hpow]
  change x ^ (order - 2) = x⁻¹
  by_cases hx : x = 0
  · rw [hx, show order - 2 = (order - 3) + 1 by decide, Semiring.pow_succ]
    have invZero := @Lean.Grind.Field.inv_zero (Fin Solidus416Math.n) inferInstance
    change (0 : Fin Solidus416Math.n)⁻¹ = 0 at invZero
    rw [invZero]
    apply Fin.ext
    rw [Fin.val_mul, show (0 : Fin order).val = 0 from rfl, Nat.mul_zero, Nat.zero_mod]
  · have h := Solidus416Math.fermatN hx
    rw [show order - 1 = (order - 2) + 1 by decide, Semiring.pow_succ] at h
    calc
      x ^ (order - 2) = (x ^ (order - 2) * x) * x⁻¹ := by
        have inv := @Lean.Grind.Field.mul_inv_cancel (Fin Solidus416Math.n) inferInstance x hx
        change x * x⁻¹ = 1 at inv
        rw [Semiring.mul_assoc, inv, Semiring.mul_one]
      _ = x⁻¹ := by rw [h, Semiring.one_mul]

open scalar (Scalar)
open Solidus416Core.FieldProofs (add_ok sub_ok index_ok update_ok read_set)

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
  obtain ⟨r, er, e0, e1, hv⟩ := rust_scalar_conditional_select_spec ha hb bit
  exact ⟨r, er, hv, e0, e1⟩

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
    simp only [Scalar.batch_invert_loop0_loop1.body, show i > 0#usize from h, ite_true,
      ek, read, ez, ex, bind_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      index_ok buf k index, Scalar.Insts.CoreOpsArithMulScalarScalar.mul,
      er, ezero, eb, update, Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign, ei]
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
    change toResidue inverse = Solidus416Math.invN (toResidue product) at einv
    rw [einv, Solidus416Math.invN]
    exact Lean.Grind.Field.inv_mul_cancel enz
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

end Solidus416Core.ScalarCompleteProofs
