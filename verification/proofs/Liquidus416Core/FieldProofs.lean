import Liquidus416Core.ArithmeticProofs
import Solidus416Math.Liquidus416

/-! Core field operations and codecs for the extracted Liquidus416 implementation. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open liquidus416
open liquidus416.field (FieldElement)

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 1024

namespace Liquidus416Core.FieldProofs

private theorem add_count {α : Type} (body : α → Result (ControlFlow α (Array U64 7#usize)))
    (state : Array U64 7#usize → U64 → Usize → α)
    (a : Array U64 7#usize) (term : Nat → U64)
    (next : ∀ (out : Array U64 7#usize) (c : U64) (i : Usize), i.val < 7 →
      (∀ j, i.val ≤ j → j < 7 → out[j]! = a[j]!) →
      ∀ l k, arithmetic.adc a[i.val]! (term i.val) c = ok (l,k) →
      ∃ j, j.val = i.val+1 ∧ body (state out c i) = ok (cont (state (out.set i l) k j)))
    (stop : ∀ out c i, 7 ≤ i.val → body (state out c i) = ok (done out))
    (out : Array U64 7#usize) (c : U64) (i : Usize) (hi : i.val ≤ 7)
    (hs : ∀ j, i.val ≤ j → j < 7 → out[j]! = a[j]!)
    (inv : limbPrefix out i.val + B^i.val*c.val =
      limbPrefix a i.val + leDigits B i.val (fun j => (term j).val)) :
    ∃ (r : Array U64 7#usize) (k : U64), loop body (state out c i) = ok r ∧
      limbsValue r + B^7*k.val = limbsValue a + leDigits B 7 (fun j => (term j).val) := by
  generalize h : 7-i.val = fuel
  induction fuel generalizing out c i with
  | zero =>
    have e : i.val = 7 := by omega
    exact ⟨out, c, loop_last (stop out c i (by omega)), by
      change limbPrefix out 7 + B^7*c.val = limbPrefix a 7 + _
      rw [e] at inv
      exact inv⟩
  | succ fuel ih =>
    have ilt : i.val < 7 := by omega
    obtain ⟨l,k,ek,hk⟩ := adc_spec a[i.val]! (term i.val) c
    obtain ⟨j,ej,step⟩ := next out c i ilt hs l k ek
    have inv' : limbPrefix (out.set i l) j.val + B^j.val*k.val =
        limbPrefix a j.val + leDigits B j.val (fun j => (term j).val) := by
      rw [ej, limbPrefix_succ, limbPrefix_succ, limbPrefix_set,
        read_set out i l _ rfl ilt, leDigits_append B i.val 1, Nat.pow_succ]
      simp only [leDigits, Nat.mul_zero, Nat.add_zero]
      have hm := congrArg (B^i.val * ·) hk
      simp only [Nat.mul_add] at hm
      rw [Nat.mul_assoc]
      omega
    have hs' : ∀ s, j.val ≤ s → s < 7 → (out.set i l)[s]! = a[s]! := by
      intro s hjs hs7
      rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ s)]
      exact hs s (by omega) hs7
    obtain ⟨r,k,er,hr⟩ := ih _ k j (by omega) hs' inv' (by omega)
    exact ⟨r,k,loop_next step er,hr⟩

theorem arithmetic_add_spec (a b m : Array U64 7#usize) (ha : limbsValue a < limbsValue m)
    (hb : limbsValue b < limbsValue m) (hm : 2*limbsValue m ≤ B^7) :
    ∃ r, arithmetic.add a b m = ok r ∧ limbsValue r = (limbsValue a + limbsValue b) % limbsValue m := by
  let body (s : U64 × Array U64 7#usize × Usize) :=
    arithmetic.add_loop.body a b s.1 s.2.1 s.2.2
  let state (out : Array U64 7#usize) (c : U64) (i : Usize) :
      U64 × Array U64 7#usize × Usize := (c,out,i)
  let z := Array.repeat 7#usize 0#u64
  have next (out : Array U64 7#usize) (c l k : U64) (i : Usize) (hi : i.val < 7)
      (e : arithmetic.adc a[i.val]! b[i.val]! c = ok (l,k)) :
      ∃ j, j.val = i.val+1 ∧ body (state out c i) = ok (cont (state (out.set i l) k j)) := by
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 7) (by decide))
    exact ⟨j,rfl,by
      simp only [body, state, arithmetic.add_loop.body, show i < 7#usize from hi, ite_true,
        index_ok a i hi, index_ok b i hi, bind_ok, e,
        show i+1#usize = ok j from next_index _ _ _]
      change (do let o ← Array.update out i l; ok (cont (k, o, j))) = _
      rw [update_ok out i l hi, bind_tc_ok]⟩
  have go (out : Array U64 7#usize) (c : U64) (i : Usize) (hi : i.val ≤ 7)
      (h : limbPrefix out i.val + B^i.val*c.val = limbPrefix a i.val + limbPrefix b i.val) :
      ∃ (r : Array U64 7#usize) (k : U64), loop body (state out c i) = ok r ∧
        limbsValue r + B^7*k.val = limbsValue a + limbsValue b := by
    generalize hf : 7-i.val = fuel
    induction fuel generalizing i out c with
    | zero =>
      have ei : i.val = 7 := by omega
      refine ⟨out,c,loop_last ?_,by
        change limbPrefix out 7 + B^7*c.val = limbPrefix a 7 + limbPrefix b 7
        rw [ei] at h
        exact h⟩
      simp only [body, state, arithmetic.add_loop.body, show ¬i < 7#usize from by
        change ¬i.val < 7; omega, ite_false]
    | succ fuel ih =>
      have ilt : i.val < 7 := by omega
      obtain ⟨l,k,ek,hk⟩ := adc_spec a[i.val]! b[i.val]! c
      obtain ⟨j,ej,step⟩ := next out c l k i ilt ek
      have inv : limbPrefix (out.set i l) j.val + B^j.val*k.val =
          limbPrefix a j.val + limbPrefix b j.val := by
        rw [ej, limbPrefix_succ, limbPrefix_succ, limbPrefix_succ, limbPrefix_set,
          read_set out i l _ rfl ilt, Nat.pow_succ]
        have hmul := congrArg (B^i.val * ·) hk
        simp only [Nat.mul_add] at hmul
        rw [Nat.mul_assoc]
        omega
      obtain ⟨r,k,er,hr⟩ := ih _ k j (by omega) inv (by omega)
      exact ⟨r,k,loop_next step er,hr⟩
  obtain ⟨s,k,es,hs⟩ := go z 0#u64 0#usize (by decide) (by rfl)
  have hsum : limbsValue a + limbsValue b < B^7 := by omega
  have hk : k.val = 0 := by
    by_contra hn
    have he := Nat.mul_le_mul_left (B^7) (by omega : 1 ≤ k.val)
    simp only [Nat.mul_one] at he
    omega
  rw [hk, Nat.mul_zero, Nat.add_zero] at hs
  obtain ⟨r,er,hr⟩ := arith_subtract_modulus_spec s m (by omega) (by omega)
  exact ⟨r, by
    simp only [arithmetic.add]
    change (do let o ← loop body (state z 0#u64 0#usize); arithmetic.subtract_modulus o m) = _
    rw [es, bind_tc_ok, er],
    hr.trans (congrArg (· % limbsValue m) hs)⟩

theorem arithmetic_sub_spec (a b m : Array U64 7#usize) (ha : limbsValue a < limbsValue m)
    (hb : limbsValue b < limbsValue m) :
    ∃ r, arithmetic.sub a b m = ok r ∧
      limbsValue r = (limbsValue a + limbsValue m - limbsValue b) % limbsValue m := by
  obtain ⟨d,ed,hd⟩ := sub_limbs_spec a b
  let f := decide (limbsValue a < limbsValue b)
  let term (j : Nat) := if f then m[j]! else 0#u64
  let body (s : Array U64 7#usize × U64 × Usize) :=
    arithmetic.sub_loop.body m (choiceOfBool f) s.1 s.2.1 s.2.2
  obtain ⟨r,k,er,hr⟩ := add_count body (fun out c i => (out,c,i)) d term
    (fun out c i hi hs l k ec => by
      let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 7) (by decide))
      exact ⟨j,rfl,by
        simp only [body, arithmetic.sub_loop.body, show i < 7#usize from hi, ite_true,
          index_ok m i hi, index_ok out i hi, bind_ok, select64,
          hs i.val (by omega) hi, show i+1#usize = ok j from next_index _ _ _]
        have e := ec
        change arithmetic.adc d[i.val]! (if f then m[i.val]! else 0#u64) c = ok (l,k) at e
        rw [e]
        simp only [bind_ok]
        change (do let o ← Array.update out i l; ok (cont (o,k,j))) = _
        rw [update_ok out i l hi, bind_tc_ok]⟩)
    (fun out c i hi => by
      simp only [body, arithmetic.sub_loop.body, show ¬i < 7#usize from Nat.not_lt.mpr hi, ite_false])
    d 0#u64 0#usize (by decide) (fun _ _ _ => rfl) (by rfl)
  refine ⟨r, ?_, ?_⟩
  · simp only [arithmetic.sub, ed, bind_ok]
    exact er
  have hrm := congrArg (· % B^7) hr
  have hbound : limbsValue r < B^7 := limbsValue_bound r
  have hrm' : limbsValue r = (limbsValue d + leDigits B 7 (fun j => (term j).val)) % B^7 := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound] using hrm
  by_cases h : limbsValue a < limbsValue b
  · have ef : f = true := decide_eq_true_eq.mpr h
    simp only [← show f = decide (limbsValue a < limbsValue b) from rfl, ef, Bool.toNat_true, Nat.mul_one] at hd
    have et : leDigits B 7 (fun j => (term j).val) = limbsValue m := by
      simp only [term, ef, ite_true]
      rfl
    rw [et] at hrm'
    have mass : limbsValue d + limbsValue m =
        (limbsValue a + limbsValue m - limbsValue b) + B^7 := by omega
    have hbnd : limbsValue a + limbsValue m - limbsValue b < limbsValue m := by omega
    rw [mass, Nat.add_mod_right, Nat.mod_eq_of_lt (show
      limbsValue a + limbsValue m - limbsValue b < B^7 from hbnd.trans (limbsValue_bound m))] at hrm'
    exact hrm'.trans (Nat.mod_eq_of_lt hbnd).symm
  · have ef : f = false := decide_eq_false_iff_not.mpr h
    simp only [← show f = decide (limbsValue a < limbsValue b) from rfl, ef, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hd
    have et : leDigits B 7 (fun j => (term j).val) = 0 := by
      simp only [term, ef, Bool.false_eq_true, ite_false]
      rfl
    rw [et, Nat.add_zero, Nat.mod_eq_of_lt (show limbsValue d < B^7 from limbsValue_bound d)] at hrm'
    have mass : limbsValue a + limbsValue m - limbsValue b =
        (limbsValue a - limbsValue b) + limbsValue m := by omega
    rw [mass, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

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
          rw [read_set current w input[i.val]! k eq hk, ite_eq_left range, show k-off = i.val from by omega]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq, h k hk]
          have same : (off ≤ k ∧ k < off+i.val) ↔ (off ≤ k ∧ k < off+j.val) := by omega
          by_cases hleft : off ≤ k ∧ k < off+i.val
          · rw [ite_eq_left hleft, ite_eq_left (same.mp hleft)]
          · rw [ite_eq_right hleft, ite_eq_right (fun h => hleft (same.mpr h))]) (by omega)
      exact ⟨r, loop_next e er, hr⟩
  apply run out 0#usize (Nat.zero_le _)
  intro k _
  exact (ite_eq_right (by change ¬ (off ≤ k ∧ k < off+0); omega)).symm

private def bytePrefix {n : Usize} (a : Array U8 n) (i : Nat) : Nat :=
  leDigits 256 i fun j => a[j]!.val

theorem bytesToNat_bound {n : Usize} (a : Array U8 n) : bytesToNat a < 256^n.val :=
  leDigits_lt 256 _ _ (by decide) (fun j _ => a[j]!.bv.isLt)

private theorem unpack_loop_value {N BYTES : Usize} (WORDS : Usize)
    (bytes : Array U8 BYTES) (out : Array U64 N) (i : Usize)
    (hfit : 8*WORDS.val ≤ BYTES.val) (hn : WORDS.val ≤ N.val) (hsmall : BYTES.val ≤ 104)
    (hi : i.val ≤ WORDS.val)
    (inv : limbPrefix out i.val = bytePrefix bytes (8*i.val)) :
    ∃ r, arithmetic.unpack_loop WORDS bytes out i = ok r ∧
      limbPrefix r WORDS.val = bytePrefix bytes (8*WORDS.val) ∧
      ∀ j, WORDS.val ≤ j → j < N.val → r[j]! = out[j]! := by
  generalize h : WORDS.val-i.val = fuel
  induction fuel generalizing i out with
  | zero =>
    have ei : i.val = WORDS.val := by omega
    refine ⟨out, ?_, by simpa only [ei] using inv, fun _ _ _ => rfl⟩
    unfold arithmetic.unpack_loop
    apply loop_last
    simp only [arithmetic.unpack_loop.body, show ¬ i < WORDS from Nat.not_lt.mpr (by omega), ite_false]
  | succ fuel ih =>
    have ilt : i.val < WORDS.val := by omega
    have inN : i.val < N.val := by omega
    let off (k : Nat) (hk : k < 8) := Usize.ofNat (8*i.val+k)
      (Nat.le_trans (by omega : 8*i.val+k ≤ 104) (by decide))
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 104) (by decide))
    let word := Array.make 8#usize [bytes[8*i.val]!,bytes[8*i.val+1]!,
      bytes[8*i.val+2]!,bytes[8*i.val+3]!,bytes[8*i.val+4]!,bytes[8*i.val+5]!,
      bytes[8*i.val+6]!,bytes[8*i.val+7]!]
    let out' := out.set i (core.num.U64.from_le_bytes word)
    have ev : (core.num.U64.from_le_bytes word).val =
        leDigits 256 8 (fun k => bytes[8*i.val+k]!.val) := by
      rw [from_le_bytes64_value]
      apply leDigits_congr
      intro k hk
      change k < 8 at hk
      interval_cases k <;> simp only [word, read_make, Nat.add_zero] <;> rfl
    have inv' : limbPrefix out' j.val = bytePrefix bytes (8*j.val) := by
      have ej : j.val = i.val+1 := rfl
      rw [ej, limbPrefix_succ, show 8*(i.val+1) = 8*i.val+8 from by omega]
      unfold bytePrefix
      rw [leDigits_append, show 256^(8*i.val) = B^i.val from by rw [pow_mul]; rfl]
      change limbPrefix out' i.val + _ = bytePrefix bytes (8*i.val) + _
      rw [← inv]
      change limbPrefix (out.set i (core.num.U64.from_le_bytes word)) i.val +
        B^i.val * (out.set i (core.num.U64.from_le_bytes word))[i.val]!.val = _
      rw [limbPrefix_set, read_set _ _ _ _ rfl inN, ev]
    have jval : j.val = i.val + 1 := rfl
    obtain ⟨r, er, hr, tail⟩ := ih out' j (by rw [jval]; omega) inv' (by rw [jval]; omega)
    refine ⟨r, ?_, hr, ?_⟩
    · unfold arithmetic.unpack_loop at er ⊢
      apply loop_next _ er
      have hidx (k : Nat) (hk : k < 8) : (off k hk).val < BYTES.val := by
        change 8*i.val+k < BYTES.val
        omega
      have em : 8#usize * i = ok (off 0 (by decide)) := by
        have e : (8#usize).val*i.val ≤ UScalar.cMax .Usize :=
          Nat.le_trans (by change 8*i.val ≤ 104; omega) (by decide)
        exact mul_index 8#usize i e
      have eread (k : Nat) (hk : k < 8) : Array.index_usize bytes (off k hk) = ok bytes[8*i.val+k]! :=
        index_ok bytes _ (hidx k hk)
      simp only [arithmetic.unpack_loop.body, show i < WORDS from ilt, ite_true, em,
        eread 0 (by decide), eread 1 (by decide), eread 2 (by decide), eread 3 (by decide),
        eread 4 (by decide), eread 5 (by decide), eread 6 (by decide), eread 7 (by decide),
        bind_ok, lift,
        show off 0 (by decide) + 1#usize = ok (off 1 (by decide)) from next_index _ _ _,
        show off 0 (by decide) + 2#usize = ok (off 2 (by decide)) from next_index _ _ _,
        show off 0 (by decide) + 3#usize = ok (off 3 (by decide)) from next_index _ _ _,
        show off 0 (by decide) + 4#usize = ok (off 4 (by decide)) from next_index _ _ _,
        show off 0 (by decide) + 5#usize = ok (off 5 (by decide)) from next_index _ _ _,
        show off 0 (by decide) + 6#usize = ok (off 6 (by decide)) from next_index _ _ _,
        show off 0 (by decide) + 7#usize = ok (off 7 (by decide)) from next_index _ _ _,
        update_ok out i _ inN, show i+1#usize = ok j from next_index _ _ _]
      rfl
    · intro k hk hkN
      rw [tail k hk hkN, Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ k)]

private theorem unpack_value (N WORDS : Usize) {BYTES : Usize} (bytes : Array U8 BYTES)
    (hfit : 8*WORDS.val ≤ BYTES.val) (hn : WORDS.val ≤ N.val) (hsmall : BYTES.val ≤ 104) :
    ∃ r, arithmetic.unpack N WORDS bytes = ok r ∧
      limbPrefix r WORDS.val = bytePrefix bytes (8*WORDS.val) ∧
      ∀ j, WORDS.val ≤ j → j < N.val → r[j]! = 0#u64 := by
  obtain ⟨r, er, hr, ht⟩ := unpack_loop_value WORDS bytes (Array.repeat N 0#u64) 0#usize
    hfit hn hsmall (Nat.zero_le _) rfl
  exact ⟨r, er, hr, fun j hj hN => (ht j hj hN).trans (read_repeat _ _ hN)⟩

theorem arithmetic_decode_spec (bytes : Array U8 52#usize) :
    ∃ r, arithmetic.decode bytes = ok r ∧ limbsValue r = bytesToNat bytes := by
  obtain ⟨out, eo, ho, _⟩ := unpack_value 7#usize 6#usize bytes (by decide) (by decide) (by decide)
  let tail := Array.make 4#usize [bytes[48]!,bytes[49]!,bytes[50]!,bytes[51]!]
  let w := core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes tail)
  refine ⟨out.set 6#usize w, ?_, ?_⟩
  · simp only [arithmetic.decode, eo, bind_ok, index_ok bytes 48#usize (by decide),
      index_ok bytes 49#usize (by decide), index_ok bytes 50#usize (by decide),
      index_ok bytes 51#usize (by decide), lift]
    change out.update 6#usize w = ok (out.set 6#usize w)
    exact update_ok out 6#usize w (by decide)
  · change limbPrefix (out.set 6#usize w) (6+1) = _
    rw [limbPrefix_succ, show limbPrefix (out.set 6#usize w) 6 = limbPrefix out 6 from
      limbPrefix_set out 6#usize w, read_set out 6#usize w 6 rfl (by decide)]
    change limbPrefix out 6 + B^6*w.val = leDigits 256 (48+4) _
    change limbPrefix out 6 = bytePrefix bytes 48 at ho
    rw [ho, leDigits_append 256 48 4, show B^6 = 256^48 from by decide]
    apply congrArg (bytePrefix bytes 48 + ·)
    change 256^48 * (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes tail)).val = _
    rw [core.convert.num.FromU64U32.from_val_eq, from_le_bytes32_value]
    apply congrArg (256^48 * ·)
    apply leDigits_congr
    intro j hj
    change j < 4 at hj
    interval_cases j <;> rfl

theorem arithmetic_decode_wide_spec (bytes : Array U8 104#usize) :
    ∃ r, arithmetic.decode_wide bytes = ok r ∧ limbsValue r = bytesToNat bytes ∧
      r[13]!.val = 0 := by
  obtain ⟨r, er, hr, ht⟩ := unpack_value 14#usize 13#usize bytes (by decide) (by decide) (by decide)
  have e : r[13]! = 0#u64 := ht 13 (by decide) (by decide)
  refine ⟨r, er, ?_, congrArg UScalar.val e⟩
  change limbPrefix r (13+1) = _
  change limbPrefix r 13 = bytePrefix bytes 104 at hr
  rw [limbPrefix_succ, e, hr]
  simp only [show (0#u64 : U64).val = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  rfl

theorem arithmetic_decode_canonical_spec (bs : Array U8 52#usize) (m : Array U64 7#usize) :
    ∃ r, arithmetic.decode_canonical bs m =
        ok (r, choiceOfBool (decide (bytesToNat bs < limbsValue m))) ∧
      limbsValue r = if bytesToNat bs < limbsValue m then bytesToNat bs else 0 := by
  obtain ⟨a,ea,ha⟩ := arithmetic_decode_spec bs
  obtain ⟨_,ed,_⟩ := sub_limbs_spec a m
  rw [ha] at ed
  by_cases h : bytesToNat bs < limbsValue m
  · let body (s : Array U64 7#usize × Usize) := arithmetic.decode_canonical_loop.body 1#u8 s.1 s.2
    have er := same_array_loop body a
      (fun i hi => by
        let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 7) (by decide))
        exact ⟨j,rfl, by
          simp only [body, arithmetic.decode_canonical_loop.body, show i < 7#usize from hi,
            ite_true, index_ok a i hi, bind_ok, show
              U64.Insts.SubtleConditionallySelectable.conditional_select 0#u64 a[i.val]!
                1#u8 = ok a[i.val]! from rfl,
            update_ok a i a[i.val]! hi, array_set_self a i hi,
            show i+1#usize = ok j from next_index _ _ _]⟩)
      (fun i hi => by
        simp only [body, arithmetic.decode_canonical_loop.body, show ¬i < 7#usize from Nat.not_lt.mpr hi,
          ite_false]) 0#usize
    refine ⟨a, ?_, by simpa only [h,ite_true] using ha⟩
    simp only [arithmetic.decode_canonical, ea, ed, bind_ok,
      decide_eq_true_eq.mpr h, choiceOfBool, ite_true]
    change (do
      let out ← loop body (a,0#usize)
      ok (out, 1#u8)) = _
    simp only [er, bind_tc_ok]
  · let body (s : Array U64 7#usize × Usize) := arithmetic.decode_canonical_loop.body 0#u8 s.1 s.2
    obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (out,i)) (fun _ => (0#u64 : U64))
      (fun out i hi => by
        let j := Usize.ofNat (i.val+1) (Nat.le_trans
          (by change i.val < 7 at hi; omega : i.val+1 ≤ 7) (by decide))
        exact ⟨j,rfl, by
          simp only [body, arithmetic.decode_canonical_loop.body, show i < 7#usize from hi,
            ite_true, index_ok _ i hi, bind_ok, show
              U64.Insts.SubtleConditionallySelectable.conditional_select 0#u64 out[i.val]!
                0#u8 = ok 0#u64 from rfl,
            update_ok _ _ _ hi, show i+1#usize = ok j from next_index _ _ _]⟩)
      (fun out i hi => by
        simp only [body, arithmetic.decode_canonical_loop.body, show ¬i < 7#usize from Nat.not_lt.mpr hi,
          ite_false])
      a 0#usize (by decide) (fun _ hh => (Nat.not_lt_zero _ hh).elim)
    refine ⟨r, ?_, ?_⟩
    · simp only [arithmetic.decode_canonical, ea, ed, bind_ok,
        decide_eq_false_iff_not.mpr h, choiceOfBool, Bool.false_eq_true, ite_false]
      change (do
        let out ← loop body (a,0#usize)
        ok (out, 0#u8)) = _
      simp only [er, bind_tc_ok]
    · rw [ite_eq_right h]
      exact (limbPrefix_congr (fun j hj => (hr j hj).trans (read_repeat _ _ hj).symm)).trans
        (limbPrefix_repeat_zero (n := 7#usize) 7 (by decide))

private theorem to_le_bytes32_value (x : U32) :
    bytesToNat (core.num.U32.to_le_bytes x) = x.val := by
  let a := core.num.U32.to_le_bytes x
  have hmap : a.val.map U8.bv = x.bv.toLEBytes := by
    simp only [a, core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    rw [show U8.bv ∘ UScalar.mk = id from rfl, List.map_id]
  rw [← from_le_bytes32_value]
  have hb := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (by decide) x.bv)
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast]
  rw [show (core.num.U32.to_le_bytes x).val.map U8.bv = x.bv.toLEBytes from hmap]
  simpa only [BitVec.toNat_cast, UScalar.val] using hb

private theorem encode_word (out : Array U8 52#usize) (word : Array U8 8#usize) (i : Usize)
    (hi : i.val < 6) :
    ∃ r, arithmetic.encode_loop0_loop0 out i word 0#usize = ok r ∧
      ∀ k < 52, r[k]! = if 8*i.val ≤ k ∧ k < 8*i.val+8 then word[k-8*i.val]! else out[k]! := by
  unfold arithmetic.encode_loop0_loop0
  apply copyBytes _ _ _ 8 (by omega)
  · intro bs j hj
    let j' := Usize.ofNat (j.val+1) (Nat.le_trans (by omega : j.val+1 ≤ 8) (by decide))
    let off := Usize.ofNat (8*i.val) (Nat.le_trans (by omega : 8*i.val ≤ 48) (by decide))
    let k := Usize.ofNat (8*i.val+j.val) (Nat.le_trans (by omega : 8*i.val+j.val ≤ 48) (by decide))
    have hk : k.val < 52 := by change 8*i.val+j.val < 52; omega
    refine ⟨j',k,rfl,rfl,?_⟩
    simp only [arithmetic.encode_loop0_loop0.body, show j < 8#usize from hj, ite_true,
      index_ok word j hj, bind_ok, show 8#usize*i = ok off from mul_index _ _ _,
      show off+j = ok k from next_index _ _ _, update_ok bs k _ hk,
      show j+1#usize = ok j' from next_index _ _ _]
  · intro bs j h
    simp only [arithmetic.encode_loop0_loop0.body, show ¬ j < 8#usize from Nat.not_lt.mpr h,
      ite_false]

private theorem encode_loop_value (a : Array U64 7#usize) (out : Array U8 52#usize) (i : Usize)
    (hi : i.val ≤ 6) (h : bytePrefix out (8*i.val) = limbPrefix a i.val) :
    ∃ r, arithmetic.encode_loop0 a out i = ok r ∧ bytePrefix r 48 = limbPrefix a 6 := by
  generalize hf : 6-i.val = fuel
  induction fuel generalizing i out with
  | zero =>
    have ei : i.val = 6 := by omega
    refine ⟨out, ?_, by simpa only [ei, Nat.reduceMul] using h⟩
    unfold arithmetic.encode_loop0
    apply loop_last
    simp only [arithmetic.encode_loop0.body, show ¬i < 6#usize from by change ¬ i.val < 6; omega, ite_false]
  | succ fuel ih =>
    have ilt : i.val < 6 := by omega
    have inA : i.val < 7 := by omega
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 6) (by decide))
    let word := core.num.U64.to_le_bytes a[i.val]!
    obtain ⟨out', eo, ho⟩ := encode_word out word i ilt
    have inv : bytePrefix out' (8*j.val) = limbPrefix a j.val := by
      rw [show j.val = i.val+1 from rfl, limbPrefix_succ, show 8*(i.val+1) = 8*i.val+8 from by omega]
      unfold bytePrefix
      rw [leDigits_append, show 256^(8*i.val) = B^i.val from by rw [pow_mul]; rfl]
      have e₁ : leDigits 256 (8*i.val) (fun k => out'[k]!.val) =
          leDigits 256 (8*i.val) (fun k => out[k]!.val) := by
        apply leDigits_congr
        intro k hk
        rw [ho k (by omega), ite_eq_right (by omega)]
      have e₂ : leDigits 256 8 (fun k => out'[8*i.val+k]!.val) = a[i.val]!.val := by
        rw [← to_le_bytes64_value a[i.val]!]
        apply leDigits_congr
        intro k hk
        rw [ho (8*i.val+k) (by omega), ite_eq_left (by omega),
          show 8*i.val+k-8*i.val = k from by omega]
      rw [e₁,e₂]
      change bytePrefix out (8*i.val) + _ = _
      rw [h]
    have jval : j.val = i.val+1 := rfl
    obtain ⟨r,er,hr⟩ := ih out' j (by rw [jval]; omega) inv (by rw [jval]; omega)
    refine ⟨r, ?_, hr⟩
    unfold arithmetic.encode_loop0 at er ⊢
    apply loop_next _ er
    simp only [arithmetic.encode_loop0.body, show i < 6#usize from ilt, ite_true,
      index_ok a i inA, bind_ok, lift, show core.num.U64.to_le_bytes a[i.val]! = word from rfl,
      eo, show i+1#usize = ok j from next_index _ _ _]

private theorem bytePrefix_set_next (out : Array U8 52#usize) (i : Usize) (x : U8)
    (hi : i.val < 52) :
    bytePrefix (out.set i x) (i.val+1) = bytePrefix out i.val + 256^i.val*x.val := by
  have earlier : bytePrefix (out.set i x) i.val = bytePrefix out i.val := by
    apply leDigits_congr
    intro j hj
    exact congrArg UScalar.val (Array.getElem!_Nat_set_ne out i j x (by omega))
  change leDigits 256 (i.val+1) _ = _
  rw [leDigits_append]
  change bytePrefix (out.set i x) i.val + 256^i.val *
    ((out.set i x)[i.val]!.val + 256 * 0) = _
  rw [earlier, read_set out i x i.val rfl hi, Nat.mul_zero, Nat.add_zero]

private theorem encode_tail_value (out : Array U8 52#usize) (tail : Array U8 4#usize) :
    let s₁ := out.set 48#usize tail[0]!
    let s₂ := s₁.set 49#usize tail[1]!
    let s₃ := s₂.set 50#usize tail[2]!
    let r := s₃.set 51#usize tail[3]!
    bytesToNat r = bytePrefix out 48 + 256^48 * bytesToNat tail := by
  intro s₁ s₂ s₃ r
  have e₀ : bytePrefix s₁ 49 = bytePrefix out 48 + 256^48*tail[0]!.val :=
    bytePrefix_set_next out 48#usize tail[0]! (by decide)
  have e₁ : bytePrefix s₂ 50 = bytePrefix s₁ 49 + 256^49*tail[1]!.val :=
    bytePrefix_set_next s₁ 49#usize tail[1]! (by decide)
  have e₂ : bytePrefix s₃ 51 = bytePrefix s₂ 50 + 256^50*tail[2]!.val :=
    bytePrefix_set_next s₂ 50#usize tail[2]! (by decide)
  have e₃ : bytePrefix r 52 = bytePrefix s₃ 51 + 256^51*tail[3]!.val :=
    bytePrefix_set_next s₃ 51#usize tail[3]! (by decide)
  have mass : bytesToNat tail = tail[0]!.val + 256*(tail[1]!.val + 256*(tail[2]!.val + 256*tail[3]!.val)) := by
    change leDigits 256 4 (fun j => tail[j]!.val) = _
    simp only [leDigits, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero]
  change bytePrefix r 52 = _
  rw [e₃, e₂, e₁, e₀, mass]
  ring

theorem arithmetic_encode_spec (a : Array U64 7#usize) (ha : limbsValue a < 2^416) :
    ∃ r, arithmetic.encode a = ok r ∧ bytesToNat r = limbsValue a := by
  obtain ⟨out, eo, ho⟩ := encode_loop_value a (Array.repeat _ 0#u8) 0#usize (by decide) rfl
  let tail := core.num.U32.to_le_bytes (UScalar.cast .U32 a[6]!)
  let s₁ := out.set 48#usize tail[0]!
  let s₂ := s₁.set 49#usize tail[1]!
  let s₃ := s₂.set 50#usize tail[2]!
  let r := s₃.set 51#usize tail[3]!
  refine ⟨r, ?_, ?_⟩
  · simp only [arithmetic.encode, eo, bind_ok, index_ok a 6#usize (by decide), lift]
    change (do
      let v0 ← Array.index_usize tail 0#usize
      let a0 ← Array.update out 48#usize v0
      let v1 ← Array.index_usize tail 1#usize
      let a1 ← Array.update a0 49#usize v1
      let v2 ← Array.index_usize tail 2#usize
      let a2 ← Array.update a1 50#usize v2
      let v3 ← Array.index_usize tail 3#usize
      Array.update a2 51#usize v3) = _
    simp only [index_ok tail 0#usize (by decide), index_ok tail 1#usize (by decide),
      index_ok tail 2#usize (by decide), index_ok tail 3#usize (by decide),
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, bind_tc_ok]
    rw [update_ok out 48#usize tail[0]! (by decide), bind_tc_ok]
    change (do let t ← Array.update s₁ 49#usize tail[1]!
               let t' ← Array.update t 50#usize tail[2]!
               Array.update t' 51#usize tail[3]!) = _
    rw [update_ok s₁ 49#usize tail[1]! (by decide), bind_tc_ok]
    change (do let t ← Array.update s₂ 50#usize tail[2]!; Array.update t 51#usize tail[3]!) = _
    rw [update_ok s₂ 50#usize tail[2]! (by decide), bind_tc_ok]
    exact update_ok s₃ 51#usize tail[3]! (by decide)
  · have hl : limbsValue a = limbPrefix a 6 + B^6*a[6]!.val := limbPrefix_succ a 6
    have ht : a[6]!.val < 2^32 := by
      have eq : B^6 = 2^384 := by decide
      rw [hl, eq] at ha
      omega
    have valueTail : bytesToNat tail = a[6]!.val :=
      (to_le_bytes32_value _).trans (UScalar.cast_val_mod_pow_of_inBounds_eq .U32 a[6]! ht)
    calc
      bytesToNat r = bytePrefix out 48 + 256^48 * bytesToNat tail := encode_tail_value out tail
      _ = limbsValue a := by rw [ho, valueTail, show 256^48 = B^6 from by decide, hl]


/-- Liquidus416's base field modulus. -/
abbrev p : Nat := Solidus416Math.n

abbrev F := Solidus416Math.Liquidus416.F

def toNatRust (a : FieldElement) : Nat := limbsValue a

/-- Each extracted field array stores its canonical integer representative. -/
def ValidRust (a : FieldElement) : Prop := toNatRust a < p

def toField (a : FieldElement) : F := Solidus416Math.residueN (toNatRust a)

theorem toField_val (a : FieldElement) : (toField a).val = toNatRust a % p := rfl

theorem toField_val_of_valid (a : FieldElement) (ha : ValidRust a) :
    (toField a).val = toNatRust a := by rw [toField_val, Nat.mod_eq_of_lt ha]

theorem canonical_digits (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b)
    (h : toField a = toField b) : a = b := by
  apply limbsValue_inj
  exact (toField_val_of_valid a ha).symm.trans
    ((congrArg Fin.val h).trans (toField_val_of_valid b hb))

theorem field_modulus : limbsValue field.P = p := by
  rw [field.P]
  decide +kernel

private theorem field_c : limbsValue field.P + limbsValue field.C = 2^(384+(30#usize).val) := by
  rw [field.P, field.C]
  decide +kernel

private theorem field_c_bound : limbsValue field.C < 2^208 := by
  rw [field.C]
  decide +kernel

private theorem field_wide_c :
    limbsValue field.WIDE_C = 2^(64-(30#usize).val)*limbsValue field.C := by
  rw [field.WIDE_C, field.C]
  decide +kernel

theorem rust_from_u64_spec (v : U64) :
    ∃ r, FieldElement.from_u64 v = ok r ∧ ValidRust r ∧ toNatRust r = v.val := by
  let r := Array.make 7#usize [v,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64]
  have e : toNatRust r = v.val := by
    change leDigits B (1+6) (fun j => r[j]!.val) = _
    rw [leDigits_append]
    have rest : leDigits B 6 (fun j => r[1+j]!.val) = 0 := by
      have clean : leDigits B 6 (fun j => r[1+j]!.val) = leDigits B 6 (fun _ => 0) := by
        apply leDigits_congr
        intro j hj
        interval_cases j <;> rfl
      exact clean.trans rfl
    rw [rest, Nat.mul_zero, Nat.add_zero]
    simp only [leDigits, Nat.mul_zero, Nat.add_zero]
    rfl
  have hv : v.val < 2^64 := v.bv.isLt
  exact ⟨r,rfl,by unfold ValidRust; rw [e]; exact hv.trans (by decide),e⟩

theorem rust_zero_spec :
    ∃ r, FieldElement.ZERO = ok r ∧ ValidRust r ∧ toField r = 0 := by
  obtain ⟨r,er,hr,hn⟩ := rust_from_u64_spec 0#u64
  refine ⟨r, ?_,hr,Fin.ext ?_⟩
  · simpa only [FieldElement.ZERO] using er
  · rw [toField_val_of_valid r hr, hn]
    rfl

theorem rust_one_spec :
    ∃ r, FieldElement.ONE = ok r ∧ ValidRust r ∧ toField r = 1 := by
  obtain ⟨r,er,hr,hn⟩ := rust_from_u64_spec 1#u64
  refine ⟨r, ?_,hr,Fin.ext ?_⟩
  · simpa only [FieldElement.ONE] using er
  · rw [toField_val_of_valid r hr, hn]
    rfl

theorem rust_sqrt_m1_spec :
    ValidRust FieldElement.SQRT_M1 ∧ toField FieldElement.SQRT_M1 = Solidus416Math.SQRT_M1 := by
  unfold FieldElement.SQRT_M1
  exact ⟨by unfold ValidRust; decide +kernel, by decide +kernel⟩

theorem rust_minus_one_spec :
    ∃ r, FieldElement.MINUS_ONE = ok r ∧ ValidRust r ∧ toField r = -1 := by
  let r := Array.make 7#usize
    [12872805364538678348#u64,4517216231084204383#u64,9255825381266277964#u64,
     18446744073709521780#u64,18446744073709551615#u64,18446744073709551615#u64,1073741823#u64]
  refine ⟨r, ?_, ?_, ?_⟩
  · unfold FieldElement.MINUS_ONE field.P_MINUS_ONE
    let head := field.P[(0#usize).val]!
    have h : head.val ≥ 1 := by decide +kernel
    simp only [index_ok field.P 0#usize (by decide), bind_ok]
    change (do
      let a ← (do let w ← head - 1#u64; field.P.update 0#usize w)
      ok a) = _
    rw [sub_ok head 1#u64 h, bind_tc_ok, update_ok field.P 0#usize _ (by decide), bind_tc_ok]
    apply congrArg Result.ok
    unfold head r
    rw [field.P]
    decide +kernel
  · unfold r ValidRust
    decide +kernel
  · unfold r
    decide +kernel

theorem rust_add_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.add a b = ok r ∧ ValidRust r ∧ toField r = toField a + toField b := by
  obtain ⟨r,er,hr⟩ := arithmetic_add_spec a b field.P
    (by rw [field_modulus]; exact ha) (by rw [field_modulus]; exact hb) (by rw [field_modulus]; decide)
  rw [field_modulus] at hr
  have v : ValidRust r := by
    change limbsValue r < p
    rw [hr]
    exact Nat.mod_lt _ Solidus416Math.n_pos
  refine ⟨r,by simp only [FieldElement.add,er,bind_ok],v,Fin.ext ?_⟩
  rw [toField_val_of_valid r v, Fin.val_add, toField_val_of_valid a ha,
    toField_val_of_valid b hb]
  exact hr

theorem rust_sub_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.sub a b = ok r ∧ ValidRust r ∧ toField r = toField a - toField b := by
  obtain ⟨r,er,hr⟩ := arithmetic_sub_spec a b field.P (by rw [field_modulus]; exact ha) (by rw [field_modulus]; exact hb)
  rw [field_modulus] at hr
  have v : ValidRust r := by
    change limbsValue r < p
    rw [hr]
    exact Nat.mod_lt _ Solidus416Math.n_pos
  refine ⟨r,by simp only [FieldElement.sub,er,bind_ok],v,Fin.ext ?_⟩
  rw [toField_val_of_valid r v, Fin.val_sub, toField_val_of_valid a ha,
    toField_val_of_valid b hb]
  change limbsValue r = ((p - limbsValue b) + limbsValue a) % p
  rw [hr]
  exact congrArg (· % p) (by
    have h : limbsValue b ≤ p := Nat.le_of_lt hb
    omega)

theorem rust_neg_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.neg a = ok r ∧ ValidRust r ∧ toField r = -toField a := by
  obtain ⟨z,ez,hz,nz⟩ := rust_zero_spec
  obtain ⟨r,er,hr,nr⟩ := rust_sub_spec z a hz ha
  exact ⟨r,by simp only [FieldElement.neg,ez,bind_ok,er],hr,by
    rw [nr, nz, Fin.sub_eq_add_neg, Fin.zero_add]⟩

theorem rust_double_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.double a = ok r ∧ ValidRust r ∧ toField r = toField a + toField a :=
  rust_add_spec a a ha ha

private theorem reduce_narrow_field (a : Array U64 7#usize) :
    ∃ r, arithmetic.reduce_narrow 30#usize a field.C field.P = ok r ∧
      ValidRust r ∧ toNatRust r = limbsValue a % p := by
  obtain ⟨r,er,hr⟩ := arithmetic_reduce_narrow_spec 30#usize a field.C field.P
    (Or.inr rfl) field_c field_c_bound
  rw [field_modulus] at hr
  exact ⟨r,er,(by change limbsValue r < p; rw [hr]; exact Nat.mod_lt _ Solidus416Math.n_pos),hr⟩

private theorem reduce_wide_field (a : Array U64 14#usize) (h : a[13]!.val = 0) :
    ∃ r, FieldElement.reduce_wide a = ok r ∧ ValidRust r ∧ toNatRust r = limbsValue a % p := by
  obtain ⟨r,er,hr⟩ := arithmetic_reduce_wide_spec 30#usize a field.C field.WIDE_C field.P
    (Or.inr rfl) field_c field_c_bound field_wide_c h
  rw [field_modulus] at hr
  exact ⟨r,by simp only [FieldElement.reduce_wide,er,bind_ok],(by change limbsValue r < p; rw [hr]; exact Nat.mod_lt _ Solidus416Math.n_pos),hr⟩

theorem arithmetic_decode_canonical_eq_spec (bs : Array U8 52#usize) (m : Array U64 7#usize)
    (modulus : Nat) (e : limbsValue m = modulus) :
    ∃ r, arithmetic.decode_canonical bs m =
        ok (r, choiceOfBool (decide (bytesToNat bs < modulus))) ∧
      limbsValue r = if bytesToNat bs < modulus then bytesToNat bs else 0 := by
  subst modulus
  exact arithmetic_decode_canonical_spec bs m

private theorem canonical_value_lt (x m : Nat) (hm : 0 < m) : (if x < m then x else 0) < m := by
  split <;> assumption

theorem canonical_decode_wrapper_spec (bs : Array U8 52#usize) (m : Array U64 7#usize)
    (modulus : Nat) (hm : limbsValue m = modulus) (pos : 0 < modulus)
    (run : Result (subtle.CtOption (Array U64 7#usize)))
    (eRun : run = Std.bind (arithmetic.decode_canonical bs m) (fun (r, c) => subtle.CtOption.new r c)) :
    ∃ opt, run = ok opt ∧ limbsValue opt.value < modulus ∧
      opt.flag = choiceOfBool (decide (bytesToNat bs < modulus)) ∧
      limbsValue opt.value = if bytesToNat bs < modulus then bytesToNat bs else 0 := by
  obtain ⟨r, er, hr⟩ := arithmetic_decode_canonical_eq_spec bs m modulus hm
  have valid : limbsValue r < modulus := hr.symm ▸ canonical_value_lt (bytesToNat bs) modulus pos
  let flag := choiceOfBool (decide (bytesToNat bs < modulus))
  refine ⟨⟨r, flag⟩, ?_, valid, rfl, hr⟩
  rw [eRun, er, bind_ok]
  rfl

theorem rust_from_bytes_canonical_spec (bs : Array U8 52#usize) :
    ∃ r, FieldElement.from_bytes_canonical bs = ok r ∧ ValidRust r.value ∧
      r.flag = choiceOfBool (decide (bytesToNat bs < p)) ∧
      toNatRust r.value = if bytesToNat bs < p then bytesToNat bs else 0 := by
  exact canonical_decode_wrapper_spec bs field.P p field_modulus Solidus416Math.n_pos
    (FieldElement.from_bytes_canonical bs) rfl

theorem rust_from_bytes_mod_p_spec (bs : Array U8 52#usize) :
    ∃ r, FieldElement.from_bytes_mod_p bs = ok r ∧ ValidRust r ∧ toNatRust r = bytesToNat bs % p := by
  obtain ⟨a,ea,ha⟩ := arithmetic_decode_spec bs
  obtain ⟨r,er,hr,nr⟩ := reduce_narrow_field a
  exact ⟨r,by simp only [FieldElement.from_bytes_mod_p,ea,er,bind_ok], hr, (by rw [nr,ha])⟩

theorem rust_from_bytes_mod_p_wide_spec (bs : Array U8 104#usize) :
    ∃ r, FieldElement.from_bytes_mod_p_wide bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs % p := by
  obtain ⟨a,ea,ha,ht⟩ := arithmetic_decode_wide_spec bs
  obtain ⟨r,er,hr,nr⟩ := reduce_wide_field a ht
  exact ⟨r,by simp only [FieldElement.from_bytes_mod_p_wide,ea,er,bind_ok], hr, (by rw [nr,ha])⟩

theorem rust_to_bytes_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ bs, FieldElement.to_bytes a = ok bs ∧ bytesToNat bs = toNatRust a :=
  arithmetic_encode_spec a (ha.trans (by decide))

theorem last_zero_of_wide_bound (r : Array U64 14#usize) (h : limbsValue r < 2^832) :
    r[13]!.val = 0 := by
  have e : limbsValue r = limbPrefix r 13 + B^13*r[13]!.val := limbPrefix_succ r 13
  by_contra nz
  have one : 1 ≤ r[13]!.val := by omega
  have hge := Nat.mul_le_mul_left (B^13) one
  simp only [Nat.mul_one] at hge
  have radixPower : B^13 = 2^832 := by decide
  rw [radixPower] at e hge
  omega

theorem rust_mul_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.mul a b = ok r ∧ ValidRust r ∧ toField r = toField a * toField b := by
  obtain ⟨a',ea,na⟩ := arithmetic_mul_spec a b
  have htop : a'[13]!.val = 0 := by
    apply last_zero_of_wide_bound
    rw [na]
    have ea : limbsValue a < 2^414 := ha.trans (by decide)
    have eb : limbsValue b < 2^414 := hb.trans (by decide)
    calc
      _ ≤ 2^414 * 2^414 := Nat.mul_le_mul ea.le eb.le
      _ < 2^832 := by decide
  obtain ⟨r,er,hr,nr⟩ := reduce_wide_field a' htop
  refine ⟨r,by simp only [FieldElement.mul,ea,er,bind_ok], hr, Fin.ext ?_⟩
  rw [toField_val_of_valid r hr,Fin.val_mul,toField_val_of_valid a ha,toField_val_of_valid b hb,nr,na]
  rfl

theorem rust_ct_eq_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    FieldElement.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (choiceOfBool (decide (toField a = toField b))) := by
  have cmp (x y : U64) : U64.Insts.SubtleConstantTimeEq.ct_eq x y =
      ok (if x = y then 1#u8 else 0#u8) := by
    simp only [U64.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]
  have h : a = b ↔ toField a = toField b :=
    ⟨congrArg toField, canonical_digits a b ha hb⟩
  simp only [FieldElement.Insts.SubtleConstantTimeEq.ct_eq, lift,bind_ok,
    array_ct_eq_spec liquidus416.U64.Insts.SubtleConstantTimeEq cmp,h,choiceOfBool,decide_eq_true_eq]

theorem rust_is_zero_spec (a : FieldElement) (ha : ValidRust a) :
    FieldElement.is_zero a = ok (choiceOfBool (decide (toField a = 0))) := by
  obtain ⟨z,ez,hz,nz⟩ := rust_zero_spec
  simp only [FieldElement.is_zero,ez,bind_ok,rust_ct_eq_spec a z ha hz,nz]

theorem rust_is_negative_spec (a : FieldElement) (ha : ValidRust a) :
    FieldElement.is_negative a = ok (choiceOfBool (Solidus416Math.Liquidus416.isNeg (toField a))) := by
  have hm : (a[0]! &&& 1#u64).val = a[0]!.val % 2 :=
    Nat.and_two_pow_sub_one_eq_mod _ 1
  have hsmall : (a[0]! &&& 1#u64).val < 2^8 := by omega
  have par : toNatRust a % 2 = a[0]!.val % 2 := by
    change (a[0]!.val + B*leDigits B 6 (fun j => a[j+1]!.val)) % 2 = _
    rw [show B = 2 * (9223372036854775808 : Nat) from rfl, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  unfold FieldElement.is_negative
  simp only [index_ok a 0#usize (by decide),bind_ok,lift,subtle.Choice.Insts.CoreConvertFromU8.from]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (UScalar.cast .U8 (a[0]! &&& 1#u64)).val = _
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U8 _ hsmall,hm,← par,
    ← toField_val_of_valid a ha]
  unfold Solidus416Math.Liquidus416.isNeg choiceOfBool
  split <;> rename_i h
  · exact beq_iff_eq.mp h
  · have hn := Bool.eq_false_iff.mpr h
    rw [beq_eq_false_iff_ne] at hn
    change _ = 0
    omega

theorem rust_conditional_select_bool (a b : FieldElement) (f : Bool) :
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b (choiceOfBool f) =
      ok (if f then b else a) := by
  simp only [FieldElement.Insts.SubtleConditionallySelectable.conditional_select,
    arithmetic_select_spec,bind_ok]

theorem rust_conditional_select_spec (a b : FieldElement) (choice : U8)
    (ha : ValidRust a) (hb : ValidRust b) (h : choice = 0#u8 ∨ choice = 1#u8) :
    ∃ r, FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      ValidRust r ∧ (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) := by
  rcases h with rfl | rfl
  · exact ⟨a,rust_conditional_select_bool a b false,ha,fun _ => rfl,
      fun h => ((by decide : (0#u8 : U8) ≠ 1#u8) h).elim⟩
  · exact ⟨b,rust_conditional_select_bool a b true,hb,
      fun h => ((by decide : (1#u8 : U8) ≠ 0#u8) h).elim,fun _ => rfl⟩

theorem rust_ct_abs_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.ct_abs a = ok r ∧ ValidRust r ∧
      toField r = Solidus416Math.Liquidus416.ct_abs (toField a) := by
  obtain ⟨b,eb,hb,nb⟩ := rust_neg_spec a ha
  let f := Solidus416Math.Liquidus416.isNeg (toField a)
  let r := if f then b else a
  refine ⟨r,by simp only [FieldElement.ct_abs,eb,bind_ok,rust_is_negative_spec a ha,
    rust_conditional_select_bool,r,f], ?_, ?_⟩
  · unfold r
    split <;> assumption
  · unfold r Solidus416Math.Liquidus416.ct_abs
    change toField (if f then b else a) = if f then -toField a else toField a
    split <;> simp only [nb]


private theorem mul_small_loop_spec (a : FieldElement) (k : U32)
    (out : Array U64 7#usize) (carry : U64) (i : Usize) (hi : i.val ≤ 7)
    (mass : limbPrefix out i.val + B^i.val * carry.val = limbPrefix a i.val * k.val) :
    ∃ (r : Array U64 7#usize) (c : U64), arithmetic.mul_small_loop a k out carry i = ok r ∧
      limbsValue r + B^7 * c.val = limbsValue a * k.val := by
  generalize fuelEq : 7 - i.val = fuel
  induction fuel generalizing out carry i with
  | zero =>
    have e : i.val = 7 := by omega
    refine ⟨out, carry, ?_, ?_⟩
    · unfold arithmetic.mul_small_loop
      apply loop_last
      simp only [arithmetic.mul_small_loop.body, show ¬ i < 7#usize from by
        change ¬ i.val < 7; omega, ite_false]
    · change limbPrefix out 7 + B^7 * carry.val = limbPrefix a 7 * k.val
      rw [e] at mass
      exact mass
  | succ fuel ih =>
    have inside : i.val < 7 := by omega
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 7) (by decide))
    have jval : j.val = i.val + 1 := rfl
    let factor := core.convert.num.FromU64U32.from k
    obtain ⟨lo, hi, e, h⟩ := mac_spec a[i.val]! factor 0#u64 carry
    change lo.val + B * hi.val = a[i.val]!.val * factor.val + 0 + carry.val at h
    rw [core.convert.num.FromU64U32.from_val_eq, Nat.add_zero] at h
    have next : limbPrefix (out.set i lo) j.val + B^j.val * hi.val = limbPrefix a j.val * k.val := by
      rw [jval, limbPrefix_succ, limbPrefix_succ, limbPrefix_set,
        read_set out i lo i.val rfl inside, Nat.pow_succ]
      have hm := congrArg (B^i.val * ·) h
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hm ⊢
      omega
    obtain ⟨r, c, er, hr⟩ := ih (out.set i lo) hi j (by rw [jval]; omega)
      next (by rw [jval]; omega)
    refine ⟨r, c, ?_, hr⟩
    unfold arithmetic.mul_small_loop at er ⊢
    apply loop_next (y := (out.set i lo, hi, j)) _ er
    simp only [arithmetic.mul_small_loop.body, show i < 7#usize from inside, ite_true,
      index_ok a i inside, lift, bind_ok, show core.convert.num.FromU64U32.from k = factor from rfl,
      e, show i + 1#usize = ok j from next_index _ _ _]
    change (do let q ← Array.update out i lo; ok (cont (q, hi, j))) = _
    rw [update_ok out i lo inside, bind_tc_ok]

theorem rust_mul_small_spec (a : FieldElement) (ha : ValidRust a) (k : U32) :
    ∃ r, FieldElement.mul_small a k = ok r ∧ ValidRust r ∧
      toField r = toField a * Solidus416Math.residueN k.val := by
  obtain ⟨prod, carry, e, h⟩ := mul_small_loop_spec a k
    (Array.repeat 7#usize 0#u64) 0#u64 0#usize (by decide)
    (by change 0 + B^0 * (0 : Nat) = 0 * k.val; simp)
  have ka : k.val < 2^32 := k.bv.isLt
  have boundA : limbsValue a < 2^414 := ha.trans (by decide)
  have bound : limbsValue a * k.val < B^7 := calc
    _ ≤ 2^414 * 2^32 := Nat.mul_le_mul boundA.le ka.le
    _ < _ := by decide
  have zero : carry.val = 0 := by
    by_contra hz
    have h' := Nat.mul_le_mul_left (B^7) (by omega : 1 ≤ carry.val)
    omega
  rw [zero, Nat.mul_zero, Nat.add_zero] at h
  obtain ⟨r, er, hr, nr⟩ := reduce_narrow_field prod
  refine ⟨r, ?_, hr, Fin.ext ?_⟩
  · simp only [FieldElement.mul_small, arithmetic.mul_small, e, er, bind_ok]
  · rw [toField_val_of_valid r hr, nr, h, Fin.val_mul, toField_val_of_valid a ha]
    change _ = (limbsValue a * (k.val % p)) % p
    exact (Nat.mul_mod_mod ..).symm


/-! ### Optimized square -/

private def squareWeight (a : FieldElement) (i : Nat) : Nat :=
  B ^ i * a[i]!.val

private def squareRow (w : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => squareRow w i j + if i < j then w i * w j else 0

private def squareCross (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => squareCross w i + squareRow w i 7

private def squareDiagonal (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => squareDiagonal w i + w i ^ 2

private theorem squareRow_start (w : Nat → Nat) (i j : Nat) (hj : j ≤ i + 1) :
    squareRow w i j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [squareRow, ih (by omega), ite_eq_right (by omega), Nat.add_zero]

private theorem square_mass (a : FieldElement) :
    2 * squareCross (squareWeight a) 6 + squareDiagonal (squareWeight a) 7 =
      limbsValue a ^ 2 := by
  have eq : ∀ w : Nat → Nat,
      2 * squareCross w 6 + squareDiagonal w 7 =
        (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6) ^ 2 := by
    intro w
    simp only [squareCross, squareRow, squareDiagonal, Nat.reduceLT,
      ite_true, ite_false, Nat.add_zero, Nat.zero_add]
    ring
  rw [eq]
  congr 1
  change _ = limbPrefix a 7
  rw [limbPrefix_succ a 6, limbPrefix_succ a 5, limbPrefix_succ a 4,
    limbPrefix_succ a 3, limbPrefix_succ a 2, limbPrefix_succ a 1, limbPrefix_succ a 0]
  simp only [show limbPrefix a 0 = 0 from rfl, squareWeight, Nat.zero_add]

private theorem square_cross_row (a : FieldElement) (i : Usize) (hi : i.val < 6)
    (p : Array U64 14#usize) (carry : U64) (j : Usize) (hij : i.val < j.val) (hj : j.val ≤ 7) :
    ∃ r c, arithmetic.square_loop0_loop0 a p i carry j = ok (r, c) ∧
      limbsValue r + B ^ (i.val + 7) * c.val + squareRow (squareWeight a) i.val j.val =
        limbsValue p + B ^ (i.val + j.val) * carry.val + squareRow (squareWeight a) i.val 7 ∧
      ∀ k, i.val + 7 ≤ k → r[k]! = p[k]! := by
  by_cases h : j.val < 7
  · let k := Usize.ofNat (i.val + j.val) (by change _ ≤ 4294967295; omega)
    let j' := Usize.ofNat (j.val + 1) (by change _ ≤ 4294967295; omega)
    have hk : k.val < 14 := by change i.val + j.val < 14; omega
    have nk : k.val = i.val + j.val := rfl
    have nj : j'.val = j.val + 1 := rfl
    have ek : i + j = ok k := next_index _ _ _
    have ej : j + 1#usize = ok j' := next_index _ _ _
    obtain ⟨lo, c, ec, hc⟩ := mac_spec a[i.val]! a[j.val]! p[k.val]! carry
    obtain ⟨out, outC, eout, mass, tail⟩ :=
      square_cross_row a i hi (p.set k lo) c j' (by omega) (by omega)
    refine ⟨out, outC, ?_, ?_, ?_⟩
    · unfold arithmetic.square_loop0_loop0 at eout ⊢
      apply loop_next (y := (p.set k lo, c, j')) _ eout
      simp only [arithmetic.square_loop0_loop0.body, show j < 7#usize from h, ite_true,
        index_ok a i (by change i.val < 7; omega), index_ok a j h, ek,
        index_ok p k hk, bind_ok, ec, ej]
      change Std.bind (Array.update p k lo) (fun q => ok (cont (q, c, j'))) = _
      rw [update_ok p k lo hk, bind_ok]
    · have hset := WideArithmetic.value_set p k lo hk
      change limbsValue (p.set k lo) + B ^ k.val * p[k.val]!.val =
        limbsValue p + B ^ k.val * lo.val at hset
      have setMass : limbsValue (p.set k lo) + B ^ (i.val + j.val) * p[k.val]!.val =
          limbsValue p + B ^ (i.val + j.val) * lo.val := by
        simpa only [← nk] using hset
      have hstep := congrArg (fun x : Nat => B ^ (i.val + j.val) * x) hc
      change B ^ (i.val + j.val) * (lo.val + B * c.val) =
        B ^ (i.val + j.val) * (a[i.val]!.val * a[j.val]!.val + p[k.val]!.val + carry.val) at hstep
      have cross : B ^ (i.val + j.val) * (a[i.val]!.val * a[j.val]!.val) =
          squareWeight a i.val * squareWeight a j.val := by
        rw [squareWeight, squareWeight, pow_add]
        ac_rfl
      simp only [Nat.mul_add] at hstep
      rw [← Nat.mul_assoc (B ^ (i.val + j.val)) B c.val, ← pow_succ, cross] at hstep
      have rowStep : squareRow (squareWeight a) i.val j'.val =
          squareRow (squareWeight a) i.val j.val +
            squareWeight a i.val * squareWeight a j.val := by
        rw [nj]
        change (_ + if i.val < j.val then _ else 0) = _
        rw [ite_eq_left hij]
      rw [rowStep, show i.val + j'.val = (i.val + j.val).succ by omega] at mass
      have combine {out terminal row cross stored next remaining old lo oldp previous : Nat}
          (m : out + terminal + (row + cross) = stored + next + remaining)
          (s : stored + old = oldp + lo)
          (d : lo + next = cross + old + previous) :
          out + terminal + row = oldp + previous + remaining := by omega
      exact combine mass setMass hstep
    · intro t ht
      rw [tail _ ht, Array.getElem!_Nat_set_ne p k t lo (by change i.val + j.val ≠ t; omega)]
  · have e : j.val = 7 := by omega
    refine ⟨p, carry, ?_, by rw [e], fun _ _ => rfl⟩
    unfold arithmetic.square_loop0_loop0
    apply loop_last
    simp only [arithmetic.square_loop0_loop0.body, show ¬j < 7#usize from h, ite_false]
termination_by 7 - j.val
decreasing_by change 7 - (j.val + 1) < 7 - j.val; omega

private theorem square_cross_stored_mass (a : FieldElement) (p part : Array U64 14#usize)
    (i j k : Usize) (c : U64) (nk : k.val = i.val + 7) (nj : j.val = i.val + 1)
    (hk : k.val < 14) (slot : part[k.val]! = 0#u64)
    (hm : limbsValue p = squareCross (squareWeight a) i.val)
    (hpart : limbsValue part + B ^ (i.val + 7) * c.val + squareRow (squareWeight a) i.val j.val =
      limbsValue p + squareRow (squareWeight a) i.val 7) :
    limbsValue (part.set k c) = squareCross (squareWeight a) j.val := by
  have write := WideArithmetic.value_set part k c hk
  change limbsValue (part.set k c) + B ^ k.val * part[k.val]!.val =
    limbsValue part + B ^ k.val * c.val at write
  rw [slot, nk] at write
  have w : limbsValue (part.set k c) = limbsValue part + B ^ (i.val + 7) * c.val := by
    simpa only [show (0#u64 : U64).val = 0 from rfl, Nat.mul_zero, Nat.add_zero] using write
  have emptyRow := squareRow_start (squareWeight a) i.val j.val (Nat.le_of_eq nj)
  rw [emptyRow, Nat.add_zero, hm] at hpart
  calc
    _ = limbsValue part + B ^ (i.val + 7) * c.val := w
    _ = squareCross (squareWeight a) i.val + squareRow (squareWeight a) i.val 7 := hpart
    _ = squareCross (squareWeight a) j.val := by
      rw [nj]
      rfl

private theorem square_cross_mir_step (a : FieldElement) (p part : Array U64 14#usize)
    (i j k : Usize) (c : U64) (hi : i.val < 6) (hk : k.val < 14)
    (ej : i + 1#usize = ok j) (ek : i + 7#usize = ok k)
    (e : arithmetic.square_loop0_loop0 a p i 0#u64 j = ok (part, c)) :
    arithmetic.square_loop0.body a p i = ok (cont (part.set k c, j)) := by
  simp only [arithmetic.square_loop0.body, show i < 6#usize from hi, ite_true, ej, bind_ok, e]
  change Std.bind (i + 7#usize) (fun slot =>
    Std.bind (Array.update part slot c) (fun q => ok (cont (q, j)))) = _
  rw [ek, bind_ok, update_ok part k c hk, bind_ok]

private theorem square_cross_body_step (a : FieldElement) (p : Array U64 14#usize)
    (i : Usize) (hi : i.val < 6) (mass : limbsValue p = squareCross (squareWeight a) i.val)
    (tail : ∀ t, i.val + 7 ≤ t → t < 14 → p[t]! = 0#u64) :
    ∃ q j, arithmetic.square_loop0.body a p i = ok (cont (q, j)) ∧
      j.val = i.val + 1 ∧ limbsValue q = squareCross (squareWeight a) j.val ∧
      ∀ t, j.val + 7 ≤ t → t < 14 → q[t]! = 0#u64 := by
  have upper : 14 ≤ Usize.max := by cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]
  obtain ⟨j, ej, nj⟩ := WideArithmetic.wideExists
    (Usize.add_spec (x := i) (y := 1#usize) (by change i.val + 1 ≤ Usize.max; omega))
  obtain ⟨k, ek, nk⟩ := WideArithmetic.wideExists
    (Usize.add_spec (x := i) (y := 7#usize) (by change i.val + 7 ≤ Usize.max; omega))
  change j.val = i.val + 1 at nj
  change k.val = i.val + 7 at nk
  have hk : k.val < 14 := by omega
  obtain ⟨part, c, e, hm, unchanged⟩ := square_cross_row a i hi p 0#u64 j (by omega) (by omega)
  have slot : part[k.val]! = 0#u64 :=
    (unchanged k.val nk.ge).trans (tail k.val nk.ge hk)
  have hm' : limbsValue part + B^(i.val+7)*c.val + squareRow (squareWeight a) i.val j.val =
      limbsValue p + squareRow (squareWeight a) i.val 7 := by
    simpa only [show (0#u64 : U64).val = 0 from rfl, Nat.mul_zero, Nat.add_zero] using hm
  have nextMass := square_cross_stored_mass a p part i j k c nk nj hk slot mass hm'
  have nextTail (t : Nat) (ht : j.val + 7 ≤ t) (hb : t < 14) : (part.set k c)[t]! = 0#u64 := by
    have lo : i.val + 7 ≤ t := by clear * - nj ht; omega
    have ne : k.val ≠ t := by clear * - nj nk ht; omega
    exact (Array.getElem!_Nat_set_ne part k t c ne).trans ((unchanged t lo).trans (tail t lo hb))
  exact ⟨part.set k c, j, square_cross_mir_step a p part i j k c hi hk ej ek e, nj, nextMass, nextTail⟩

private theorem square_cross_loop (a : FieldElement) (p : Array U64 14#usize)
    (i : Usize) (hi : i.val ≤ 6)
    (hp : limbsValue p = squareCross (squareWeight a) i.val)
    (hz : ∀ j, i.val + 7 ≤ j → j < 14 → p[j]! = 0#u64) :
    ∃ r, arithmetic.square_loop0 a p i = ok r ∧ limbsValue r = squareCross (squareWeight a) 6 := by
  have run : arithmetic.square_loop0 a p i ⦃ r => limbsValue r = squareCross (squareWeight a) 6 ⦄ := by
    unfold arithmetic.square_loop0
    apply loop.spec_decr_nat (fun (_, row) => 6 - row.val)
      (fun (acc, row) => row.val ≤ 6 ∧ limbsValue acc = squareCross (squareWeight a) row.val ∧
        ∀ t, row.val + 7 ≤ t → t < 14 → acc[t]! = 0#u64)
    · rintro ⟨acc, row⟩ ⟨hRow, mass, tail⟩
      by_cases h : row.val < 6
      · obtain ⟨q, j, step, next, mq, tq⟩ := square_cross_body_step a acc row h mass tail
        change spec (arithmetic.square_loop0.body a acc row) _
        rw [step, spec_ok]
        exact ⟨⟨by omega, mq, tq⟩,
          by change 6 - j.val < 6 - row.val; omega⟩
      · have e : row.val = 6 := by omega
        simp only [arithmetic.square_loop0.body, show ¬row < 6#usize from h, ite_false, spec_ok]
        exact mass.trans (congrArg (squareCross (squareWeight a)) e)
    · exact ⟨hi, hp, hz⟩
  exact WideArithmetic.wideExists run

private theorem square_double_loop (orig p : Array U64 14#usize) (i : Usize) (carry : U64)
    (hi : i.val ≤ 14)
    (mass : limbsValue p + B ^ i.val * carry.val = limbsValue orig + limbPrefix orig i.val)
    (tail : ∀ j, i.val ≤ j → p[j]! = orig[j]!) :
    ∃ r c, arithmetic.square_loop1 p i carry = ok (r, c) ∧
      limbsValue r + B ^ 14 * c.val = 2 * limbsValue orig := by
  by_cases h : i.val < 14
  · let j := Usize.ofNat (i.val + 1) (by change _ ≤ 4294967295; omega)
    have nj : j.val = i.val + 1 := rfl
    have ej : i + 1#usize = ok j := next_index _ _ _
    obtain ⟨lo, c, ec, hc⟩ := adc_spec p[i.val]! p[i.val]! carry
    have write := WideArithmetic.value_set p i lo h
    change limbsValue (p.set i lo) + B ^ i.val * p[i.val]!.val =
      limbsValue p + B ^ i.val * lo.val at write
    have step := congrArg (fun x : Nat => B ^ i.val * x) hc
    change B ^ i.val * (lo.val + B * c.val) =
      B ^ i.val * (p[i.val]!.val + p[i.val]!.val + carry.val) at step
    simp only [Nat.mul_add] at step
    rw [← Nat.mul_assoc (B ^ i.val) B c.val, ← pow_succ] at step
    have mass' : limbsValue (p.set i lo) + B ^ j.val * c.val =
        limbsValue orig + limbPrefix orig j.val := by
      rw [nj, limbPrefix_succ, ← tail i.val (Nat.le_refl _)]
      omega
    obtain ⟨r, c', er, hr⟩ := square_double_loop orig (p.set i lo) j c
      (by omega) mass' (by
        intro t ht
        rw [Array.getElem!_Nat_set_ne p i t lo (by omega)]
        exact tail _ (by omega))
    refine ⟨r, c', ?_, hr⟩
    unfold arithmetic.square_loop1 at er ⊢
    apply loop_next (y := (p.set i lo, j, c)) _ er
    simp only [arithmetic.square_loop1.body, show i < 14#usize from h, ite_true, index_ok p i h,
      ec, bind_ok]
    change Std.bind (Array.update p i lo) (fun q =>
      Std.bind (i + 1#usize) (fun next => ok (cont (q, next, c)))) = _
    rw [update_ok p i lo h, bind_ok, ej, bind_ok]
  · have e : i.val = 14 := by omega
    rw [e, show limbPrefix orig 14 = limbsValue orig from rfl] at mass
    refine ⟨p, carry, ?_, by omega⟩
    unfold arithmetic.square_loop1
    apply loop_last
    simp only [arithmetic.square_loop1.body, show ¬i < 14#usize from h, ite_false]
termination_by 14 - i.val
decreasing_by change 14 - (i.val + 1) < 14 - i.val; omega

private theorem square_word_value (a : U64) :
    let t := core.convert.num.FromU128U64.from a
    (core.num.U128.wrapping_mul t t).val = a.val ^ 2 := by
  dsimp only
  let t := core.convert.num.FromU128U64.from a
  have tv : t.val = a.val := core.convert.num.FromU128U64.from_val_eq _
  have ha : a.val < B := a.bv.isLt
  have hp : a.val ^ 2 < B ^ 2 := Nat.pow_lt_pow_left ha (by decide)
  have ht : t.val * t.val < 2 ^ UScalarTy.U128.numBits := by
    rw [tv, ← pow_two]
    exact hp
  rw [show core.num.U128.wrapping_mul t t = _ from wrapping_mul_exact t t ht,
    UScalar.ofNatCore_val_eq, tv, pow_two]

private theorem square_diagonal_loop (a : FieldElement) (p : Array U64 14#usize)
    (i : Usize) (carry : U64) (hi : i.val ≤ 7) :
    ∃ (r : Array U64 14#usize) (c : U64), arithmetic.square_loop2 a p i carry = ok r ∧
      limbsValue r + B ^ 14 * c.val + squareDiagonal (squareWeight a) i.val =
        limbsValue p + B ^ (2 * i.val) * carry.val + squareDiagonal (squareWeight a) 7 := by
  by_cases h : i.val < 7
  · let k := Usize.ofNat (2 * i.val) (by change _ ≤ 4294967295; omega)
    let k' := Usize.ofNat (k.val + 1) (by change _ ≤ 4294967295; change 2 * i.val + 1 ≤ _; omega)
    let j := Usize.ofNat (i.val + 1) (by change _ ≤ 4294967295; omega)
    have nk : k.val = 2 * i.val := rfl
    have nk' : k'.val = 2 * i.val + 1 := rfl
    have nj : j.val = i.val + 1 := rfl
    have hk : k.val < 14 := by omega
    have hk' : k'.val < 14 := by omega
    have ek : 2#usize * i = ok k := mul_index _ _ _
    have ek' : k + 1#usize = ok k' := next_index _ _ _
    have ej : i + 1#usize = ok j := next_index _ _ _
    let limb := core.convert.num.FromU128U64.from a[i.val]!
    let word := core.num.U128.wrapping_mul limb limb
    let high := UScalar.mk (ty := .U128) (word.bv >>> (64 : Nat))
    let wordLo := UScalar.cast .U64 word
    let wordHi := UScalar.cast .U64 high
    have es : word >>> 64#i32 = ok high := shr_signed _ _ (by decide) (by decide)
    obtain ⟨lo, c, ec, hc⟩ := adc_spec p[k.val]! wordLo carry
    let p' := p.set k lo
    obtain ⟨hiWord, c', ec', hc'⟩ := adc_spec p'[k'.val]! wordHi c
    obtain ⟨r, out, er, mass⟩ :=
      square_diagonal_loop a (p'.set k' hiWord) j c' (by omega)
    refine ⟨r, out, ?_, ?_⟩
    · unfold arithmetic.square_loop2 at er ⊢
      apply loop_next (y := (p'.set k' hiWord, j, c')) _ er
      simp only [arithmetic.square_loop2.body, show i < 7#usize from h, ite_true, index_ok a i h,
        lift, bind_ok, ek, index_ok p k hk]
      let finish (q : Array U64 14#usize) (carry1 : U64) :
          Result (ControlFlow (Array U64 14#usize × Usize × U64) (Array U64 14#usize)) :=
        Std.bind (k + 1#usize) (fun slot =>
          Std.bind (Array.index_usize q slot) (fun l =>
            Std.bind (word >>> 64#i32) (fun hi =>
              Std.bind (arithmetic.adc l (UScalar.cast .U64 hi) carry1) (fun (lin, nextCarry) =>
                Std.bind (k + 1#usize) (fun nextSlot =>
                  Std.bind (Array.update q nextSlot lin) (fun out =>
                    Std.bind (i + 1#usize) (fun next => ok (cont (out, next, nextCarry)))))))))
      change Std.bind (arithmetic.adc p[k.val]! wordLo carry) (fun (lin, nextCarry) =>
        Std.bind (Array.update p k lin) (fun q => finish q nextCarry)) = _
      rw [ec, bind_ok]
      change Std.bind (Array.update p k lo) (fun q => finish q c) = _
      rw [update_ok p k lo hk, bind_ok]
      change finish p' c = _
      dsimp only [finish]
      rw [ek', bind_ok, index_ok p' k' hk', bind_ok, es, bind_ok, ec', bind_ok]
      change Std.bind (ok k') (fun slot =>
        Std.bind (Array.update p' slot hiWord) (fun out =>
          Std.bind (i + 1#usize) (fun next => ok (cont (out, next, c'))))) = _
      rw [bind_ok]
      change Std.bind (Array.update p' k' hiWord) (fun q =>
        Std.bind (i + 1#usize) (fun next => ok (cont (q, next, c')))) = _
      rw [update_ok p' k' hiWord hk', bind_ok, ej, bind_ok]
    · have wr := WideArithmetic.value_set p k lo hk
      have wr' := WideArithmetic.value_set p' k' hiWord hk'
      change limbsValue p' + B ^ k.val * p[k.val]!.val =
        limbsValue p + B ^ k.val * lo.val at wr
      change limbsValue (p'.set k' hiWord) + B ^ k'.val * p'[k'.val]!.val =
        limbsValue p' + B ^ k'.val * hiWord.val at wr'
      have carryStep := congrArg (fun x : Nat => B ^ k.val * x) hc
      have carryStep' := congrArg (fun x : Nat => B ^ k'.val * x) hc'
      change B ^ k.val * (lo.val + B * c.val) =
        B ^ k.val * (p[k.val]!.val + wordLo.val + carry.val) at carryStep
      change B ^ k'.val * (hiWord.val + B * c'.val) =
        B ^ k'.val * (p'[k'.val]!.val + wordHi.val + c.val) at carryStep'
      have diagonal : wordLo.val + B * wordHi.val = a[i.val]!.val ^ 2 :=
        (split_u128_mass word).trans (square_word_value _)
      have diagonalMass := congrArg (fun x : Nat => B ^ k.val * x) diagonal
      have weight : B ^ k.val * a[i.val]!.val ^ 2 = squareWeight a i.val ^ 2 := by
        rw [nk, squareWeight, mul_pow, ← pow_mul, Nat.mul_comm 2]
      change B ^ k.val * (wordLo.val + B * wordHi.val) =
        B ^ k.val * a[i.val]!.val ^ 2 at diagonalMass
      simp only [Nat.mul_add] at carryStep carryStep'
      rw [← Nat.mul_assoc (B ^ k.val) B c.val, ← pow_succ, nk] at carryStep
      rw [← Nat.mul_assoc (B ^ k'.val) B c'.val, ← pow_succ, nk'] at carryStep'
      rw [weight] at diagonalMass
      simp only [Nat.mul_add] at diagonalMass
      rw [← Nat.mul_assoc (B ^ k.val) B wordHi.val, ← pow_succ, nk] at diagonalMass
      rw [nk] at wr
      rw [nk'] at wr'
      have diagStep : squareDiagonal (squareWeight a) j.val =
          squareDiagonal (squareWeight a) i.val + squareWeight a i.val ^ 2 := by
        rw [nj, squareDiagonal]
      rw [diagStep, nj, Nat.mul_add, Nat.mul_one,
        show 2 * i.val + 2 = (2 * i.val + 1) + 1 by omega] at mass
      omega
  · have e : i.val = 7 := by omega
    refine ⟨p, carry, ?_, by rw [e, show 2 * 7 = 14 by decide]⟩
    unfold arithmetic.square_loop2
    apply loop_last
    simp only [arithmetic.square_loop2.body, show ¬i < 7#usize from h, ite_false]
termination_by 7 - i.val
decreasing_by change 7 - (i.val + 1) < 7 - i.val; omega

theorem arithmetic_square_spec (a : FieldElement) :
    ∃ r, arithmetic.square a = ok r ∧ limbsValue r = limbsValue a ^ 2 := by
  let empty := Array.repeat 14#usize 0#u64
  have emptyMass : limbsValue empty = 0 := limbPrefix_repeat_zero 14 (by decide)
  obtain ⟨cross, ex, hx⟩ := square_cross_loop a empty 0#usize (by decide) emptyMass
    (fun j _ hj => read_repeat _ j hj)
  obtain ⟨doubled, carry, ed, hd⟩ :=
    square_double_loop cross cross 0#usize 0#u64 (by decide)
      (by change limbsValue cross + B ^ 0 * 0 = limbsValue cross + 0; simp)
      (fun _ _ => rfl)
  have hsq : limbsValue a ^ 2 < B ^ 14 := by
    have hp : limbsValue a < B ^ 7 := limbsValue_bound a
    have he := Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)
    rw [← pow_mul] at he
    exact he
  have crossBound : 2 * limbsValue cross < B ^ 14 := by
    rw [hx]
    have h := square_mass a
    omega
  have carryZero : carry = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change carry.val = 0
    by_contra hz
    have h := Nat.mul_le_mul_left (B ^ 14) (show 1 ≤ carry.val by omega)
    rw [Nat.mul_one] at h
    omega
  obtain ⟨r, c, er, hr⟩ := square_diagonal_loop a doubled 0#usize carry (by decide)
  have hresult : limbsValue r + B ^ 14 * c.val = limbsValue a ^ 2 := by
    rw [carryZero] at hr hd
    simp only [show (0#usize : Usize).val = 0 from rfl, show (0#u64 : U64).val = 0 from rfl,
      squareDiagonal, Nat.mul_zero, Nat.add_zero] at hr hd
    rw [hr, hd, hx]
    exact square_mass a
  have hc : c.val = 0 := by
    by_contra hz
    have h := Nat.mul_le_mul_left (B ^ 14) (show 1 ≤ c.val by omega)
    rw [Nat.mul_one] at h
    omega
  refine ⟨r, ?_, by simpa only [hc, Nat.mul_zero, Nat.add_zero] using hresult⟩
  unfold arithmetic.square
  change Std.bind (arithmetic.square_loop0 a empty 0#usize) (fun crossProduct =>
    Std.bind (arithmetic.square_loop1 crossProduct 0#usize 0#u64) (fun (product, c) =>
      arithmetic.square_loop2 a product 0#usize c)) = _
  rw [ex, bind_ok, ed, bind_ok]
  exact er

theorem rust_square_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.square a = ok r ∧ ValidRust r ∧ toField r = toField a ^ 2 := by
  obtain ⟨product, ep, np⟩ := arithmetic_square_spec a
  have htop : product[13]!.val = 0 := by
    apply last_zero_of_wide_bound
    rw [np]
    have hb : limbsValue a < 2^414 := ha.trans (by decide)
    rw [pow_two]
    exact (Nat.mul_le_mul hb.le hb.le).trans_lt (by decide)
  obtain ⟨r, er, hr, nr⟩ := reduce_wide_field product htop
  refine ⟨r, by simp only [FieldElement.square, ep, er, bind_ok], hr, Fin.ext ?_⟩
  rw [toField_val_of_valid r hr, Fin.val_pow, toField_val_of_valid a ha, nr, np]
  rfl

end Liquidus416Core.FieldProofs
