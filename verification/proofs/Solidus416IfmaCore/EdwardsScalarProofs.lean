import Solidus416IfmaCore.EdwardsBatchProofs

/-! Constant-time signed scalar multiplication for individual points and packed lanes. -/

open Aeneas Aeneas.Std Result ControlFlow solidus416_ifma solidus416_ifma.portable
open Solidus416Core.FieldProofs (ValidRust toField index_ok update_ok read_set read_repeat
  next_index sub_ok mul_index loop_next loop_last)
open Solidus416Core.EdwardsCoreProofs (EdwardsGroup pointClass pointClass_eq pointClass_eq_of_eq
  pointClass_add pointClass_double pointClass_neg pointClass_identity pointClass_scalarAction
  readDigits)
open Solidus416Math.Edwards (OnCurve ProjEq scalarAction scalarAction_onCurve
  add_complete double_complete neg_onCurve identity_onCurve)
open Solidus416IfmaCore.EdwardsProofs
open Solidus416IfmaCore.FieldLaneProofs (scalar_one zero_valid)
open Solidus416IfmaCore.FieldCodecProofs (select_limbs sub_limbs)

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

namespace Solidus416IfmaCore.EdwardsScalarProofs

private abbrev Point := edwards.EdwardsPoint

private def pointValue (p : Point) (h : onPoint p) : EdwardsGroup :=
  pointClass (modelPoint p) h.1

private theorem identity_ok :
    validPoint edwards.EdwardsPoint.IDENTITY ∧
    modelPoint edwards.EdwardsPoint.IDENTITY = Solidus416Math.Edwards.identity ∧
    onPoint edwards.EdwardsPoint.IDENTITY := by
  rw [edwards.EdwardsPoint.IDENTITY.eq_def]
  have z : toField field.ZERO = 0 := by
    simpa only [field.ZERO.eq_def, _root_.solidus416.field.FieldElement.ZERO.eq_def] using
      Solidus416Core.FieldProofs.rust_zero_field
  refine ⟨⟨zero_valid,scalar_one.1,scalar_one.1,zero_valid⟩, ?_, ?_⟩
  · simp only [modelPoint, Solidus416Math.Edwards.identity, z, scalar_one.2]
  · refine ⟨?_, by simp only [extendedPoint,z,scalar_one.2,zero_mul,mul_zero]⟩
    change OnCurve ⟨toField field.ZERO,toField field.ONE,toField field.ONE⟩
    rw [z,scalar_one.2]
    exact identity_onCurve

private theorem identity_curve : onPoint edwards.EdwardsPoint.IDENTITY := identity_ok.2.2

private theorem identity_class : pointValue edwards.EdwardsPoint.IDENTITY identity_curve = 0 :=
  (pointClass_eq_of_eq identity_ok.2.1 identity_curve.1 identity_onCurve).trans pointClass_identity

private theorem add_ok (a b : Point) (va : validPoint a) (vb : validPoint b)
    (ha : onPoint a) (hb : onPoint b) :
    ∃ r, edwards.EdwardsPoint.add a b = ok r ∧ validPoint r ∧
      ∃ h : onPoint r, pointValue r h = pointValue a ha + pointValue b hb := by
  obtain ⟨r,er,vr,h,lr⟩ := edwards_add_complete a b va vb ha hb
  exact ⟨r,er,vr,h,((pointClass_eq (hp := h.1) (hq := add_complete ha.1 hb.1)).mpr lr).trans
    (pointClass_add ha.1 hb.1)⟩

private theorem double_ok (a : Point) (va : validPoint a) (ha : onPoint a) :
    ∃ r, edwards.EdwardsPoint.double a = ok r ∧ validPoint r ∧
      ∃ h : onPoint r, pointValue r h = (2 : Nat) • pointValue a ha := by
  obtain ⟨r,er,vr,h,lr⟩ := edwards_double_complete a va ha
  exact ⟨r,er,vr,h,(pointClass_eq_of_eq lr h.1 _).trans (pointClass_double ha.1)⟩

private theorem negate_ok (a : Point) (va : validPoint a) (ha : onPoint a) :
    ∃ r, edwards.EdwardsPoint.neg a = ok r ∧ validPoint r ∧
      ∃ h : onPoint r, pointValue r h = -pointValue a ha := by
  obtain ⟨x,ex,vx,lx⟩ := sub_limbs field.ZERO a.x zero_valid va.1
  obtain ⟨t,et,vt,lt⟩ := sub_limbs field.ZERO a.t zero_valid va.2.2.2
  let r := { a with x := x, t := t }
  have z : toField field.ZERO = 0 := by
    simpa only [field.ZERO.eq_def, _root_.solidus416.field.FieldElement.ZERO.eq_def] using
      Solidus416Core.FieldProofs.rust_zero_field
  have lr : modelPoint r = Solidus416Math.Edwards.neg (modelPoint a) := by
    simp only [r, modelPoint, Solidus416Math.Edwards.neg, lx, z,
      Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommMonoid.zero_add]
  have h : onPoint r := by
    have hCurve : OnCurve (modelPoint r) := lr.symm ▸ neg_onCurve ha.1
    refine ⟨hCurve, ?_⟩
    have consistent := ha.2
    change toField a.x * toField a.y = toField a.z * toField a.t at consistent
    simp only [extendedPoint,r,lx,lt,z]
    clear * - consistent
    grobner
  exact ⟨r,by simp only [edwards.EdwardsPoint.neg, ex, et, bind_ok, r],⟨vx,va.2.1,va.2.2.1,vt⟩,h,
    (pointClass_eq_of_eq lr h.1 _).trans (pointClass_neg ha.1)⟩

private theorem select_ok (a b : Point) (va : validPoint a) (vb : validPoint b)
    (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    edwards.EdwardsPoint.select a b c = ok (if c = 0#u8 then a else b) := by
  obtain ⟨x,ex,_,zx,ox⟩ := select_limbs a.x b.x c va.1 vb.1
  obtain ⟨y,ey,_,zy,oy⟩ := select_limbs a.y b.y c va.2.1 vb.2.1
  obtain ⟨z,ez,_,zz,oz⟩ := select_limbs a.z b.z c va.2.2.1 vb.2.2.1
  obtain ⟨t,et,_,zt,ot⟩ := select_limbs a.t b.t c va.2.2.2 vb.2.2.2
  simp only [edwards.EdwardsPoint.select, ex, ey, ez, et, bind_ok]
  rcases hc with h | h
  · simp only [zx h, zy h, zz h, zt h, h, ite_true]
  · simp only [ox h, oy h, oz h, ot h, h, ite_eq_right (by decide : (1#u8 : U8) ≠ 0#u8)]

private theorem nibble_read (bytes : Array U8 52#usize) (w : Usize) (hw : w.val < 104) :
    ∃ b,
      (do let i ← w >>> 1#i32
          let v ← Array.index_usize bytes i
          let shift ← (w &&& 1#usize) <<< 2#i32
          v >>> shift) = ok b ∧
      b.val = bytes.val[w.val / 2]!.val / 2^(4*(w.val%2)) := by
  obtain ⟨i, ei, ni, _⟩ := Solidus416Core.ScalarProofs.spec_exists
    (Usize.ShiftRight_IScalar_spec w 1#i32 (by decide) (by
      have h := System.Platform.le_numBits
      change 1 < (System.Platform.numBits : Int)
      omega))
  have iv : i.val = w.val/2 := ni.trans (Nat.shiftRight_eq_div_pow ..)
  have ib : i.val < 52 := by omega
  let k := w &&& 1#usize
  have kv : k.val = w.val % 2 := Nat.and_one_is_mod _
  obtain ⟨s, es, ns, _⟩ := Solidus416Core.ScalarProofs.spec_exists
    (Usize.ShiftLeft_IScalar_spec k 2#i32 (by decide) (by
      have h := System.Platform.le_numBits
      change 2 < (System.Platform.numBits : Int)
      omega))
  have sv : s.val = 4*(w.val%2) := by
    rw [ns, Nat.shiftLeft_eq, kv]
    have small : w.val % 2 * 4 < Usize.size := by
      have size : 4 < Usize.size := by
        rw [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
        exact (show 4 < 2^32 by decide).trans_le
          (Nat.pow_le_pow_right (by decide) System.Platform.le_numBits)
      have e : w.val % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    change (w.val%2 * 4) % Usize.size = _
    rw [Nat.mod_eq_of_lt small, Nat.mul_comm]
  obtain ⟨b, eb, nb, _⟩ := Solidus416Core.ScalarProofs.spec_exists (U8.ShiftRight_spec bytes[i.val]! s (by omega))
  refine ⟨b, ?_, ?_⟩
  · simp only [ei, index_ok bytes i ib, ← show k = w &&& 1#usize from rfl, es, eb, bind_ok]
  · simp only [nb, Nat.shiftRight_eq_div_pow, sv, iv, Array.getElem!_Nat_eq]

private theorem readDigits_bound (base : Nat) (digit : Nat → Nat) (h : ∀ i, digit i < base)
    (n : Nat) : readDigits base digit n < base^n := by
  induction n with
  | zero => simp [readDigits]
  | succ n ih =>
    rw [readDigits, pow_succ]
    have hh := Nat.mul_le_mul_left (base^n) (Nat.succ_le_of_lt (h n))
    rw [Nat.mul_succ] at hh
    omega

private theorem readDigits_split (base : Nat) (f : Nat → Nat) (m k : Nat) :
    readDigits base f (m+k) =
      readDigits base f m + base^m * readDigits base (fun i => f (m+i)) k := by
  induction k with
  | zero => simp [readDigits]
  | succ k ih =>
    change readDigits base f (m+k) + base^(m+k)*f (m+k) =
      readDigits base f m + base^m*(readDigits base (fun i => f (m+i)) k + base^k*f (m+k))
    rw [ih, pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem nibble_value (bytes : Array U8 52#usize) (w : Nat) (hw : w < 104) :
    bytes.val[w/2]!.val / 2^(4*(w%2)) % 16 =
      Solidus416Core.ScalarCompleteProofs.bytesToNat bytes / 16^w % 16 := by
  let f := fun i : Nat => bytes.val[i]!.val
  have bridge (k : Nat) : Solidus416Core.ScalarCompleteProofs.digits 256 f k = readDigits 256 f k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Solidus416Core.ScalarCompleteProofs.digits, readDigits, ih]
  change f (w/2) / 2^(4*(w%2)) % 16 = Solidus416Core.ScalarCompleteProofs.digits 256 f 52 / 16^w % 16
  rw [bridge]
  let j := w/2
  let k := w%2
  change f j / 2^(4*k) % 16 = readDigits 256 f 52 / 16^w % 16
  have hj : j < 52 := by dsimp [j]; omega
  have hk : k < 2 := Nat.mod_lt _ (by decide)
  have eq : w = 2*j+k := by dsimp [j, k]; omega
  have div : readDigits 256 f 52 / 256^j = readDigits 256 (fun i => f (j+i)) (52-j) := by
    conv_lhs => rw [show 52 = j + (52-j) by omega, readDigits_split]
    have hlow : readDigits 256 f j < 256^j :=
      readDigits_bound 256 f (fun i => bytes.val[i]!.bv.isLt) j
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have power : (16 : Nat)^w = 256^j * 16^k := by
    simp only [eq, pow_add, pow_mul, show (16 : Nat)^2 = 256 by decide]
  rw [power, ← Nat.div_div_eq_div_mul, div]
  rw [show 52-j = 1+(51-j) by omega, readDigits_split]
  simp only [readDigits, pow_zero, pow_one, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  have casesK : k = 0 ∨ k = 1 := by omega
  rcases casesK with h | h
  · simp only [h, pow_zero, Nat.mul_zero, Nat.div_one]
    rw [show (256 : Nat) = 16*16 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · simp only [h, pow_one, Nat.mul_one, Nat.reducePow]
    rw [show (256 : Nat) = 16*16 by decide, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]

private theorem nibble_low (b : U8) : (b &&& 15#u8).val = b.val % 16 :=
  Nat.and_two_pow_sub_one_eq_mod b.val 4

private theorem nibble_parity (b : U8) : (b &&& 1#u8).val = (b.val % 16) % 2 := by
  exact (Nat.and_one_is_mod b.val).trans (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)).symm

private def encodedRadixDigit (b : U8) (s : U8) : U8 :=
  core.num.U8.wrapping_sub (b ||| 1#u8) (UScalar.mk ((s ^^^ 1#u8).bv <<< (4 : Nat)))

private def signedRadixDigit (x : Nat) (s : Nat) : Int := (x : Int) + (1 - (x%2 : Nat) : Int) - 16*(1 - (s : Int))

private def digitSign (d : U8) : U8 := UScalar.mk (d.bv >>> (7 : Nat))
private def digitMagnitude (d : U8) : U8 :=
  core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 (digitSign d)) (digitSign d)

private theorem signed_radix8 (b s : U8) (hb : b.val < 16) (hs : s.val < 2) :
    (s ^^^ 1#u8) <<< 4#u32 = ok (UScalar.mk ((s ^^^ 1#u8).bv <<< (4 : Nat))) ∧
    (encodedRadixDigit b s >>> 7#i32) = ok (digitSign (encodedRadixDigit b s)) ∧
    (encodedRadixDigit b 1#u8 = b ||| 1#u8) ∧
    let d := encodedRadixDigit b s
    let m := digitMagnitude d
    let c := digitSign d
    m.val < 16 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
      (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = signedRadixDigit b.val s.val := by
  refine ⟨rfl, rfl, ?_⟩
  let nibble (i : Fin 16) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 16 < 256))
  let bit (i : Fin 2) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 2 < 256))
  have certificate : ∀ (i : Fin 16) (j : Fin 2),
      let b := nibble i
      let s := bit j
      (encodedRadixDigit b 1#u8 = b ||| 1#u8) ∧
      let d := encodedRadixDigit b s
      let m := digitMagnitude d
      let c := digitSign d
      m.val < 16 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
        (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = signedRadixDigit b.val s.val := by
    decide +kernel
  have be : nibble ⟨b.val,hb⟩ = b := UScalar.eq_of_val_eq rfl
  have se : bit ⟨s.val,hs⟩ = s := UScalar.eq_of_val_eq rfl
  simpa only [be, se] using certificate ⟨b.val,hb⟩ ⟨s.val,hs⟩


private def radixPrefix (n w : Nat) : Int :=
  if w < 104 then (n/16^w : Nat) + (1 - (n/16^w%2 : Nat) : Int) else 0

private theorem radix_prefix_step (n w : Nat) (hn : n < 16^104) (hw : w < 104) :
    radixPrefix n w = 16 * radixPrefix n (w+1) +
      signedRadixDigit (n / 16^w % 16) (if w = 103 then 1 else n / 16^(w+1) % 2) := by
  have more : n / 16^(w+1) = n / 16^w / 16 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have mass := Nat.mod_add_div (n / 16^w) 16
  have parity : n / 16^w % 16 % 2 = n / 16^w % 2 := Nat.mod_mod_of_dvd _ (by decide)
  by_cases last : w = 103
  · subst w
    have hi : n / 16^104 = 0 := Nat.div_eq_of_lt hn
    simp only [radixPrefix, show 103 < 104 by decide, show ¬ 103+1 < 104 by decide, ite_true,
      ite_false, signedRadixDigit, parity]
    change n / 16^(103+1) = 0 at hi
    rw [more] at hi
    omega
  · simp only [radixPrefix, hw, show w+1 < 104 by omega, ite_true, last, ite_false,
      signedRadixDigit, parity, more]
    omega


private abbrev byteInteger (b : Array U8 52#usize) : Nat := Solidus416Core.ScalarCompleteProofs.bytesToNat b

private theorem nibble_at (bytes : Array U8 52#usize) (i : Usize) (hi : i.val < 104) :
    ∃ b, edwards.nibble_at bytes i = ok b ∧ b.val = byteInteger bytes / 16^i.val % 16 ∧ b.val < 16 := by
  obtain ⟨x,ex,lx⟩ := nibble_read bytes i hi
  refine ⟨x &&& 15#u8, ?_, ?_, ?_⟩
  · unfold edwards.nibble_at
    have e := congrArg (fun r => Std.bind r (fun x => ok (x &&& 15#u8))) ex
    simpa only [Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, lift] using e
  · rw [nibble_low, lx, nibble_value bytes i.val hi]
  · rw [nibble_low]
    exact Nat.mod_lt _ (by decide)

private theorem signed_digit (b c : U8) (hb : b.val < 16) (hc : c.val < 2) :
    ∃ (idx sign low : U8), edwards.signed_digit 4#u32 b c = ok ((idx,sign),low) ∧
      idx.val < 8 ∧ low.val = b.val % 2 ∧ (sign = 0#u8 ∨ sign = 1#u8) ∧
      (if sign = 0#u8 then (2*idx.val+1 : Int) else -(2*idx.val+1 : Int)) =
        signedRadixDigit b.val c.val := by
  let d := encodedRadixDigit b c
  let m := digitMagnitude d
  let sign := digitSign d
  obtain ⟨es, eSign, _, hm, odd, bit, hd⟩ := signed_radix8 b c hb hc
  obtain ⟨i,ei,li,_⟩ := Solidus416Core.ScalarProofs.spec_exists
    (U8.ShiftRight_IScalar_spec m 1#i32 (by decide) (by decide))
  change m.val < 16 at hm
  change m.val % 2 = 1 at odd
  have vi : i.val = m.val/2 := li.trans (Nat.shiftRight_eq_div_pow ..)
  have eq : 2*i.val+1 = m.val := by omega
  refine ⟨i,sign,b &&& 1#u8,?_,by omega,Nat.and_one_is_mod _,bit,?_⟩
  · unfold edwards.signed_digit
    simp only [lift, es, bind_ok]
    change (do
      let s ← d >>> 7#i32
      let j ← (core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 s) s) >>> 1#i32
      ok ((j,s), b &&& 1#u8)) = _
    change d >>> 7#i32 = ok sign at eSign
    simp only [eSign, Aeneas.Std.bind_tc_eq, bind_ok]
    change Std.bind (m >>> 1#i32) _ = _
    rw [ei, bind_ok]
  · have em : (2*i.val+1 : Int) = (m.val : Int) := by exact_mod_cast eq
    rw [em]
    exact hd



private abbrev OddTable := Array Point 16#usize

private def oddValid (odd : OddTable) (n : Nat) (g : EdwardsGroup) : Prop :=
  ∀ i < n, validPoint odd[i]! ∧ ∃ h : onPoint odd[i]!,
    pointValue odd[i]! h = (2*i+1) • g

private theorem odd_loop (step : Point) (vs : validPoint step) (hs : onPoint step)
    (g : EdwardsGroup) (ls : pointValue step hs = (2 : Nat) • g)
    (odd : OddTable) (i : Usize) (hpos : 0 < i.val) (hi : i.val ≤ 16) (ho : oddValid odd i.val g) :
    ∃ out, edwards.EdwardsPoint.odd_multiples_loop step odd i = ok out ∧ oddValid out 16 g := by
  by_cases more : i.val < 16
  · let prev := Usize.ofNatCore (i.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hv : prev.val = i.val-1 := rfl
    have ep : i - 1#usize = ok prev := sub_ok _ _ (by change 1 ≤ i.val; omega)
    obtain ⟨vp,hp,lp⟩ := ho prev.val (by omega)
    obtain ⟨a,ea,va,ha,la⟩ := add_ok odd[prev.val]! step vp vs hp hs
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have ej : i + 1#usize = ok j := next_index _ _ _
    have jv : j.val = i.val+1 := rfl
    have inv : oddValid (odd.set i a) j.val g := by
      intro k hk
      by_cases hit : i.val = k
      · rw [read_set odd i a k hit (show k < 16 by omega)]
        refine ⟨va,ha,?_⟩
        rw [la, lp, ls, ← add_nsmul]
        congr 1
        omega
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ hit]
        exact ho k (by omega)
    obtain ⟨out,er,hr⟩ := odd_loop step vs hs g ls (odd.set i a) j (by omega) (by omega) inv
    refine ⟨out, ?_,hr⟩
    unfold edwards.EdwardsPoint.odd_multiples_loop at er ⊢
    apply loop_next _ er
    simp only [edwards.EdwardsPoint.odd_multiples_loop.body, show i < 16#usize from more, ite_true,
      ep, index_ok odd prev (show prev.val < 16 by omega), ea, update_ok odd i a more, ej, bind_ok]
  · have h : i = 16#usize := UScalar.eq_of_val_eq (show i.val = 16 by omega)
    subst i
    refine ⟨odd, ?_, ho⟩
    unfold edwards.EdwardsPoint.odd_multiples_loop
    apply loop_last
    simp only [edwards.EdwardsPoint.odd_multiples_loop.body, show ¬ (16#usize : Usize) < 16#usize by decide,
      ite_false]
termination_by 16-i.val
decreasing_by change 16-(i.val+1) < 16-i.val; omega

private theorem scalar_doubles (a : Point) (va : validPoint a) (ha : onPoint a)
    (i : I32) (hlo : 0 ≤ i.val) (hi : i.val ≤ 5) :
    ∃ r, edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop0 a i = ok r ∧ validPoint r ∧
      ∃ hr : onPoint r, pointValue r hr = (2^((5-i.val).toNat) : Int) • pointValue a ha := by
  by_cases more : i.val < 5
  · obtain ⟨d,ed,vd,hd,ld⟩ := double_ok a va ha
    obtain ⟨j, ej, jv⟩ := Solidus416Core.ScalarProofs.spec_exists
      (IScalar.add_spec (x := i) (y := 1#i32)
        (by rw [IScalar.min_IScalarTy_I32_eq,I32.min_eq]; change -2147483648 ≤ i.val + 1; omega)
        (by rw [IScalar.max_IScalarTy_I32_eq,I32.max_eq]; change i.val + 1 ≤ 2147483647; omega))
    change j.val = i.val + 1 at jv
    obtain ⟨r,er,vr,hr,lr⟩ := scalar_doubles d vd hd j (by omega) (by omega)
    refine ⟨r, ?_, vr, hr, ?_⟩
    · unfold edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop0 at er ⊢
      apply loop_next _ er
      simp only [edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop0.body, show i < 5#i32 from more,
        ite_true, ed, ej, bind_ok]
    · rw [lr, ld, ← natCast_zsmul, smul_smul]
      congr 1
      rw [show (5-i.val).toNat = (5-j.val).toNat+1 by omega, pow_succ]
      rfl
  · refine ⟨a, ?_, va, ha, ?_⟩
    · unfold edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop0
      apply loop_last
      simp only [edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop0.body, show ¬ i < 5#i32 from more, ite_false]
    · rw [show (5-i.val).toNat = 0 by omega, pow_zero, one_zsmul]
termination_by (5-i.val).toNat
decreasing_by omega

private theorem odd_select (odd : OddTable) (g : EdwardsGroup) (ho : oddValid odd 16 g)
    (idx : U8) (hb : idx.val < 16) (i : Usize) (hi : i.val ≤ 16) (acc : Point) (va : validPoint acc)
    (seen : idx.val < i.val → acc = odd[idx.val]!) :
    edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1 odd idx acc i = ok odd[idx.val]! := by
  by_cases more : i.val < 16
  · let byte := UScalar.cast .U8 i
    have bv : byte.val = i.val := by
      rw [show byte = UScalar.cast .U8 i from rfl, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change i.val < 256; omega)
    let c := if idx = byte then 1#u8 else 0#u8
    let r := if c = 0#u8 then acc else odd[i.val]!
    have hc : c = 0#u8 ∨ c = 1#u8 := by unfold c; split <;> simp
    have er : edwards.EdwardsPoint.select acc odd[i.val]! c = ok r :=
      select_ok acc _ va (ho _ more).1 c hc
    have vr : validPoint r := by unfold r; split; exact va; exact (ho _ more).1
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have ej : i + 1#usize = ok j := next_index _ _ _
    have sj : idx.val < j.val → r = odd[idx.val]! := by
      intro hk
      change idx.val < i.val+1 at hk
      by_cases eq : idx = byte
      · have he := (congrArg UScalar.val eq).trans bv
        simp only [r,c,eq,ite_true,ite_eq_right (by decide : (1#u8 : U8) ≠ 0#u8),bv]
      · have hne : idx.val ≠ i.val := fun h => eq (UScalar.eq_of_val_eq (h.trans bv.symm))
        simp only [r,c,ite_eq_right eq,ite_true,seen (by omega)]
    have tail := odd_select odd g ho idx hb j (by change i.val+1 ≤ 16; omega) r vr sj
    unfold edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1 at tail ⊢
    apply loop_next _ tail
    simp only [edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1.body, show i < 16#usize from more, ite_true,
      index_ok odd i more, lift, solidus416_ifma.U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq,
      show (if idx = UScalar.cast .U8 i then 1#u8 else 0#u8) = c from rfl, er, ej, bind_ok]
  · have h : i = 16#usize := UScalar.eq_of_val_eq (show i.val = 16 by omega)
    have e : acc = odd[idx.val]! := seen (by omega)
    subst i acc
    unfold edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1
    apply loop_last
    simp only [edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1.body,
      show ¬ (16#usize : Usize) < 16#usize by decide, ite_false]
termination_by 16-i.val
decreasing_by change 16-(i.val+1) < 16-i.val; omega

private theorem signed_multiple (odd : OddTable) (g : EdwardsGroup) (ho : oddValid odd 16 g)
    (idx sign : U8) (hi : idx.val < 16) (hs : sign = 0#u8 ∨ sign = 1#u8) :
    ∃ r neg, edwards.EdwardsPoint.neg odd[idx.val]! = ok neg ∧
      edwards.EdwardsPoint.select odd[idx.val]! neg sign = ok r ∧ validPoint r ∧
      ∃ h : onPoint r, pointValue r h =
        (if sign = 0#u8 then (2*idx.val+1 : Int) else -(2*idx.val+1 : Int)) • g := by
  obtain ⟨vq,hq,lq⟩ := ho _ hi
  obtain ⟨n,en,vn,hn,ln⟩ := negate_ok odd[idx.val]! vq hq
  have es := select_ok odd[idx.val]! n vq vn sign hs
  rcases hs with h | h
  · refine ⟨_,n,en,by simpa only [h,ite_true] using es,vq,hq,?_⟩
    simp only [h,ite_true]
    exact lq.trans (by rw [← natCast_zsmul]; rfl)
  · refine ⟨n,n,en,by simpa only [h,ite_eq_right (by decide : (1#u8 : U8) ≠ 0#u8)] using es,vn,hn,?_⟩
    rw [ln,lq]
    simp only [h,ite_eq_right (by decide : (1#u8 : U8) ≠ 0#u8), neg_zsmul]
    rw [← natCast_zsmul]
    rfl

private theorem five_bit_window (bytes : Array U8 52#usize) (w : Usize) (hw : w.val < 83) :
    ∃ u, edwards.five_bit_window bytes w = ok u ∧
      u.val = byteInteger bytes / 32^w.val % 32 ∧ u.val < 32 := by
  obtain ⟨bit, ebit, nb⟩ := Solidus416Core.ScalarProofs.spec_exists
    (Usize.mul_spec (x := w) (y := 5#usize) (by
      change w.val*5 ≤ Usize.max
      have bound : 416 ≤ Usize.max := by scalar_tac
      omega))
  have bitv : bit.val = 5*w.val := (show bit.val = w.val*5 from nb).trans (Nat.mul_comm _ _)
  obtain ⟨i, ei, ni, _⟩ := Solidus416Core.ScalarProofs.spec_exists
    (Usize.ShiftRight_IScalar_spec bit 3#i32 (by decide) (by
      have h := System.Platform.le_numBits
      change 3 < (System.Platform.numBits : Int)
      omega))
  have iv : i.val = bit.val/8 := ni.trans (Nat.shiftRight_eq_div_pow ..)
  let j := core.cmp.impls.OrdUsize.min i 50#usize
  have jv : j.val = min (bit.val/8) 50 := by
    simpa only [j, iv, show (50#usize).val = 50 from rfl] using core.cmp.impls.OrdUsize.min_val i 50#usize
  have jb : j.val ≤ 50 := by rw [jv]; exact min_le_right _ _
  let k := Usize.ofNat (j.val+1) (by change _ ≤ 4294967295; omega)
  have kv : k.val = j.val+1 := rfl
  have ek : j + 1#usize = ok k := next_index _ _ _
  let off := Usize.ofNat (8*j.val) (by change _ ≤ 4294967295; omega)
  have ov : off.val = 8*j.val := rfl
  have eo : 8#usize * j = ok off := mul_index _ _ _
  have ol : 8*j.val ≤ bit.val := by
    rw [jv]
    have h := Nat.min_le_left (bit.val/8) 50
    omega
  let shift := Usize.ofNatCore (bit.val-off.val) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
  have sv : shift.val = bit.val-8*j.val := rfl
  have es : bit - off = ok shift := sub_ok _ _ ol
  have fits : shift.val + 5 ≤ 16 := by
    rw [sv,jv]
    by_cases b : bit.val/8 ≤ 50
    · rw [min_eq_left b]; omega
    · rw [min_eq_right (by omega)]; omega
  let lo := core.convert.num.FromU16U8.from bytes[j.val]!
  let hi := core.convert.num.FromU16U8.from bytes[k.val]!
  obtain ⟨hi', eh, nh, _⟩ := Solidus416Core.ScalarProofs.spec_exists
    (U16.ShiftLeft_IScalar_spec hi 8#i32 (by decide) (by decide))
  have hiVal : hi'.val = bytes[k.val]!.val <<< 8 := by
    rw [nh, show hi.val = bytes[k.val]!.val from core.convert.num.FromU16U8.from_val_eq _]
    change (bytes[k.val]!.val <<< 8) % U16.size = _
    have b : bytes[k.val]!.val < 256 := bytes[k.val]!.bv.isLt
    rw [Nat.shiftLeft_eq, show U16.size = 65536 by simp [U16.size,U16.numBits]]
    exact Nat.mod_eq_of_lt (by omega)
  let word := lo ||| hi'
  obtain ⟨u, eu, nu, _⟩ := Solidus416Core.ScalarProofs.spec_exists (U16.ShiftRight_spec word shift (by omega))
  have result : u.val % 32 = byteInteger bytes / 2^bit.val % 32 := by
    rw [nu]
    apply Nat.eq_of_testBit_eq
    intro t
    change ((word.val >>> shift.val) % 2^5).testBit t = (byteInteger bytes / 2^bit.val % 2^5).testBit t
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases ht : t < 5
    · simp only [ht, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_shiftRight]
      rw [Solidus416Core.EdwardsCoreProofs.byte_testBit bytes (t+bit.val) (by omega)]
      change (lo.val ||| hi'.val).testBit (shift.val+t) = _
      rw [Nat.testBit_or, hiVal, Nat.testBit_shiftLeft, core.convert.num.FromU16U8.from_val_eq]
      by_cases h : shift.val+t < 8
      · have nq : (t+bit.val)/8 = j.val := by omega
        have nr : (t+bit.val)%8 = shift.val+t := by omega
        rw [nq,nr]
        simp only [show ¬ 8 ≤ shift.val+t by omega, decide_false, Bool.false_and, Bool.or_false]
      · have nq : (t+bit.val)/8 = k.val := by omega
        have nr : (t+bit.val)%8 = shift.val+t-8 := by omega
        have z := Nat.testBit_lt_two_pow (bytes[j.val]!.bv.isLt.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 8 ≤ shift.val+t)))
        change bytes[j.val]!.val.testBit (shift.val+t) = false at z
        rw [nq,nr,z]
        simp only [show 8 ≤ shift.val+t by omega, decide_true, Bool.true_and, Bool.false_or]
    · simp [ht]
  let out := UScalar.cast .U8 (u &&& 31#u16)
  have outv : out.val = u.val % 32 := by
    rw [show out = _ from rfl, UScalar.cast_val_eq]
    change ((u.val &&& 31) % 256) = _
    rw [Nat.and_two_pow_sub_one_eq_mod u.val 5]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 32)).trans (by decide))
  refine ⟨out, ?_, ?_, by rw [outv]; exact Nat.mod_lt _ (by decide)⟩
  · simp only [edwards.five_bit_window, ebit, ei, lift, bind_ok]
    change (do
      let a ← Array.index_usize bytes j
      let k' ← j + 1#usize
      let b ← Array.index_usize bytes k'
      let h ← core.convert.num.FromU16U8.from b <<< 8#i32
      let off' ← 8#usize * j
      let sh ← bit - off'
      let u ← (core.convert.num.FromU16U8.from a ||| h) >>> sh
      ok (UScalar.cast .U8 (u &&& 31#u16))) = _
    rw [index_ok bytes j (by change j.val < 52; omega), bind_tc_ok, ek, bind_tc_ok,
      index_ok bytes k (by change k.val < 52; omega), bind_tc_ok]
    change (do
      let h ← hi <<< 8#i32
      let off' ← 8#usize * j
      let sh ← bit - off'
      let u ← (lo ||| h) >>> sh
      ok (UScalar.cast .U8 (u &&& 31#u16))) = _
    rw [eh, bind_tc_ok, eo, bind_tc_ok, es, bind_tc_ok]
    change (do let u ← word >>> shift; ok (UScalar.cast .U8 (u &&& 31#u16))) = _
    rw [eu, bind_tc_ok]
  · rw [outv, result, bitv, pow_mul]
    rfl

private def encodedRadix32 (b c : U8) : U8 :=
  core.num.U8.wrapping_sub (b ||| 1#u8) (UScalar.mk ((c ^^^ 1#u8).bv <<< (5 : Nat)))

private abbrev magnitude32 := digitMagnitude
private abbrev sign32 := digitSign

private theorem signed_radix32_bytes (b s : U8) (hb : b.val < 32) (hs : s.val < 2) :
    (s ^^^ 1#u8) <<< 5#u32 = ok (UScalar.mk ((s ^^^ 1#u8).bv <<< (5 : Nat))) ∧
    (encodedRadix32 b s >>> 7#i32) = ok (sign32 (encodedRadix32 b s)) ∧
    (encodedRadix32 b 1#u8 = b ||| 1#u8) ∧
    let d := encodedRadix32 b s
    let m := magnitude32 d
    let c := sign32 d
    m.val < 32 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
      (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = Solidus416Core.EdwardsCoreProofs.signedRadixDigit b.val s.val := by
  refine ⟨rfl, rfl, ?_⟩
  let window (i : Fin 32) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 32 < 256))
  let bit (i : Fin 2) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 2 < 256))
  have certificate : ∀ (i : Fin 32) (j : Fin 2),
      let b := window i
      let s := bit j
      (encodedRadix32 b 1#u8 = b ||| 1#u8) ∧
      let d := encodedRadix32 b s
      let m := magnitude32 d
      let c := sign32 d
      m.val < 32 ∧ m.val % 2 = 1 ∧ (c = 0#u8 ∨ c = 1#u8) ∧
        (if c = 0#u8 then (m.val : Int) else -(m.val : Int)) = Solidus416Core.EdwardsCoreProofs.signedRadixDigit b.val s.val := by
    decide +kernel
  have be : window ⟨b.val,hb⟩ = b := UScalar.eq_of_val_eq rfl
  have se : bit ⟨s.val,hs⟩ = s := UScalar.eq_of_val_eq rfl
  simpa only [be, se] using certificate ⟨b.val,hb⟩ ⟨s.val,hs⟩


private theorem signed_digit32 (b c : U8) (hb : b.val < 32) (hc : c.val < 2) :
    ∃ (idx sign low : U8), edwards.signed_digit 5#u32 b c = ok ((idx,sign),low) ∧
      idx.val < 16 ∧ low.val = b.val % 2 ∧ (sign = 0#u8 ∨ sign = 1#u8) ∧
      (if sign = 0#u8 then (2*idx.val+1 : Int) else -(2*idx.val+1 : Int)) =
        Solidus416Core.EdwardsCoreProofs.signedRadixDigit b.val c.val := by
  let d := encodedRadix32 b c
  let m := magnitude32 d
  let sign := sign32 d
  obtain ⟨es, eSign, _, hm, odd, bit, hd⟩ := signed_radix32_bytes b c hb hc
  obtain ⟨i,ei,li,_⟩ := Solidus416Core.ScalarProofs.spec_exists
    (U8.ShiftRight_IScalar_spec m 1#i32 (by decide) (by decide))
  change m.val < 32 at hm
  change m.val % 2 = 1 at odd
  have vi : i.val = m.val/2 := li.trans (Nat.shiftRight_eq_div_pow ..)
  have eq : 2*i.val+1 = m.val := by omega
  refine ⟨i,sign,b &&& 1#u8,?_,by omega,Nat.and_one_is_mod _,bit,?_⟩
  · unfold edwards.signed_digit
    simp only [lift, es, bind_ok]
    change (do
      let s ← d >>> 7#i32
      let j ← (core.num.U8.wrapping_add (d ^^^ core.num.U8.wrapping_sub 0#u8 s) s) >>> 1#i32
      ok ((j,s), b &&& 1#u8)) = _
    change d >>> 7#i32 = ok sign at eSign
    simp only [eSign, Aeneas.Std.bind_tc_eq, bind_ok]
    change Std.bind (m >>> 1#i32) _ = _
    rw [ei, bind_ok]
  · have em : (2*i.val+1 : Int) = (m.val : Int) := by exact_mod_cast eq
    rw [em]
    exact hd



private def pending32 (m w : Nat) : Nat := if w = 83 then 1 else m / 32^w % 2

private theorem scalar_loop (odd : OddTable) (g : EdwardsGroup) (ho : oddValid odd 16 g)
    (bytes : Array U8 52#usize) (m : Nat) (bm : m < 32^83) (eb : byteInteger bytes = m)
    (w : Usize) (hw : w.val ≤ 83) (a : Point) (va : validPoint a) (ha : onPoint a)
    (c : U8) (lc : c.val = pending32 m w.val)
    (la : pointValue a ha = Solidus416Core.EdwardsCoreProofs.radix32Prefix m w.val • g) :
    ∃ r low, edwards.EdwardsPoint.mul_scalar_bytes_loop0 bytes odd a ⟨c⟩ w = ok (r,⟨low⟩) ∧
      validPoint r ∧ low.val = m%2 ∧ ∃ hr : onPoint r,
        pointValue r hr = Solidus416Core.EdwardsCoreProofs.radix32Prefix m 0 • g := by
  by_cases zero : w = 0#usize
  · subst w
    refine ⟨a,c,?_,va,?_,ha,la⟩
    · unfold edwards.EdwardsPoint.mul_scalar_bytes_loop0
      exact loop_last rfl
    · simpa only [pending32, show (0#usize).val = 0 from rfl, show (0 : Nat) ≠ 83 by decide,
        ite_false,pow_zero,Nat.div_one] using lc
  · have nz : w.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    let j := Usize.ofNatCore (w.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.bv.isLt)
    have jv : j.val = w.val-1 := rfl
    have jw : j.val+1 = w.val := by omega
    have ej : w-1#usize = ok j := sub_ok _ _ (Nat.pos_of_ne_zero nz)
    have jb : j.val < 83 := by omega
    have cb : c.val < 2 := by rw [lc,pending32]; split <;> omega
    obtain ⟨u,eu,lu,bu⟩ := five_bit_window bytes j jb
    obtain ⟨idx,sign,low,ed,bi,ll,bs,ld⟩ := signed_digit32 u c bu cb
    have lowVal : low.val = pending32 m j.val := by
      rw [ll,lu,eb,pending32,ite_eq_right (by omega : j.val ≠ 83),
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 32)]
    have es := odd_select odd g ho idx bi 0#usize (by decide) _ identity_ok.1
      (fun h => (Nat.not_lt_zero _ h).elim)
    have es' : edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop2 odd idx edwards.EdwardsPoint.IDENTITY 0#usize =
        ok odd[idx.val]! := by
      simpa only [edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop2, edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1,
        edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop2.body, edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1.body] using es
    obtain ⟨q,n,en,eq,vq,hq,lq⟩ := signed_multiple odd g ho idx sign bi bs
    obtain ⟨d,dd,vd,hd,dl⟩ : ∃ d,
        (if j = 82#usize then ok a else edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop0 a 0#i32) = ok d ∧
        validPoint d ∧ ∃ hd : onPoint d, pointValue d hd = (32 : Int) • pointValue a ha := by
      by_cases top : j = 82#usize
      · have hw' : w.val = 83 := by have e := congrArg UScalar.val top; change j.val = 82 at e; omega
        refine ⟨a,ite_eq_left top,va,ha,?_⟩
        rw [la, hw', Solidus416Core.EdwardsCoreProofs.radix32Prefix,
          ite_eq_right (by decide : ¬83 < 83), zero_zsmul, smul_zero]
      · obtain ⟨d,dr,vd,hd,dl⟩ := scalar_doubles a va ha 0#i32 (by decide) (by decide)
        exact ⟨d,(ite_eq_right top).trans dr,vd,hd,dl⟩
    obtain ⟨r,er,vr,hr,lr⟩ := add_ok d q vd vq hd hq
    have classR : pointValue r hr = Solidus416Core.EdwardsCoreProofs.radix32Prefix m j.val • g := by
      rw [lr,dl,la,lq,ld,lu,eb,lc,pending32,smul_smul,← add_zsmul,
        Solidus416Core.EdwardsCoreProofs.radix32Prefix_step m j.val bm jb,jw]
      have he : (w.val = 83) ↔ (j.val = 82) := by omega
      simp only [he]
    obtain ⟨out,l,el,vl,lv,hl,lc'⟩ := scalar_loop odd g ho bytes m bm eb j (by omega) r vr hr low lowVal classR
    refine ⟨out,l,?_,vl,lv,hl,lc'⟩
    unfold edwards.EdwardsPoint.mul_scalar_bytes_loop0 at el ⊢
    apply loop_next (y := (r,⟨low⟩,j)) _ el
    simp only [edwards.EdwardsPoint.mul_scalar_bytes_loop0.body, ite_eq_left (bne_iff_ne.mpr zero), ej, bind_ok]
    by_cases top : j = 82#usize
    · have ad : a = d := Result.ok_injective ((ite_eq_left top).symm.trans dd)
      simp only [top, bne_self_eq_false, Bool.false_eq_true, ite_false,
        solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        show edwards.five_bit_window bytes 82#usize = ok u from top ▸ eu, bind_ok]
      change Std.bind (edwards.signed_digit 5#u32 u c) _ = _
      rw [ed, bind_ok]
      change (do
        let q ← edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop2 odd idx edwards.EdwardsPoint.IDENTITY 0#usize
        let n ← edwards.EdwardsPoint.neg q
        let c ← subtle.Choice.Insts.CoreConvertFromU8.from sign
        let q ← edwards.EdwardsPoint.select q n c
        let r ← edwards.EdwardsPoint.add a q
        ok (cont (r,solidus416_ifma.zeroize.Zeroizing.mk low,82#usize))) = _
      simp only [es',en,_root_.subtle.Choice.Insts.CoreConvertFromU8.from,eq,ad,er,bind_tc_ok]
    · have de : edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop0 a 0#i32 = ok d :=
        (ite_eq_right top).symm.trans dd
      simp only [ite_eq_left (bne_iff_ne.mpr top),de,
        solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        eu,bind_ok]
      change Std.bind (edwards.signed_digit 5#u32 u c) _ = _
      rw [ed, bind_ok]
      change (do
        let q ← edwards.EdwardsPoint.mul_scalar_bytes_loop0_loop1 odd idx edwards.EdwardsPoint.IDENTITY 0#usize
        let n ← edwards.EdwardsPoint.neg q
        let c ← subtle.Choice.Insts.CoreConvertFromU8.from sign
        let q ← edwards.EdwardsPoint.select q n c
        let r ← edwards.EdwardsPoint.add d q
        ok (cont (r,solidus416_ifma.zeroize.Zeroizing.mk low,j))) = _
      simp only [es,en,_root_.subtle.Choice.Insts.CoreConvertFromU8.from,eq,er,bind_tc_ok]
termination_by w.val
decreasing_by change w.val-1 < w.val; omega

theorem edwards_mul_scalar (p : edwards.EdwardsPoint) (bytes : Array U8 52#usize)
    (vp : validPoint p) (hp : onPoint p) (hs : byteInteger bytes < Solidus416Math.n) :
    ∃ r, edwards.EdwardsPoint.mul_scalar_bytes p bytes = ok r ∧ validPoint r ∧ onPoint r ∧
      ProjEq (modelPoint r) (scalarAction (byteInteger bytes) (modelPoint p)) := by
  let g := pointValue p hp
  obtain ⟨d,ed,vd,hd,ld⟩ := double_ok p vp hp
  have init : oddValid (Array.repeat 16#usize p) 1 g := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    rw [read_repeat (n := 16#usize) p 0 (by decide)]
    exact ⟨vp,hp,(one_nsmul g).symm⟩
  obtain ⟨odd,eo,ho⟩ := odd_loop d vd hd g ld _ 1#usize (by decide) (by decide) init
  let m := byteInteger bytes
  obtain ⟨a,low,ea,va,llow,ha,la⟩ := scalar_loop odd g ho bytes m (hs.trans (by decide)) rfl
    83#usize (by decide) edwards.EdwardsPoint.IDENTITY identity_ok.1 identity_curve
    1#u8 rfl (by rw [identity_class]; rfl)
  obtain ⟨neg,en,vn,hn,ln⟩ := negate_ok p vp hp
  let c := low ^^^ 1#u8
  have cb : c.val = 1-m%2 := by
    change (low.val ^^^ 1) = _
    rw [llow]
    obtain h | h : m%2 = 0 ∨ m%2 = 1 := by omega
    all_goals rw [h]; decide
  have hc : c = 0#u8 ∨ c = 1#u8 :=
    (show c.val = 0 ∨ c.val = 1 by omega).imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq
  let term := if c = 0#u8 then edwards.EdwardsPoint.IDENTITY else neg
  have et := select_ok edwards.EdwardsPoint.IDENTITY neg identity_ok.1 vn c hc
  have vt : validPoint term := by unfold term; split; exact identity_ok.1; exact vn
  have ht : onPoint term := by unfold term; split; exact identity_curve; exact hn
  have lt : pointValue term ht = -(c.val : Int) • g := by
    rcases hc with h | h
    · have eq : term = edwards.EdwardsPoint.IDENTITY := ite_eq_left h
      have he : pointValue term ht = pointValue edwards.EdwardsPoint.IDENTITY identity_curve :=
        pointClass_eq_of_eq (congrArg modelPoint eq) ht.1 identity_curve.1
      rw [he, identity_class, h]
      exact (zero_zsmul g).symm
    · have eq : term = neg := ite_eq_right (by rw [h]; decide)
      have he : pointValue term ht = pointValue neg hn :=
        pointClass_eq_of_eq (congrArg modelPoint eq) ht.1 hn.1
      rw [he, ln, h]
      change -g = (-1 : Int) • g
      rw [neg_one_zsmul]
  obtain ⟨r,er,vr,hr,lr⟩ := add_ok a term va vt ha ht
  refine ⟨r,?_,vr,hr,?_⟩
  · simp only [edwards.EdwardsPoint.mul_scalar_bytes, edwards.EdwardsPoint.odd_multiples, ed, eo,
      solidus416_ifma.zeroize.Zeroizing.new,ea,bind_ok]
    simp only [solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_ok]
    change (do
      let n ← edwards.EdwardsPoint.neg p
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from c
      let t ← edwards.EdwardsPoint.select edwards.EdwardsPoint.IDENTITY n choice
      edwards.EdwardsPoint.add a t) = _
    simp only [en,_root_.subtle.Choice.Insts.CoreConvertFromU8.from,et,bind_tc_ok]
    exact er
  · apply (pointClass_eq (hp := hr.1) (hq := scalarAction_onCurve m hp.1)).mp
    rw [pointClass_scalarAction]
    change pointValue r hr = m • g
    rw [lr,la,lt,← add_zsmul,← natCast_zsmul]
    congr 1
    simp only [Solidus416Core.EdwardsCoreProofs.radix32Prefix,show 0 < 83 by decide,ite_true,pow_zero,Nat.div_one,cb]
    omega


/-! ### Independent signed windows in the packed Edwards MIR -/

open Solidus416IfmaCore.EdwardsBatchProofs
open Solidus416IfmaCore.EdwardsProofs (valid8 model8)
open Solidus416Core.FieldProofs (array_write_loop_spec)

private abbrev Point8 := edwards.EdwardsPoint8

private abbrev Table8 := Array Point8 8#usize

private def curve8 (p : Point8) : Prop := ∀ l < 8, on8 p l

private instance : Inhabited Point8 := ⟨⟨default,default,default,default⟩⟩

private def oddValid8 (odd : Table8) (n : Nat) (g : Nat → EdwardsGroup) : Prop :=
  ∀ i < n, valid8 odd[i]! ∧ ∀ l < 8, ∃ h : on8 odd[i]! l,
    laneClass odd[i]! l h = (2*i+1) • g l


private theorem odd_loop8 (step : Point8) (vs : valid8 step) (hs : curve8 step)
    (g : Nat → EdwardsGroup) (ls : ∀ l (hl : l < 8), laneClass step l (hs l hl) = (2 : Nat) • g l)
    (odd : Table8) (i : Usize) (hpos : 0 < i.val) (hi : i.val ≤ 8) (ho : oddValid8 odd i.val g) :
    ∃ out, edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop0 step odd i = ok (out,8#usize) ∧ oddValid8 out 8 g := by
  classical
  by_cases more : i.val < 8
  · let prev := Usize.ofNatCore (i.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hv : prev.val = i.val-1 := rfl
    have ep : i - 1#usize = ok prev := sub_ok _ _ (by change 1 ≤ i.val; omega)
    obtain ⟨vp,lp⟩ := ho prev.val (by omega)
    let hp l hl := Classical.choose (lp l hl)
    obtain ⟨a,ea,va,la⟩ := packed_add odd[prev.val]! step vp vs hp hs
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have ej : i + 1#usize = ok j := next_index _ _ _
    have jv : j.val = i.val+1 := rfl
    have inv : oddValid8 (odd.set i a) j.val g := by
      intro k hk
      by_cases hit : i.val = k
      · rw [read_set odd i a k hit (show k < 8 by omega)]
        refine ⟨va,fun l hl => ?_⟩
        obtain ⟨h,eq⟩ := la l hl
        have lp' : laneClass odd[prev.val]! l (hp l hl) = _ := Classical.choose_spec (lp l hl)
        refine ⟨h,?_⟩
        rw [eq,lp',ls l hl,← add_nsmul]
        congr 1
        omega
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ hit]
        exact ho k (by omega)
    obtain ⟨out,er,hr⟩ := odd_loop8 step vs hs g ls (odd.set i a) j (by omega) (by omega) inv
    refine ⟨out,?_,hr⟩
    unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop0 at er ⊢
    apply loop_next _ er
    simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop0.body,show i < 8#usize from more,ite_true,
      ep,index_ok odd prev (show prev.val < 8 by omega),ea,update_ok odd i a more,ej,bind_ok]
  · have h : i = 8#usize := UScalar.eq_of_val_eq (show i.val = 8 by omega)
    subst i
    refine ⟨odd,?_,ho⟩
    unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop0.body,show ¬(8#usize : Usize) < 8#usize by decide,ite_false]
termination_by 8-i.val
decreasing_by change 8-(i.val+1)<8-i.val; omega

private theorem scalar_doubles8 (a : Point8) (va : valid8 a) (ha : curve8 a)
    (i : Usize) (hi : i.val ≤ 4) :
    ∃ r, edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop0 i a = ok r ∧ valid8 r ∧
      ∀ l (hl : l < 8), ∃ h : on8 r l,
        laneClass r l h = (2^(4-i.val) : Int) • laneClass a l (ha l hl) := by
  classical
  by_cases more : i.val < 4
  · obtain ⟨d,ed,vd,ld⟩ := packed_double a va ha
    let hd l hl := Classical.choose (ld l hl)
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have ej : i + 1#usize = ok j := next_index _ _ _
    obtain ⟨r,er,vr,lr⟩ := scalar_doubles8 d vd hd j (by change i.val+1 ≤ 4; omega)
    refine ⟨r,?_,vr,fun l hl => ?_⟩
    · unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop0 at er ⊢
      apply loop_next _ er
      simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop0.body,
        show i < 4#usize from more,ite_true,ed,ej,bind_ok]
    · obtain ⟨h,lh⟩ := lr l hl
      have ld' : laneClass d l (hd l hl) = _ := Classical.choose_spec (ld l hl)
      refine ⟨h,?_⟩
      rw [lh,ld',← natCast_zsmul,smul_smul]
      congr 1
      change (2 : Int)^(4-(i.val+1)) * 2 = 2^(4-i.val)
      rw [show 4-i.val = (4-(i.val+1))+1 by omega,pow_succ]
  · refine ⟨a,?_,va,fun l hl => ⟨ha l hl,by rw [show 4-i.val = 0 by omega,pow_zero,one_zsmul]⟩⟩
    unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop0.body,
      show ¬i < 4#usize from more,ite_false]
termination_by 4-i.val
decreasing_by change 4-(i.val+1)<4-i.val; omega

private theorem odd_select8 (odd : Table8) (g : Nat → EdwardsGroup) (ho : oddValid8 odd 8 g)
    (digits : Array U8 8#usize) (bd : ∀ l < 8, digits[l]!.val < 8)
    (i : Usize) (hi : i.val ≤ 8) (p : Point8) (vp : valid8 p)
    (seen : ∀ l < 8, digits[l]!.val < i.val → extended8 p l = extended8 odd[digits[l]!.val]! l) :
    ∃ r, edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop2 odd i ⟨digits⟩ p = ok (8#usize,r) ∧
      valid8 r ∧ ∀ l < 8, ∃ h : on8 r l, laneClass r l h = (2*digits[l]!.val+1) • g l := by
  by_cases more : i.val < 8
  · let byte := UScalar.cast .U8 i
    have bv : byte.val = i.val := by
      rw [show byte = UScalar.cast .U8 i from rfl,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change i.val < 256; omega)
    obtain ⟨m,em,lm⟩ := digit_mask digits byte (fun l hl => (bd l hl).trans (by decide))
      (by rw [bv]; omega)
    obtain ⟨r,er,vr,lr⟩ := packed_select p odd[i.val]! m (fun l => digits[l]! == byte) vp (ho _ more).1 lm
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have jv : j.val = i.val+1 := rfl
    have ej : i+1#usize = ok j := next_index _ _ _
    have next (l : Nat) (hl : l < 8) (h : digits[l]!.val < j.val) :
        extended8 r l = extended8 odd[digits[l]!.val]! l := by
      rw [lr l hl]
      by_cases eq : digits[l]! = byte
      · simp only [eq,beq_self_eq_true,ite_true,bv]
      · have nne : digits[l]!.val ≠ i.val := fun e => eq (UScalar.eq_of_val_eq (e.trans bv.symm))
        rw [ite_eq_right (fun h => eq (beq_iff_eq.mp h))]
        exact seen l hl (by omega)
    obtain ⟨out,eo,vo,lo⟩ := odd_select8 odd g ho digits bd j (by omega) r vr next
    refine ⟨out,?_,vo,lo⟩
    unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop2 at eo ⊢
    apply loop_next _ eo
    simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop2.body,show i < 8#usize from more,ite_true,
      index_ok odd i more,lift,ej,bind_ok,
      solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    change (do
      let m ← edwards.digit_mask digits byte
      let r ← edwards.EdwardsPoint8.select p odd[i.val]! m
      ok (cont (j,r))) = _
    simp only [Aeneas.Std.bind_tc_eq,em,er,bind_ok]
  · have eq : i = 8#usize := UScalar.eq_of_val_eq (show i.val = 8 by omega)
    subst i
    refine ⟨p,?_,vp,fun l hl => ?_⟩
    · unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop2
      apply loop_last
      simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop2.body,
        show ¬ (8#usize : Usize) < 8#usize by decide,ite_false]
    · obtain ⟨h,lh⟩ := (ho _ (bd l hl)).2 l hl
      have e := seen l hl (bd l hl)
      have h' : Solidus416Math.Edwards.ExtendedOnCurve (extended8 p l) := e.symm ▸ h
      exact ⟨h',(pointClass_eq_of_eq (congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords e) h'.1 h.1).trans lh⟩
termination_by 8-i.val
decreasing_by change 8-(i.val+1) < 8-i.val; omega

private def pending (m w : Nat) : Nat := if w = 104 then 1 else m / 16^w % 2

private theorem packed_digits (bytes : ByteRows) (next : Array U8 8#usize) (j : Usize) (initIdx : Array U8 8#usize) (initSigns : simd.Vec8)
    (hj : j.val < 104) (nc : ∀ l < 8, next[l]!.val = pending (byteInteger bytes[l]!) (j.val+1)) :
    ∃ (low idx : Array U8 8#usize) (signs : simd.Vec8),
      edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop1 bytes ⟨next⟩ ⟨initIdx⟩ ⟨initSigns⟩ j 0#usize = ok (⟨low⟩,⟨idx⟩,⟨signs⟩) ∧
      ∀ l < 8, idx[l]!.val < 8 ∧ low[l]!.val = pending (byteInteger bytes[l]!) j.val ∧
        ∃ b : Bool, signs[l]! = choiceWord b ∧
          (if b then -(2*idx[l]!.val+1 : Int) else (2*idx[l]!.val+1 : Int)) =
            signedRadixDigit (byteInteger bytes[l]! / 16^j.val % 16)
              (if j.val = 103 then 1 else byteInteger bytes[l]! / 16^(j.val+1) % 2) := by
  let read (lo ix : Array U8 8#usize) (sgn : simd.Vec8) (l : Nat) : Prop :=
    ix[l]!.val < 8 ∧ lo[l]!.val = pending (byteInteger bytes[l]!) j.val ∧
      ∃ b : Bool, sgn[l]! = choiceWord b ∧
        (if b then -(2*ix[l]!.val+1 : Int) else (2*ix[l]!.val+1 : Int)) =
          signedRadixDigit (byteInteger bytes[l]! / 16^j.val % 16)
            (if j.val = 103 then 1 else byteInteger bytes[l]! / 16^(j.val+1) % 2)
  let body := fun (lo,ix,sgn,i) =>
    edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop1.body bytes j lo ix sgn i
  have run (lo ix : Array U8 8#usize) (sgn : simd.Vec8) (i : Usize) (hi : i.val ≤ 8)
      (pre : ∀ l < i.val, read lo ix sgn l)
      (post : ∀ l < 8, i.val ≤ l → lo[l]! = next[l]!) :
      ∃ a b c, loop body (⟨lo⟩,⟨ix⟩,⟨sgn⟩,i) = ok (⟨a⟩,⟨b⟩,⟨c⟩) ∧ ∀ l < 8, read a b c l := by
    generalize hn : 8-i.val = n
    induction n generalizing lo ix sgn i with
    | zero =>
      refine ⟨lo,ix,sgn,?_,fun l hl => pre l (by omega)⟩
      apply loop_last
      simp only [body,edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop1.body,
        show ¬i < 8#usize from Nat.not_lt.mpr (by omega : 8 ≤ i.val),ite_false]
    | succ n ih =>
      have il : i.val < 8 := by omega
      have lw := post i.val il (Nat.le_refl _)
      have v : lo[i.val]!.val < 2 := by
        rw [lw,nc _ il,pending]
        split
        · decide
        · exact Nat.mod_lt _ (by decide)
      obtain ⟨b,eb,lb,vb⟩ := nibble_at bytes[i.val]! j hj
      obtain ⟨k,s,l,ed,vk,vl,vs,ls⟩ := signed_digit b lo[i.val]! vb v
      let t := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
      have tv : t.val = i.val+1 := rfl
      have et : i+1#usize = ok t := next_index _ _ _
      let sw := core.convert.num.FromU64U8.from s
      have emut : lo.index_mut_usize i = ok (lo[i.val]!,lo.set i) := by
        simp only [Array.index_mut_usize,index_ok lo i il,Aeneas.Std.bind_tc_eq,bind_ok]
      have step : body (⟨lo⟩,⟨ix⟩,⟨sgn⟩,i) = ok (cont (⟨lo.set i l⟩,⟨ix.set i k⟩,⟨sgn.set i sw⟩,t)) := by
        simp only [body,edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop1.body,
          show i < 8#usize from il,ite_true,
          index_ok bytes i il,eb,bind_ok,
          solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        change Std.bind (lo.index_mut_usize i) _ = _
        rw [emut, bind_ok]
        change Std.bind (edwards.signed_digit 4#u32 b lo[i.val]!) _ = _
        rw [ed,bind_ok]
        change (do
          let a ← ix.update i k
          let sw' ← lift (core.convert.num.FromU64U8.from s)
          let b ← sgn.update i sw'
          let t ← i + 1#usize
          ok (cont (solidus416_ifma.zeroize.Zeroizing.mk (lo.set i l),
            solidus416_ifma.zeroize.Zeroizing.mk a,solidus416_ifma.zeroize.Zeroizing.mk b,t))) = _
        simp only [Aeneas.Std.bind_tc_eq,update_ok ix i k il,lift,et,bind_ok]
        change Std.bind (sgn.update i sw) _ = _
        rw [update_ok sgn i sw il,bind_ok]
      have p (z : Nat) (hz : z < t.val) : read (lo.set i l) (ix.set i k) (sgn.set i sw) z := by
        unfold read
        by_cases e : i.val = z
        · have h : z < 8 := by omega
          rw [read_set lo i l z e h,read_set ix i k z e h,read_set sgn i sw z e h,← e]
          have low : l.val = pending (byteInteger bytes[i.val]!) j.val := by
            rw [vl,lb,pending,ite_eq_right (show j.val ≠ 104 by omega),Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]
          have lc : lo[i.val]!.val = if j.val = 103 then 1 else byteInteger bytes[i.val]! / 16^(j.val+1) % 2 := by
            rw [lw,nc _ il,pending]
            by_cases h : j.val = 103
            · simp only [h,↓reduceIte]
            · rw [ite_eq_right (show j.val+1 ≠ 104 by omega),ite_eq_right h]
          refine ⟨vk,low,?_⟩
          rw [lb,lc] at ls
          rcases vs with h | h
          · exact ⟨false,by unfold sw; rw [h]; rfl,by simpa only [h,ite_true,Bool.false_eq_true,ite_false] using ls⟩
          · exact ⟨true,by unfold sw; rw [h]; rfl,by
              simpa only [h,ite_eq_right (by decide : (1#u8 : U8) ≠ 0#u8),ite_true] using ls⟩
        · simp only [Array.getElem!_Nat_set_ne _ _ _ _ e]
          exact pre z (by omega)
      obtain ⟨a,b,c,e,r⟩ := ih (lo.set i l) (ix.set i k) (sgn.set i sw) t (by omega) p
        (fun z hz hge => by
          rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ z)]
          exact post z hz (by omega)) (by omega)
      exact ⟨a,b,c,loop_next step e,r⟩
  exact run next initIdx initSigns 0#usize (by decide) (fun _ h => (Nat.not_lt_zero _ h).elim) (fun _ _ _ => rfl)

private theorem radix_add8 (odd : Table8) (g : Nat → EdwardsGroup) (ho : oddValid8 odd 8 g)
    (id a : Point8) (vi : valid8 id) (va : valid8 a) (ha : curve8 a)
    (idx : Array U8 8#usize) (s : simd.Vec8) (vb : ∀ l < 8, idx[l]!.val < 8)
    (flags : Nat → Bool) (fl : ∀ l < 8, s[l]! = choiceWord (flags l)) :
    ∃ q neg m chosen r,
      edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop2 odd 0#usize ⟨idx⟩ id = ok (8#usize,q) ∧
      edwards.EdwardsPoint8.neg q = ok neg ∧ simd.Vec8.mask_from_bit s = ok m ∧
      edwards.EdwardsPoint8.select q neg m = ok chosen ∧ edwards.EdwardsPoint8.add a chosen = ok r ∧
      valid8 r ∧ ∀ l (hl : l < 8), ∃ h : on8 r l,
        laneClass r l h = laneClass a l (ha l hl) +
          (if flags l then -(2*idx[l]!.val+1 : Int) else (2*idx[l]!.val+1 : Int)) • g l := by
  classical
  obtain ⟨q,eq,vq,lq⟩ := odd_select8 odd g ho idx vb 0#usize (by decide) id vi
    (fun l _ h => (Nat.not_lt_zero _ h).elim)
  let hq l hl := Classical.choose (lq l hl)
  obtain ⟨neg,en,vn,ln⟩ := packed_negate q vq hq
  let hn l hl := Classical.choose (ln l hl)
  obtain ⟨m,em,lm⟩ := vector_mask s flags fl
  obtain ⟨t,et,vt,lt⟩ := packed_select q neg m flags vq vn lm
  have ht (l : Nat) (hl : l < 8) : on8 t l := by
    change Solidus416Math.Edwards.ExtendedOnCurve (extended8 t l)
    rw [lt l hl]
    cases flags l
    · exact hq l hl
    · exact hn l hl
  obtain ⟨r,er,vr,lr⟩ := packed_add a t va vt ha ht
  refine ⟨q,neg,m,t,r,eq,en,em,et,er,vr,fun l hl => ?_⟩
  obtain ⟨h,lh⟩ := lr l hl
  have qv : laneClass q l (hq l hl) = _ := Classical.choose_spec (lq l hl)
  have nv : laneClass neg l (hn l hl) = _ := Classical.choose_spec (ln l hl)
  refine ⟨h,?_⟩
  rw [lh]
  congr 1
  cases e : flags l
  · have hsel : extended8 t l = extended8 q l := (lt l hl).trans (ite_eq_right (by simp only [e,Bool.false_eq_true]; decide))
    have he : laneClass t l (ht l hl) = laneClass q l (hq l hl) := pointClass_eq_of_eq (congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords hsel) _ _
    rw [he,qv]
    simp only [Bool.false_eq_true,ite_false]
    rw [← natCast_zsmul]
    rfl
  · have hsel : extended8 t l = extended8 neg l := (lt l hl).trans (ite_eq_left e)
    have he : laneClass t l (ht l hl) = laneClass neg l (hn l hl) := pointClass_eq_of_eq (congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords hsel) _ _
    rw [he,nv,qv]
    simp only [ite_true,neg_zsmul]
    rw [← natCast_zsmul]
    rfl

private theorem packed_window (odd : Table8) (g : Nat → EdwardsGroup) (ho : oddValid8 odd 8 g)
    (bytes : ByteRows) (i w j : Usize) (ej : w - 1#usize = ok j)
    (wj : w.val = j.val+1) (jb : j.val < 104) (wn : w ≠ 0#usize)
    (id a : Point8) (vi : valid8 id) (va : valid8 a) (ha : curve8 a)
    (next initIdx : Array U8 8#usize) (initSigns : simd.Vec8) (nc : ∀ l < 8, next[l]!.val = pending (byteInteger bytes[l]!) w.val)
    (start : w.val = 104 → ∀ l (hl : l < 8), laneClass a l (ha l hl) = 0) :
    ∃ r low idx signs, edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1.body id bytes odd i
        ⟨next⟩ ⟨initIdx⟩ ⟨initSigns⟩ a w = ok (cont (8#usize,⟨low⟩,⟨idx⟩,⟨signs⟩,r,j)) ∧ valid8 r ∧
      (∀ l < 8, low[l]!.val = pending (byteInteger bytes[l]!) j.val) ∧
      ∀ l (hl : l < 8), ∃ h : on8 r l, laneClass r l h =
        (16 : Int) • laneClass a l (ha l hl) +
          signedRadixDigit (byteInteger bytes[l]! / 16^j.val % 16)
            (if j.val = 103 then 1 else byteInteger bytes[l]! / 16^(j.val+1) % 2) • g l := by
  classical
  obtain ⟨low,idx,s,ed,ld⟩ := packed_digits bytes next j initIdx initSigns jb (fun l hl => wj ▸ nc l hl)
  let flag (l : Nat) : Bool := if h : l < 8 then Classical.choose (ld l h).2.2 else false
  have fl (l : Nat) (hl : l < 8) : s[l]! = choiceWord (flag l) ∧
      (if flag l then -(2*idx[l]!.val+1 : Int) else (2*idx[l]!.val+1 : Int)) =
        signedRadixDigit (byteInteger bytes[l]! / 16^j.val % 16)
          (if j.val = 103 then 1 else byteInteger bytes[l]! / 16^(j.val+1) % 2) := by
    simp only [flag,dite_eq_left hl]
    exact Classical.choose_spec (ld l hl).2.2
  obtain ⟨d,de,vd,hd⟩ :
      ∃ d, (if j != 103#usize then edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop0 0#usize a else ok a) = ok d ∧
        valid8 d ∧ ∀ l (hl : l < 8), ∃ h : on8 d l,
          laneClass d l h = (16 : Int) • laneClass a l (ha l hl) := by
    by_cases top : j = 103#usize
    · have he : w.val = 104 := by have h : j.val = 103 := congrArg UScalar.val top; omega
      exact ⟨a,by simp only [top,bne_self_eq_false,Bool.false_eq_true,ite_false],va,
        fun l hl => ⟨ha l hl,by rw [start he l hl,smul_zero]⟩⟩
    · obtain ⟨d,er,vr,lr⟩ := scalar_doubles8 a va ha 0#usize (by decide)
      exact ⟨d,(ite_eq_left (bne_iff_ne.mpr top)).trans er,vr,lr⟩
  let hc l hl := Classical.choose (hd l hl)
  obtain ⟨q,neg,m,t,r,eq,en,em,et,er,vr,lr⟩ := radix_add8 odd g ho id d vi vd hc idx s
    (fun l hl => (ld l hl).1) flag (fun l hl => (fl l hl).1)
  refine ⟨r,low,idx,s,?_,vr,fun l hl => (ld l hl).2.1,fun l hl => ?_⟩
  · unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1.body
    simp only [ite_eq_left (bne_iff_ne.mpr wn),ej,bind_ok]
    by_cases top : j = 103#usize
    · have da : a = d := Result.ok_injective (by
        simpa only [top,bne_self_eq_false,Bool.false_eq_true,ite_false] using de)
      have ed' : edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop3 bytes ⟨next⟩
          ⟨initIdx⟩ ⟨initSigns⟩ 103#usize 0#usize = ok (⟨low⟩,⟨idx⟩,⟨s⟩) := by
        rw [← top]
        simpa only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop3,
          edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop1,
          edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop3.body,
          edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop1.body] using ed
      have eq' : edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop4 odd 0#usize ⟨idx⟩ id =
          ok (8#usize,q) := eq
      simp only [top,bne_self_eq_false,Bool.false_eq_true,ite_false,ed',bind_ok]
      change Std.bind (edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop4 odd 0#usize ⟨idx⟩ id) _ = _
      rw [eq', bind_ok]
      simp only [solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        simd.Vec8.from_array,em,da,bind_ok]
      change (do
        let n ← edwards.EdwardsPoint8.neg q
        let t ← edwards.EdwardsPoint8.select q n m
        let r ← edwards.EdwardsPoint8.add d t
        ok (cont (8#usize,solidus416_ifma.zeroize.Zeroizing.mk low,
          solidus416_ifma.zeroize.Zeroizing.mk idx,solidus416_ifma.zeroize.Zeroizing.mk s,r,103#usize))) = _
      simp only [en,et,er,bind_tc_ok]
    · have ed' : edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop0 0#usize a = ok d :=
        (ite_eq_left (bne_iff_ne.mpr top)).symm.trans de
      simp only [ite_eq_left (bne_iff_ne.mpr top),ed',ed,bind_ok]
      change Std.bind (edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1_loop2 odd 0#usize ⟨idx⟩ id) _ = _
      rw [eq, bind_ok]
      simp only [solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        simd.Vec8.from_array,em,bind_ok]
      change (do
        let n ← edwards.EdwardsPoint8.neg q
        let t ← edwards.EdwardsPoint8.select q n m
        let r ← edwards.EdwardsPoint8.add d t
        ok (cont (8#usize,solidus416_ifma.zeroize.Zeroizing.mk low,
          solidus416_ifma.zeroize.Zeroizing.mk idx,solidus416_ifma.zeroize.Zeroizing.mk s,r,j))) = _
      simp only [en,et,er,bind_tc_ok]
  · obtain ⟨h,lh⟩ := lr l hl
    have dc : laneClass d l (hc l hl) = _ := Classical.choose_spec (hd l hl)
    exact ⟨h,by rw [lh,dc,(fl l hl).2]⟩

private theorem packed_loop (odd : Table8) (g : Nat → EdwardsGroup) (ho : oddValid8 odd 8 g)
    (bytes : ByteRows) (mb : ∀ l < 8, byteInteger bytes[l]! < 16^104)
    (i w : Usize) (hw : w.val ≤ 104) (id a : Point8) (vi : valid8 id) (va : valid8 a)
    (ha : curve8 a) (c initIdx : Array U8 8#usize) (initSigns : simd.Vec8)
    (lc : ∀ l < 8, c[l]!.val = pending (byteInteger bytes[l]!) w.val)
    (la : ∀ l (hl : l < 8), laneClass a l (ha l hl) = radixPrefix (byteInteger bytes[l]!) w.val • g l) :
    ∃ r low, edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1 id bytes odd i ⟨c⟩ ⟨initIdx⟩ ⟨initSigns⟩ a w = ok (⟨low⟩,r) ∧
      valid8 r ∧ (∀ l < 8, low[l]!.val = byteInteger bytes[l]! % 2) ∧
      ∀ l < 8, ∃ h : on8 r l,
        laneClass r l h = radixPrefix (byteInteger bytes[l]!) 0 • g l := by
  classical
  by_cases last : w.val = 0
  · have h : w = 0#usize := UScalar.eq_of_val_eq last
    subst w
    refine ⟨a,c,?_,va,?_,fun l hl => ⟨ha l hl,la l hl⟩⟩
    · unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1
      apply loop_last
      simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1.body,bne_self_eq_false,Bool.false_eq_true,ite_false]
    · intro l hl
      simpa only [pending,show (0#usize : Usize).val = 0 from rfl,
        show (0 : Nat) ≠ 104 by decide,ite_false,pow_zero,Nat.div_one] using lc l hl
  · let j := Usize.ofNatCore (w.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.bv.isLt)
    have jv : j.val = w.val-1 := rfl
    have ej : w - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ w.val; omega)
    have jb : j.val < 104 := by omega
    have wn : w ≠ 0#usize := fun h => last (congrArg UScalar.val h)
    obtain ⟨d,low,idx,signs,ed,vd,lLow,ld⟩ := packed_window odd g ho bytes i w j ej (by omega) jb wn
      id a vi va ha c initIdx initSigns lc (fun h l hl => by simp [la l hl,h,radixPrefix])
    let hd l hl := Classical.choose (ld l hl)
    have next (l : Nat) (hl : l < 8) :
        laneClass d l (hd l hl) = radixPrefix (byteInteger bytes[l]!) j.val • g l := by
      have lc' : laneClass d l (hd l hl) = _ := Classical.choose_spec (ld l hl)
      rw [lc',la l hl,smul_smul,← add_zsmul,radix_prefix_step _ _ (mb l hl) jb,
        show j.val+1 = w.val by omega]
    obtain ⟨r,b,er,vr,lb,lr⟩ := packed_loop odd g ho bytes mb 8#usize j (by omega) id d vi vd hd low idx signs lLow next
    refine ⟨r,b,?_,vr,lb,lr⟩
    unfold edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1 at er ⊢
    exact loop_next ed er
termination_by w.val
decreasing_by change w.val-1<w.val; omega

theorem edwards8_mul_scalar (p : edwards.EdwardsPoint8) (bytes : ByteRows)
    (vp : valid8 p) (hp : ∀ l < 8, on8 p l)
    (hs : ∀ l < 8, byteInteger bytes[l]! < Solidus416Math.n) :
    ∃ r, edwards.EdwardsPoint8.mul_scalar_batch8_bytes p bytes = ok r ∧ valid8 r ∧ ∀ l < 8,
      on8 r l ∧
      ProjEq (model8 r l) (scalarAction (byteInteger bytes[l]!) (model8 p l)) := by
  classical
  let g (l : Nat) : EdwardsGroup := if h : l < 8 then laneClass p l (hp l h) else 0
  have lg (l : Nat) (hl : l < 8) : g l = laneClass p l (hp l hl) := dite_eq_left hl
  obtain ⟨d,ed,vd,ld⟩ := packed_double p vp hp
  let hd l hl := Classical.choose (ld l hl)
  have ld' (l : Nat) (hl : l < 8) : laneClass d l (hd l hl) = (2 : Nat) • g l :=
    (Classical.choose_spec (ld l hl)).trans (congrArg ((2 : Nat) • ·) (lg l hl).symm)
  have init : oddValid8 (Array.repeat 8#usize p) 1 g := by
    intro i hi
    have h : i = 0 := by omega
    subst i
    rw [read_repeat (n := 8#usize) p 0 (by decide)]
    exact ⟨vp,fun l hl => ⟨hp l hl,by rw [lg l hl]; exact (one_nsmul _).symm⟩⟩
  obtain ⟨odd,eo,ho⟩ := odd_loop8 d vd hd g ld' _ 1#usize (by decide) (by decide) init
  obtain ⟨id,ei,vi,li⟩ := packed_identity
  have hi l hl := (li l hl).2
  have ic (l : Nat) (hl : l < 8) : laneClass id l (hi l hl) = 0 := identity_lane_class id l (li l hl).1 _
  have mb (l : Nat) (hl : l < 8) : byteInteger bytes[l]! < 16^104 := by
    exact (hs l hl).trans (by decide)
  obtain ⟨a,low,ea,va,lLow,la⟩ := packed_loop odd g ho bytes mb 8#usize 104#usize (by decide)
    id id vi vi hi (Array.repeat 8#usize 1#u8)
    (Array.repeat 8#usize 0#u8) (Array.repeat 8#usize 0#u64)
    (fun l hl => by rw [read_repeat (n := 8#usize) 1#u8 l hl]; rfl)
    (fun l hl => by rw [ic l hl]; rfl)
  let ha l hl := Classical.choose (la l hl)
  obtain ⟨n,en,vn,ln⟩ := packed_negate p vp hp
  let hn l hl := Classical.choose (ln l hl)
  obtain ⟨m,em,lm⟩ := digit_mask low 0#u8 (fun l hl => by have h := lLow l hl; omega) (by decide)
  obtain ⟨t,et,vt,lt⟩ := packed_select id n m (fun l => low[l]! == 0#u8) vi vn lm
  have ht (l : Nat) (hl : l < 8) : on8 t l := by
    change Solidus416Math.Edwards.ExtendedOnCurve (extended8 t l)
    rw [lt l hl]
    cases low[l]! == 0#u8
    · exact hi l hl
    · exact hn l hl
  obtain ⟨r,er,vr,lr⟩ := packed_add a t va vt ha ht
  refine ⟨r,?_,vr,fun l hl => ?_⟩
  · simp only [edwards.EdwardsPoint8.mul_scalar_batch8_bytes, ed,eo,
      solidus416_ifma.zeroize.Zeroizing.new,bind_ok]
    simp only [ei, en, solidus416_ifma.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok]
    change Std.bind (edwards.EdwardsPoint8.mul_scalar_batch8_bytes_loop1 id bytes odd 8#usize
      ⟨Array.repeat 8#usize 1#u8⟩ ⟨Array.repeat 8#usize 0#u8⟩
      ⟨Array.repeat 8#usize 0#u64⟩ id 104#usize) _ = _
    rw [ea, bind_ok]
    change (do
      let m ← edwards.digit_mask low 0#u8
      let t ← edwards.EdwardsPoint8.select id n m
      edwards.EdwardsPoint8.add a t) = _
    rw [em, bind_tc_ok, et, bind_tc_ok]
    exact er
  · obtain ⟨h,lh⟩ := lr l hl
    have ac : laneClass a l (ha l hl) = _ := Classical.choose_spec (la l hl)
    have nc : laneClass n l (hn l hl) = _ := Classical.choose_spec (ln l hl)
    have tc : laneClass t l (ht l hl) = -(1 - (byteInteger bytes[l]! % 2 : Nat) : Int) • g l := by
      by_cases e : low[l]! = 0#u8
      · have e' : byteInteger bytes[l]! % 2 = 0 := (lLow l hl).symm.trans (congrArg UScalar.val e)
        have model : extended8 t l = extended8 n l := by simpa only [e,beq_self_eq_true,ite_true] using lt l hl
        have cl : laneClass t l (ht l hl) = laneClass n l (hn l hl) := pointClass_eq_of_eq (congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords model) _ _
        rw [cl,nc,← lg l hl,e']
        change -g l = (-1 : Int) • g l
        rw [neg_one_zsmul]
      · have bnd : byteInteger bytes[l]! % 2 < 2 := Nat.mod_lt _ (by decide)
        have one : byteInteger bytes[l]! % 2 = 1 := by
          by_contra h
          exact e (UScalar.eq_of_val_eq (by have hv := lLow l hl; change low[l]!.val = 0; omega))
        have model : extended8 t l = extended8 id l :=
          (lt l hl).trans (ite_eq_right (fun h => e (beq_iff_eq.mp h)))
        have cl : laneClass t l (ht l hl) = laneClass id l (hi l hl) := pointClass_eq_of_eq (congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords model) _ _
        rw [cl,ic l hl,one]
        change 0 = (0 : Int) • g l
        rw [zero_zsmul]
    refine ⟨h,(pointClass_eq (hp := h.1) (hq := scalarAction_onCurve _ (hp l hl).1)).mp ?_⟩
    rw [pointClass_scalarAction]
    change laneClass r l h = _ • laneClass p l (hp l hl)
    rw [lh,ac,tc,← lg l hl,← add_zsmul,← natCast_zsmul]
    congr 1
    simp only [radixPrefix,show 0 < 104 by decide,ite_true,pow_zero,Nat.div_one]
    omega

theorem edwards_mul_scalar_batch8 (p : Array edwards.EdwardsPoint 8#usize) (bytes : ByteRows)
    (vp : ∀ l < 8, validPoint p[l]!) (hp : ∀ l < 8, onPoint p[l]!)
    (hs : ∀ l < 8, byteInteger bytes[l]! < Solidus416Math.n) :
    ∃ r, edwards.mul_scalar_batch8_bytes p bytes = ok r ∧ ∀ l < 8,
      validPoint r[l]! ∧ onPoint r[l]! ∧
      ProjEq (modelPoint r[l]!) (scalarAction (byteInteger bytes[l]!) (modelPoint p[l]!)) := by
  obtain ⟨a,ea,va,la⟩ := pack_model p vp
  obtain ⟨b,eb,vb,lb⟩ := edwards8_mul_scalar a bytes va (fun l hl => by
    change Solidus416Math.Edwards.ExtendedOnCurve (extended8 a l)
    rw [la l hl]
    exact hp l hl) hs
  obtain ⟨r,er,lr⟩ := unpack_model b vb
  exact ⟨r,by simp only [edwards.mul_scalar_batch8_bytes,ea,eb,er,bind_ok],fun l hl => by
    refine ⟨(lr l hl).1,?_⟩
    constructor
    · change Solidus416Math.Edwards.ExtendedOnCurve (extendedPoint r[l]!)
      rw [(lr l hl).2]
      exact (lb l hl).1
    · have e : modelPoint r[l]! = model8 b l :=
        congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords (lr l hl).2
      have ep : model8 a l = modelPoint p[l]! :=
        congrArg Solidus416Math.Edwards.ExtendedCoords.toCoords (la l hl)
      rw [e, ← ep]
      exact (lb l hl).2⟩

end Solidus416IfmaCore.EdwardsScalarProofs
