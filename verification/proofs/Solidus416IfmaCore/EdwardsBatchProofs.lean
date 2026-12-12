import Solidus416IfmaCore.EdwardsProofs

/-! Common lane projections and table selection for the packed Edwards loops. -/

open Aeneas Aeneas.Std Result ControlFlow solidus416_ifma solidus416_ifma.portable
open Solidus416Core.FieldProofs (index_ok update_ok read_repeat next_index read_set array_write_loop_spec
  loop_next loop_last toField)
open Solidus416Core.EdwardsCoreProofs (EdwardsGroup pointClass pointClass_eq pointClass_eq_of_eq pointClass_add
  pointClass_double pointClass_identity pointClass_neg)
open Solidus416Math.Edwards (OnCurve add_complete double_complete identity_onCurve neg_onCurve)
open Solidus416IfmaCore.EdwardsProofs
open Solidus416IfmaCore.FieldProofs (Valid laneField laneDigit)

set_option Elab.async false
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024

namespace Solidus416IfmaCore.EdwardsBatchProofs

abbrev ByteRows := Array (Array U8 52#usize) 8#usize

theorem packed_identity :
    ∃ p, edwards.EdwardsPoint8.IDENTITY = ok p ∧ valid8 p ∧
      ∀ l < 8, model8 p l = Solidus416Math.Edwards.identity ∧ on8 p l := by
  obtain ⟨z,ez,vz,lz⟩ := Solidus416IfmaCore.FieldProofs.fe8_zero
  obtain ⟨o,eo,vo,lo⟩ := Solidus416IfmaCore.FieldLaneProofs.fe8_one
  let p : edwards.EdwardsPoint8 := ⟨z,o,o,z⟩
  refine ⟨p, by simp only [edwards.EdwardsPoint8.IDENTITY.eq_def, ez, eo, bind_ok, p],
    ⟨vz,vo,vo,vz⟩, fun l hl => ?_⟩
  have e : model8 p l = Solidus416Math.Edwards.identity := by
    simp only [p, model8, Solidus416Math.Edwards.identity, lz l hl, lo l hl]
  have hc : OnCurve (model8 p l) := e.symm ▸ identity_onCurve
  exact ⟨e, ⟨hc, by simp only [p, extended8, lz l hl, lo l hl, zero_mul, mul_zero]⟩⟩

abbrev laneClass (p : edwards.EdwardsPoint8) (l : Nat) (h : on8 p l) : EdwardsGroup :=
  pointClass (model8 p l) h.1

theorem identity_lane_class (p : edwards.EdwardsPoint8) (l : Nat)
    (e : model8 p l = Solidus416Math.Edwards.identity) (h : on8 p l) :
    laneClass p l h = 0 :=
  (pointClass_eq_of_eq e h.1 identity_onCurve).trans pointClass_identity

theorem packed_double (p : edwards.EdwardsPoint8) (vp : valid8 p)
    (hp : ∀ l < 8, on8 p l) :
    ∃ r, edwards.EdwardsPoint8.double p = ok r ∧ valid8 r ∧
      ∀ l (hl : l < 8), ∃ h : on8 r l,
        laneClass r l h = (2 : Nat) • laneClass p l (hp l hl) := by
  obtain ⟨r,er,vr,lr⟩ := edwards8_double_complete p vp hp
  exact ⟨r, er, vr, fun l hl =>
    ⟨(lr l hl).1, (pointClass_eq_of_eq (lr l hl).2 (lr l hl).1.1 _).trans
      (pointClass_double (hp l hl).1)⟩⟩

theorem packed_add (p q : edwards.EdwardsPoint8) (vp : valid8 p) (vq : valid8 q)
    (hp : ∀ l < 8, on8 p l) (hq : ∀ l < 8, on8 q l) :
    ∃ r, edwards.EdwardsPoint8.add p q = ok r ∧ valid8 r ∧
      ∀ l (hl : l < 8), ∃ h : on8 r l,
        laneClass r l h = laneClass p l (hp l hl) + laneClass q l (hq l hl) := by
  obtain ⟨r,er,vr,lr⟩ := edwards8_add_complete p q vp vq hp hq
  exact ⟨r,er,vr,fun l hl => ⟨(lr l hl).1,
    ((pointClass_eq (hp := (lr l hl).1.1) (hq := Solidus416Math.Edwards.add_complete (hp l hl).1 (hq l hl).1)).mpr
      (lr l hl).2).trans (pointClass_add (hp l hl).1 (hq l hl).1)⟩⟩

theorem packed_negate (p : edwards.EdwardsPoint8) (vp : valid8 p)
    (hp : ∀ l < 8, on8 p l) :
    ∃ r, edwards.EdwardsPoint8.neg p = ok r ∧ valid8 r ∧
      ∀ l (hl : l < 8), ∃ h : on8 r l, laneClass r l h = -laneClass p l (hp l hl) := by
  obtain ⟨x,ex,vx,lx⟩ := Solidus416IfmaCore.FieldProofs.fe8_neg p.x vp.1
  obtain ⟨t,et,vt,lt⟩ := Solidus416IfmaCore.FieldProofs.fe8_neg p.t vp.2.2.2
  let r := {p with x := x, t := t}
  refine ⟨r,by simp only [edwards.EdwardsPoint8.neg,ex,et,bind_ok,r],⟨vx,vp.2.1,vp.2.2.1,vt⟩,fun l hl => ?_⟩
  have e : model8 r l = Solidus416Math.Edwards.neg (model8 p l) := by
    simp only [r,model8,Solidus416Math.Edwards.neg,lx l hl]
  have h : on8 r l := by
    have hCurve : OnCurve (model8 r l) := e.symm ▸ neg_onCurve (hp l hl).1
    refine ⟨hCurve, ?_⟩
    have hc := (hp l hl).2
    simp only [r, extended8, lx l hl, lt l hl]
    change laneField p.x l * laneField p.y l = laneField p.z l * laneField p.t l at hc
    clear * - hc
    grobner
  exact ⟨h,(pointClass_eq_of_eq e h.1 _).trans (pointClass_neg (hp l hl).1)⟩

def onesMask : U64 := 18446744073709551615#u64

def mask (b : Bool) : U64 := if b then onesMask else 0#u64

theorem mask_valid (b : Bool) : mask b = 0#u64 ∨ mask b = 18446744073709551615#u64 := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mask_zero (b : Bool) : mask b = 0#u64 ↔ b = false := by cases b <;> decide

theorem packed_select (p q : edwards.EdwardsPoint8) (m : simd.Vec8) (b : Nat → Bool)
    (vp : valid8 p) (vq : valid8 q) (hm : ∀ l < 8, m[l]! = mask (b l)) :
    ∃ r, edwards.EdwardsPoint8.select p q m = ok r ∧ valid8 r ∧
      ∀ l < 8, extended8 r l = if b l then extended8 q l else extended8 p l := by
  have maskOk l hl := (hm l hl).symm ▸ mask_valid (b l)
  obtain ⟨x,ex,vx,lx⟩ := Solidus416IfmaCore.FieldProofs.fe8_select_fields p.x q.x m vp.1 vq.1 maskOk
  obtain ⟨y,ey,vy,ly⟩ := Solidus416IfmaCore.FieldProofs.fe8_select_fields p.y q.y m vp.2.1 vq.2.1 maskOk
  obtain ⟨z,ez,vz,lz⟩ := Solidus416IfmaCore.FieldProofs.fe8_select_fields p.z q.z m vp.2.2.1 vq.2.2.1 maskOk
  obtain ⟨t,et,vt,lt⟩ := Solidus416IfmaCore.FieldProofs.fe8_select_fields p.t q.t m vp.2.2.2 vq.2.2.2 maskOk
  refine ⟨⟨x,y,z,t⟩,by simp only [edwards.EdwardsPoint8.select,ex,ey,ez,et,bind_ok],⟨vx,vy,vz,vt⟩,?_⟩
  intro l hl
  simp only [extended8,lx l hl,ly l hl,lz l hl,lt l hl,hm l hl,mask_zero]
  cases b l <;> rfl

private theorem lane_value (x : Solidus416IfmaCore.FieldProofs.Limbs) (p : field.Fe8) (l : Nat)
    (h : ∀ i < 8, x[i]! = (p[i]!)[l]!) : toField x = laneField p l := by
  unfold toField laneField laneDigit
  rw [Solidus416IfmaCore.FieldArithmetic.value_congr (a := fun i => (p[i]!)[l]!.val)
    (b := fun i => x[i]!.val) (fun i hi => congrArg UScalar.val (h i hi).symm)]
  rw [Solidus416IfmaCore.FieldCodecProofs.value_eq_scalar]


theorem pack_model (a : Array edwards.EdwardsPoint 8#usize) (ha : ∀ l < 8, validPoint a[l]!) :
    ∃ p, edwards.EdwardsPoint8.pack a = ok p ∧ valid8 p ∧ ∀ l < 8, extended8 p l = extendedPoint a[l]! := by
  obtain ⟨r,er,hr⟩ := edwards8_pack a
  refine ⟨r,er,⟨?_,?_,?_,?_⟩,fun l hl => ?_⟩
  · intro l hl i hi
    unfold laneDigit
    rw [(hr l hl i hi).1]
    exact (ha l hl).1 i hi
  · intro l hl i hi
    unfold laneDigit
    rw [(hr l hl i hi).2.1]
    exact (ha l hl).2.1 i hi
  · intro l hl i hi
    unfold laneDigit
    rw [(hr l hl i hi).2.2.1]
    exact (ha l hl).2.2.1 i hi
  · intro l hl i hi
    unfold laneDigit
    rw [(hr l hl i hi).2.2.2]
    exact (ha l hl).2.2.2 i hi
  · simp only [extended8,extendedPoint]
    rw [← lane_value _ _ _ (fun i hi => (hr l hl i hi).1.symm),
      ← lane_value _ _ _ (fun i hi => (hr l hl i hi).2.1.symm),
      ← lane_value _ _ _ (fun i hi => (hr l hl i hi).2.2.1.symm),
      ← lane_value _ _ _ (fun i hi => (hr l hl i hi).2.2.2.symm)]

theorem unpack_model (p : edwards.EdwardsPoint8) (hp : valid8 p) :
    ∃ a, edwards.EdwardsPoint8.unpack p = ok a ∧
      ∀ l < 8, validPoint a[l]! ∧ extendedPoint a[l]! = extended8 p l := by
  obtain ⟨r,er,hr⟩ := edwards8_unpack p
  refine ⟨r,er,fun l hl => ⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
  · intro i hi
    rw [(hr l hl i hi).1]
    exact hp.1 l hl i hi
  · intro i hi
    rw [(hr l hl i hi).2.1]
    exact hp.2.1 l hl i hi
  · intro i hi
    rw [(hr l hl i hi).2.2.1]
    exact hp.2.2.1 l hl i hi
  · intro i hi
    rw [(hr l hl i hi).2.2.2]
    exact hp.2.2.2 l hl i hi
  · simp only [extended8,extendedPoint]
    rw [lane_value _ _ _ (fun i hi => (hr l hl i hi).1),
      lane_value _ _ _ (fun i hi => (hr l hl i hi).2.1),
      lane_value _ _ _ (fun i hi => (hr l hl i hi).2.2.1),
      lane_value _ _ _ (fun i hi => (hr l hl i hi).2.2.2)]

private theorem read_simd (f : Fin 8 → U64) (l : Nat) (hl : l < 8) :
    (simd.lanes 8#usize f)[l]! = f ⟨l,hl⟩ := by
  have h : l < (List.ofFn f).length := by simpa
  rw [simd.lanes, Array.getElem!_Nat_eq, Array.from_val, getElem!_pos _ l h, List.getElem_ofFn]

def choiceWord (b : Bool) : U64 := if b then 1#u64 else 0#u64

theorem vector_mask (a : simd.Vec8) (f : Nat → Bool)
    (ha : ∀ l < 8, a[l]! = choiceWord (f l)) :
    ∃ m, simd.Vec8.mask_from_bit a = ok m ∧ ∀ l < 8, m[l]! = mask (f l) := by
  refine ⟨_,rfl,fun l hl => ?_⟩
  change (simd.mapLanes (U64.wrapping_sub 0#u64) a)[l]! = _
  rw [simd.mapLanes,read_simd _ l hl,ha l hl]
  cases f l <;> rfl

private theorem digit_mask_word (a b : U8) (ha : a.val < 32) (hb : b.val < 32) :
    ∃ u, core.num.U8.wrapping_sub (a ^^^ b) 1#u8 >>> 7#i32 = ok u ∧
      core.convert.num.FromU64U8.from u = choiceWord (a == b) := by
  let small (i : Fin 32) : U8 := UScalar.ofNatCore i.val (i.isLt.trans (by decide : 32 < 256))
  let shifted (x : U8) : U8 := ⟨x.bv >>> (7 : Nat)⟩
  have cert : ∀ i j : Fin 32,
      core.convert.num.FromU64U8.from (shifted (core.num.U8.wrapping_sub (small i ^^^ small j) 1#u8)) =
        choiceWord (small i == small j) := by decide +kernel
  have ea : small ⟨a.val,ha⟩ = a := UScalar.eq_of_val_eq rfl
  have eb : small ⟨b.val,hb⟩ = b := UScalar.eq_of_val_eq rfl
  refine ⟨shifted _,rfl,?_⟩
  simpa only [ea,eb] using cert ⟨a.val,ha⟩ ⟨b.val,hb⟩

theorem digit_mask (digits : Array U8 8#usize) (index : U8)
    (hd : ∀ l < 8, digits[l]!.val < 32) (hi : index.val < 32) :
    ∃ m, edwards.digit_mask digits index = ok m ∧ ∀ l < 8, m[l]! = mask (digits[l]! == index) := by
  let f := fun (l : Nat) => choiceWord (digits[l]! == index)
  have run : ∃ bits, edwards.digit_mask_loop digits index (Array.repeat 8#usize 0#u64) 0#usize =
      ok bits ∧ ∀ l < 8, bits[l]! = f l := by
    unfold edwards.digit_mask_loop
    apply array_write_loop_spec (fun (a,i) => edwards.digit_mask_loop.body digits index a i)
      (fun a i => (a,i)) f
    · intro a i il
      have h : i.val < 8 := il
      let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
      have ej : i+1#usize = ok j := next_index _ _ _
      obtain ⟨u,eu,lu⟩ := digit_mask_word digits[i.val]! index (hd _ h) hi
      have ew : a.update i (core.convert.num.FromU64U8.from u) =
          ok (a.set i (f i.val)) := by rw [lu]; exact update_ok a i _ il
      refine ⟨j,rfl,?_⟩
      simp only [edwards.digit_mask_loop.body, show i < 8#usize from il, ite_true,
        index_ok digits i il, lift, eu, ew, ej, bind_ok]
    · intro a i il
      simp only [edwards.digit_mask_loop.body, show ¬ i < 8#usize from Nat.not_lt.mpr il, ite_false]
    · decide
    · exact fun l h => (Nat.not_lt_zero l h).elim
  obtain ⟨bits,eb,lb⟩ := run
  obtain ⟨m,em,lm⟩ := vector_mask bits _ lb
  exact ⟨m,by simp only [edwards.digit_mask,eb,simd.Vec8.from_array,em,bind_ok],lm⟩

end Solidus416IfmaCore.EdwardsBatchProofs
