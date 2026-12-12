import Solidus416IfmaCore.FieldProofs

/-! Refinement of IFMA encoding, decoding, and the intra-point limb helpers. -/

open Aeneas Aeneas.Std Result ControlFlow
open solidus416_ifma solidus416_ifma.portable
open Solidus416Core.FieldProofs (ValidRust toField array_write_loop_spec bytesToNat index_ok loop_last loop_next next_index update_ok)
open Solidus416IfmaCore.FieldArithmetic (B)
open Solidus416IfmaCore.FieldProofs (Limbs Packed Valid laneDigit laneField)
open Solidus416Math.PrimeP (residue)

set_option Elab.async false
set_option exponentiation.threshold 1024

namespace Solidus416IfmaCore.FieldCodecProofs

private abbrev Bytes := Array U8 52#usize

private theorem mask_eq : field.MASK = solidus416.field.MASK := by
  rw [Solidus416Core.FieldProofs.mask_ok]
  unfold field.MASK
  change Std.bind (ok 4503599627370496#u64) _ = _
  rw [bind_ok]
  rfl

theorem decode_limbs_eq (a : Bytes) :
    field.decode_limbs a = solidus416.field.FieldElement.from_bytes_mod_p a := by
  have mask := mask_eq
  simp only [field.decode_limbs, field.decode_limbs_loop, field.decode_limbs_loop.body,
    solidus416.field.FieldElement.from_bytes_mod_p,
    solidus416.field.FieldElement.from_bytes_mod_p_loop,
    solidus416.field.FieldElement.from_bytes_mod_p_loop.body, field.ZERO.eq_def, mask,
    Aeneas.Std.bind_pure]

theorem decode_limbs (a : Bytes) :
    ∃ r, field.decode_limbs a = ok r ∧ Solidus416Core.FieldProofs.ValidRust r ∧
      Solidus416Core.FieldProofs.toNatRust r = bytesToNat a := by
  rw [decode_limbs_eq]
  exact Solidus416Core.FieldProofs.rust_from_bytes_mod_p_spec a

theorem value_eq_scalar (a : Limbs) :
    FieldArithmetic.value (fun i => a[i]!.val) 8 = Solidus416Core.FieldProofs.toNatRust a := by
  change _ = a[0]!.val + B * (a[1]!.val + B * (a[2]!.val + B * (a[3]!.val + B *
    (a[4]!.val + B * (a[5]!.val + B * (a[6]!.val + B * a[7]!.val))))))
  simp only [FieldArithmetic.value, B, Nat.reducePow, Nat.mul_add,
    Nat.zero_add]
  omega

private noncomputable def decodeOut (a : Bytes) : Limbs := Classical.choose (decode_limbs a)

private theorem decodeOut_spec (a : Bytes) :
    field.decode_limbs a = ok (decodeOut a) ∧ Solidus416Core.FieldProofs.ValidRust (decodeOut a) ∧
      Solidus416Core.FieldProofs.toNatRust (decodeOut a) = bytesToNat a :=
  Classical.choose_spec (decode_limbs a)

private theorem transpose_decode {w} (a : Array Bytes w) (out : Array Limbs w) (r : Packed w)
    (h : ∀ l < w.val, out[l]! = decodeOut a[l]!)
    (hp : ∀ l < w.val, ∀ i < 8, (r[i]!)[l]! = (out[l]!)[i]!) :
    Valid r ∧ ∀ l < w.val, laneField r l = residue (bytesToNat a[l]!) := by
  constructor
  · intro l hl i hi
    unfold laneDigit
    rw [hp l hl i hi, h l hl]
    exact (decodeOut_spec a[l]!).2.1 i hi
  · intro l hl
    unfold laneField laneDigit
    rw [FieldArithmetic.value_congr (b := fun i => (out[l]!)[i]!.val)
      (fun i hi => congrArg UScalar.val (hp l hl i hi)), value_eq_scalar, h l hl,
      (decodeOut_spec a[l]!).2.2]

local macro "packed_decode" "[" bytes:term "," width:term "," decode:ident ","
    scan:ident "," body:ident "," pack:term "]" : tactic =>
  `(tactic| (
    have loopSpec : ∃ out,
        $scan $bytes (Array.repeat $width field.ZERO) 0#usize = ok out ∧
          ∀ l < ($width : Usize).val, out[l]! = decodeOut ($bytes)[l]! := by
      unfold $scan
      apply array_write_loop_spec (fun (out,i) => $body $bytes out i) (fun out i => (out,i))
        (fun i => decodeOut ($bytes)[i]!)
      · intro out i hi
        have h8 : i.val < 8 := Nat.lt_of_lt_of_le hi (by decide)
        have hn := Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
        let j := Usize.ofNat (i.val + 1) hn
        have inc : i + 1#usize = ok j := next_index _ _ hn
        refine ⟨j, rfl, ?_⟩
        unfold $body
        simp only [show i < $width from hi, ite_true, index_ok _ i hi, bind_ok,
          (decodeOut_spec ($bytes)[i.val]!).1, update_ok _ i _ hi, inc]
      · intro out i hi
        unfold $body
        simp only [show ¬i < $width from Nat.not_lt.mpr hi, ite_false]
      · decide
      · exact fun j h => (Nat.not_lt_zero j h).elim
    obtain ⟨out, er, h⟩ := loopSpec
    obtain ⟨r, ep, hp⟩ := $pack out
    refine ⟨r, ?_, transpose_decode $bytes out r h hp⟩
    unfold $decode
    simp only [er, bind_ok, ep]))

theorem fe4_from_bytes (a : Array Bytes 4#usize) :
    ∃ r, field.Fe4.from_bytes_mod_p a = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = residue (bytesToNat a[l]!) := by
  packed_decode [a, 4#usize, field.Fe4.from_bytes_mod_p, field.Fe4.from_bytes_mod_p_loop,
    field.Fe4.from_bytes_mod_p_loop.body, FieldProofs.fe4_pack_limbs]

theorem fe8_from_bytes (a : Array Bytes 8#usize) :
    ∃ r, field.Fe8.from_bytes_mod_p a = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = residue (bytesToNat a[l]!) := by
  packed_decode [a, 8#usize, field.Fe8.from_bytes_mod_p, field.Fe8.from_bytes_mod_p_loop,
    field.Fe8.from_bytes_mod_p_loop.body, FieldProofs.fe8_pack_limbs]

/-! ### The two canonicalizers perform the same trial subtraction and selection. -/

private theorem loop_pair {S S₁ S₂ R₁ R₂ : Type}
    (body₁ : S₁ → Result (ControlFlow S₁ R₁)) (body₂ : S₂ → Result (ControlFlow S₂ R₂))
    (state₁ : S → Usize → S₁) (state₂ : S → Usize → S₂)
    (finish₁ : S → R₁) (finish₂ : S → R₂)
    (step : ∀ s i, i.val < 8 → ∃ t j, j.val = i.val + 1 ∧
      body₁ (state₁ s i) = ok (cont (state₁ t j)) ∧
      body₂ (state₂ s i) = ok (cont (state₂ t j)))
    (stop : ∀ s i, 8 ≤ i.val →
      body₁ (state₁ s i) = ok (done (finish₁ s)) ∧
      body₂ (state₂ s i) = ok (done (finish₂ s))) (s : S) :
    ∃ t, loop body₁ (state₁ s 0#usize) = ok (finish₁ t) ∧
      loop body₂ (state₂ s 0#usize) = ok (finish₂ t) := by
  have run (s : S) (i : Usize) (hi : i.val ≤ 8) :
      ∃ t, loop body₁ (state₁ s i) = ok (finish₁ t) ∧
        loop body₂ (state₂ s i) = ok (finish₂ t) := by
    generalize hm : 8 - i.val = m
    induction m generalizing s i with
    | zero =>
      obtain ⟨h₁,h₂⟩ := stop s i (by omega)
      exact ⟨s, loop_last h₁, loop_last h₂⟩
    | succ m ih =>
      obtain ⟨t,j,hj,h₁,h₂⟩ := step s i (by omega)
      obtain ⟨u,e₁,e₂⟩ := ih t j (by omega) (by omega)
      exact ⟨u, loop_next h₁ e₁, loop_next h₂ e₂⟩
  exact run s 0#usize (by decide)

private theorem selection_pair (a b : Limbs) (c : U8) :
    field.select_limbs a b c =
      solidus416.field.FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b c := by
  unfold field.select_limbs field.select_limbs_loop
    solidus416.field.FieldElement.Insts.SubtleConditionallySelectable.conditional_select
    solidus416.field.FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop
  rw [field.ZERO.eq_def, Aeneas.Std.bind_pure]
  obtain ⟨r, h₁, h₂⟩ := loop_pair
    (fun (out, i) => field.select_limbs_loop.body a b c out i)
    (fun (a,b,out,i) => solidus416.field.FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body c a b out i)
    (fun out i => (out,i)) (fun out i => (a,b,out,i)) id id
    (fun out i hi => by
      have h := Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let j := Usize.ofNat (i.val + 1) h
      have inc : i + 1#usize = ok j := next_index _ _ h
      have result : ∃ x, _root_.U64.Insts.SubtleConditionallySelectable.conditional_select
          a[i.val]! b[i.val]! c = ok x := by
        unfold _root_.U64.Insts.SubtleConditionallySelectable.conditional_select
        split <;> first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)
      obtain ⟨x, hx⟩ := result
      refine ⟨out.set i x, j, rfl, ?_, ?_⟩
      · simp only [field.select_limbs_loop.body, show i < 8#usize from hi, ite_true,
          index_ok a i hi, index_ok b i hi, bind_ok,
          solidus416_ifma.U64.Insts.SubtleConditionallySelectable.conditional_select,
          hx, update_ok out i x hi, inc]
      · simp only [solidus416.field.FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body, show i < 8#usize from hi, ite_true, index_ok a i hi,
          index_ok b i hi, bind_ok, hx, update_ok out i x hi, inc])
    (fun out i hi => by
      constructor
      · simp only [field.select_limbs_loop.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi,
          ite_false, id]
      · simp only [solidus416.field.FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false, id])
    (Array.repeat 8#usize 0#u64)
  exact h₁.trans h₂.symm

theorem select_limbs (a b : Limbs) (c : U8)
    (ha : Solidus416Core.FieldProofs.ValidRust a)
    (hb : Solidus416Core.FieldProofs.ValidRust b) :
    ∃ r, field.select_limbs a b c = ok r ∧ Solidus416Core.FieldProofs.ValidRust r ∧
      (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) := by
  rw [selection_pair]
  exact Solidus416Core.FieldProofs.rust_conditional_select_spec a b c ha hb

private theorem subtract_pair (a : Limbs) :
    ∃ d c, field.canonical_limbs_loop a field.ZERO 0#u64 0#usize = ok (d,c) ∧
      solidus416.field.FieldElement.subtract_modulus_loop a 0#u64
        (Array.repeat 8#usize 0#u64) 0#usize = ok (c,d) := by
  unfold field.canonical_limbs_loop solidus416.field.FieldElement.subtract_modulus_loop
  rw [field.ZERO.eq_def]
  have md : field.MODULUS = solidus416.field.MODULUS := by
    rw [field.MODULUS.eq_def, solidus416.field.MODULUS.eq_def, mask_eq]
  have both := loop_pair
    (fun (out,c,i) => field.canonical_limbs_loop.body a out c i)
    (fun (a,c,out,i) => solidus416.field.FieldElement.subtract_modulus_loop.body a c out i)
    (fun (out,c) i => (out,c,i)) (fun (out,c) i => (a,c,out,i)) id Prod.swap
    (fun (out,c) i hi => by
      have h := Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let j := Usize.ofNat (i.val + 1) h
      have inc : i + 1#usize = ok j := next_index _ _ h
      let m := (Array.make 8#usize [4503599627370495#u64, 4503599627370495#u64,
        4503599627370495#u64, 4503599627370495#u64, 4503599627370494#u64,
        4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64])
      have hm : solidus416.field.MODULUS = ok m := Solidus416Core.FieldProofs.modulus_ok
      let x := core.num.U64.wrapping_sub a[i.val]!
        (core.num.U64.wrapping_add m[i.val]! c)
      have ex : core.num.U64.wrapping_sub a[i.val]!
          (core.num.U64.wrapping_add m[i.val]! c) = x := rfl
      let b : U64 := UScalar.mk (x.bv >>> (63 : Nat))
      have sh : x >>> 63#i32 = ok b := by
        change UScalar.shiftRight_IScalar x 63#i32 = _
        simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight,
          show (63#i32 : I32).toNat = 63 by decide, show (63#i32 : I32).val ≥ 0 by decide,
          show 63 < UScalarTy.U64.numBits by decide, ite_true]
        rfl
      let y := x &&& 4503599627370495#u64
      refine ⟨(out.set i y,b), j, rfl, ?_, ?_⟩
      · simp only [field.canonical_limbs_loop.body, show i < 8#usize from hi, ite_true, bind_ok,
          index_ok a i hi, md, hm, index_ok m i hi, lift, ex,
          sh, mask_eq, Solidus416Core.FieldProofs.mask_ok, update_ok out i (x &&& 4503599627370495#u64) hi, inc]
        rfl
      · simp only [solidus416.field.FieldElement.subtract_modulus_loop.body,
          show i < 8#usize from hi, ite_true, bind_ok, index_ok a i hi, hm, index_ok m i hi,
          lift, ex, sh, Solidus416Core.FieldProofs.mask_ok,
          update_ok out i (x &&& 4503599627370495#u64) hi, inc]
        rfl)
    (fun (out,c) i hi => by
      simp only [field.canonical_limbs_loop.body, solidus416.field.FieldElement.subtract_modulus_loop.body,
        show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false, id, Prod.swap, and_self])
    ((Array.repeat 8#usize 0#u64), 0#u64)
  obtain ⟨⟨d,c⟩, h₁, h₂⟩ := both
  exact ⟨d,c,h₁,h₂⟩

theorem canonical_limbs_eq (a : Limbs) :
    field.canonical_limbs a = solidus416.field.FieldElement.canonical a := by
  obtain ⟨d,c,h₁,h₂⟩ := subtract_pair a
  simp only [field.canonical_limbs, solidus416.field.FieldElement.canonical,
    solidus416.field.FieldElement.subtract_modulus, h₁, h₂, bind_ok, lift,
    solidus416_ifma.subtle.Choice.Insts.CoreConvertFromU8.from,
    _root_.subtle.Choice.Insts.CoreConvertFromU8.from]
  change field.select_limbs d a (UScalar.cast .U8 c) =
    Std.bind (ok (d, UScalar.cast .U8 c)) (fun (u,b) =>
      solidus416.field.FieldElement.Insts.SubtleConditionallySelectable.conditional_select u a b)
  rw [bind_ok]
  exact selection_pair _ _ _

theorem canonical_limbs (a : Limbs) (ha : Solidus416Core.FieldProofs.ValidRust a) :
    ∃ r, field.canonical_limbs a = ok r ∧ Solidus416Core.FieldProofs.ValidRust r ∧
      Solidus416Core.FieldProofs.toNatRust r < Solidus416Math.p ∧
      Solidus416Core.FieldProofs.toNatRust r = Solidus416Core.FieldProofs.toNatRust a % Solidus416Math.p := by
  rw [canonical_limbs_eq]
  exact Solidus416Core.FieldProofs.rust_canonical_spec a ha

private theorem encode_limbs_eq (a : Limbs) :
    field.encode_limbs a =
      solidus416.field.FieldElement.to_bytes_loop0 a (Array.repeat 52#usize 0#u8) 0#usize := rfl

theorem canonical_encoding (a : Limbs) :
    (do
      let r ← field.canonical_limbs a
      field.encode_limbs r) = solidus416.field.FieldElement.to_bytes a := by
  unfold solidus416.field.FieldElement.to_bytes
  simp only [canonical_limbs_eq, encode_limbs_eq]

theorem encode_limbs (a : Limbs) (ha : Solidus416Core.FieldProofs.ValidRust a)
    (hlt : Solidus416Core.FieldProofs.toNatRust a < Solidus416Math.p) :
    ∃ r, field.encode_limbs a = ok r ∧ bytesToNat r = Solidus416Core.FieldProofs.toNatRust a := by
  obtain ⟨canon, hcanon, hv, _, hvalue⟩ := canonical_limbs a ha
  have eq : canon = a :=
    Solidus416Core.FieldProofs.canonical_digits hv ha (hvalue.trans (Nat.mod_eq_of_lt hlt))
  subst canon
  obtain ⟨r, er, hr⟩ := Solidus416Core.FieldProofs.rust_to_bytes_spec a ha
  have e := canonical_encoding a
  rw [hcanon, bind_ok] at e
  change bytesToNat r = Solidus416Core.FieldProofs.toNatRust a % Solidus416Math.p at hr
  exact ⟨r, e.trans er, hr.trans (Nat.mod_eq_of_lt hlt)⟩

/-! ### Reusing the scalar MIR proof for intra-point arithmetic -/

private theorem carry_limbs_eq (a : Limbs) :
    field.carry_reduce_limbs a = solidus416.field.FieldElement.carry_reduce_u64 a := by
  have shift (x : U64) : x >>> 52#i32 = x >>> solidus416.field.LIMB_BITS := by
    unfold solidus416.field.LIMB_BITS
    rfl
  simp only [field.carry_reduce_limbs, solidus416.field.FieldElement.carry_reduce_u64,
    field.carry_reduce_limbs_loop0, solidus416.field.FieldElement.carry_reduce_u64_loop0,
    field.carry_reduce_limbs_loop1, solidus416.field.FieldElement.carry_reduce_u64_loop1,
    field.carry_reduce_limbs_loop0.body, solidus416.field.FieldElement.carry_reduce_u64_loop0.body,
    field.carry_reduce_limbs_loop1.body, solidus416.field.FieldElement.carry_reduce_u64_loop1.body,
    mask_eq, shift, Aeneas.Std.bind_pure]

theorem add_limbs_eq (a b : Limbs) :
    field.add_limbs a b = solidus416.field.FieldElement.add a b := by
  unfold field.add_limbs solidus416.field.FieldElement.add
    field.add_limbs_loop solidus416.field.FieldElement.add_loop
  rw [field.ZERO.eq_def]
  obtain ⟨r, h₁, h₂⟩ := loop_pair
    (fun (out,i) => field.add_limbs_loop.body a b out i)
    (fun (a,b,out,i) => solidus416.field.FieldElement.add_loop.body a b out i)
    (fun out i => (out,i)) (fun out i => (a,b,out,i)) id id
    (fun out i hi => by
      have h := Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let j := Usize.ofNat (i.val + 1) h
      have inc : i + 1#usize = ok j := next_index _ _ h
      let x := core.num.U64.wrapping_add a[i.val]! b[i.val]!
      refine ⟨out.set i x,j,rfl,?_ ,?_⟩
      · simp only [field.add_limbs_loop.body, show i < 8#usize from hi, ite_true, bind_ok,
          index_ok a i hi, index_ok b i hi, lift, update_ok out i (core.num.U64.wrapping_add
            a[i.val]! b[i.val]!) hi, inc]
        rfl
      · simp only [solidus416.field.FieldElement.add_loop.body, show i < 8#usize from hi,
          ite_true, bind_ok, index_ok a i hi, index_ok b i hi, lift,
          update_ok out i (core.num.U64.wrapping_add a[i.val]! b[i.val]!) hi, inc]
        rfl)
    (fun out i hi => by
      simp only [field.add_limbs_loop.body, solidus416.field.FieldElement.add_loop.body,
        show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false, id, and_self])
    (Array.repeat 8#usize 0#u64)
  calc
    _ = field.carry_reduce_limbs r :=
      (congrArg (fun op => Std.bind op field.carry_reduce_limbs) h₁).trans (bind_ok _ _)
    _ = solidus416.field.FieldElement.carry_reduce_u64 r := carry_limbs_eq r
    _ = _ := ((congrArg (fun op => Std.bind op solidus416.field.FieldElement.carry_reduce_u64)
      h₂).trans (bind_ok _ _)).symm

theorem add_limbs (a b : Limbs) (ha : Solidus416Core.FieldProofs.ValidRust a)
    (hb : Solidus416Core.FieldProofs.ValidRust b) :
    ∃ r, field.add_limbs a b = ok r ∧ Solidus416Core.FieldProofs.ValidRust r ∧
      Solidus416Core.FieldProofs.toField r =
        Solidus416Core.FieldProofs.toField a + Solidus416Core.FieldProofs.toField b := by
  rw [add_limbs_eq]
  exact Solidus416Core.FieldProofs.rust_add_spec a b ha hb

private theorem encodeLane (a : Limbs) (ha : Solidus416Core.FieldProofs.ValidRust a) :
    ∃ out : Limbs × Bytes, field.canonical_limbs a = ok out.1 ∧
      field.encode_limbs out.1 = ok out.2 ∧
      bytesToNat out.2 = (Solidus416Core.FieldProofs.toField a).val := by
  obtain ⟨c, ec, hc, hlt, hv⟩ := canonical_limbs a ha
  obtain ⟨r, er, hr⟩ := encode_limbs c hc hlt
  exact ⟨(c,r), ec, er, hr.trans hv⟩

private theorem unpack_valid {w} (a : Packed w) (inLanes : Array Limbs w) (ha : Valid a)
    (hu : ∀ l < w.val, ∀ i < 8, (inLanes[l]!)[i]! = (a[i]!)[l]!)
    (l : Nat) (hl : l < w.val) :
    Solidus416Core.FieldProofs.ValidRust inLanes[l]! := by
  intro i hi
  rw [hu l hl i hi]
  exact ha l hl i hi

private theorem unpack_field {w} (a : Packed w) (inLanes : Array Limbs w)
    (hu : ∀ l < w.val, ∀ i < 8, (inLanes[l]!)[i]! = (a[i]!)[l]!)
    (l : Nat) (hl : l < w.val) :
    laneField a l = Solidus416Core.FieldProofs.toField inLanes[l]! := by
  unfold laneField laneDigit Solidus416Core.FieldProofs.toField
  rw [FieldArithmetic.value_congr
    (b := fun i => (inLanes[l]!)[i]!.val) (fun i hi => congrArg UScalar.val (hu l hl i hi).symm),
    value_eq_scalar]

theorem fe4_pack_limbs_field (a : Array Limbs 4#usize)
    (ha : ∀ l < 4, Solidus416Core.FieldProofs.ValidRust a[l]!) :
    ∃ r, field.Fe4.pack_limbs a = ok r ∧ Valid r ∧
      ∀ l < 4, laneField r l = Solidus416Core.FieldProofs.toField a[l]! := by
  obtain ⟨r, er, hr⟩ := FieldProofs.fe4_pack_limbs a
  refine ⟨r, er, ?_, unpack_field r a (fun l hl i hi => (hr l hl i hi).symm)⟩
  intro l hl i hi
  unfold laneDigit
  rw [hr l hl i hi]
  exact ha l hl i hi

theorem fe4_unpack_field (a : field.Fe4) (ha : Valid a) :
    ∃ r, field.Fe4.unpack a = ok r ∧ (∀ l < 4, Solidus416Core.FieldProofs.ValidRust r[l]!) ∧
      ∀ l < 4, Solidus416Core.FieldProofs.toField r[l]! = laneField a l := by
  obtain ⟨r, er, hr⟩ := FieldProofs.fe4_unpack a
  exact ⟨r, er, unpack_valid a r ha hr, fun l hl => (unpack_field a r hr l hl).symm⟩



theorem fe8_pack_limbs_field (a : Array Limbs 8#usize)
    (ha : ∀ l < 8, Solidus416Core.FieldProofs.ValidRust a[l]!) :
    ∃ r, field.Fe8.pack_limbs a = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = Solidus416Core.FieldProofs.toField a[l]! := by
  obtain ⟨r, er, hr⟩ := FieldProofs.fe8_pack_limbs a
  refine ⟨r, er, ?_, unpack_field r a (fun l hl i hi => (hr l hl i hi).symm)⟩
  intro l hl i hi
  unfold laneDigit
  rw [hr l hl i hi]
  exact ha l hl i hi

theorem fe8_unpack_field (a : field.Fe8) (ha : Valid a) :
    ∃ r, field.Fe8.unpack a = ok r ∧ (∀ l < 8, Solidus416Core.FieldProofs.ValidRust r[l]!) ∧
      ∀ l < 8, Solidus416Core.FieldProofs.toField r[l]! = laneField a l := by
  obtain ⟨r, er, hr⟩ := FieldProofs.fe8_unpack a
  exact ⟨r, er, unpack_valid a r ha hr, fun l hl => (unpack_field a r hr l hl).symm⟩

private theorem masked_pack {w} (a : Array Limbs w) (r : Packed w)
    (hr : ∀ l < w.val, ∀ i < 8, laneDigit r l i = (a[l]!)[i]!.val % B) :
    Valid r ∧ ∀ l < w.val, Solidus416Core.FieldProofs.ValidRust a[l]! →
      laneField r l = Solidus416Core.FieldProofs.toField a[l]! := by
  refine ⟨fun l hl i hi => ?_, fun l hl ha => ?_⟩
  · rw [hr l hl i hi]
    exact Nat.mod_lt _ (by decide)
  · unfold laneField Solidus416Core.FieldProofs.toField
    rw [FieldArithmetic.value_congr (b := fun i => (a[l]!)[i]!.val)
      (fun i hi => (hr l hl i hi).trans (Nat.mod_eq_of_lt (ha i hi))), value_eq_scalar]

theorem fe4_pack_field (a : Array Limbs 4#usize) :
    ∃ r, field.Fe4.pack a = ok r ∧ Valid r ∧
      ∀ l < 4, Solidus416Core.FieldProofs.ValidRust a[l]! →
        laneField r l = Solidus416Core.FieldProofs.toField a[l]! := by
  obtain ⟨r,er,hr⟩ := FieldProofs.fe4_pack a
  exact ⟨r,er,masked_pack a r hr⟩

theorem fe8_pack_field (a : Array Limbs 8#usize) :
    ∃ r, field.Fe8.pack a = ok r ∧ Valid r ∧
      ∀ l < 8, Solidus416Core.FieldProofs.ValidRust a[l]! →
        laneField r l = Solidus416Core.FieldProofs.toField a[l]! := by
  obtain ⟨r,er,hr⟩ := FieldProofs.fe8_pack a
  exact ⟨r,er,masked_pack a r hr⟩

private theorem fe8_splat_digits (a : Limbs) :
    ∃ r, field.Fe8.splat a = ok r ∧ ∀ l < 8, ∀ i < 8, laneDigit r l i = a[i]!.val := by
  let row (i : Nat) := Array.repeat 8#usize a[i]!
  let r : field.Fe8 := Array.make 8#usize [row 0, row 1, row 2, row 3, row 4, row 5, row 6, row 7]
  refine ⟨r, ?_, fun l hl i hi => ?_⟩
  · simp (disch := decide) only [field.Fe8.splat, simd.Vec8.splat, index_ok a, bind_ok]
    rfl
  · have read : r[i]! = row i := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals rfl
    unfold laneDigit
    rw [read]
    exact congrArg UScalar.val (Solidus416Core.FieldProofs.read_repeat (a[i]!) l hl)

theorem fe8_splat (a : Limbs) (ha : Solidus416Core.FieldProofs.ValidRust a) :
    ∃ r, field.Fe8.splat a = ok r ∧ Valid r ∧
      ∀ l < 8, laneField r l = Solidus416Core.FieldProofs.toField a := by
  obtain ⟨r, er, hr⟩ := fe8_splat_digits a
  refine ⟨r, er, fun l hl i hi => (hr l hl i hi).symm ▸ ha i hi, ?_⟩
  intro l hl
  unfold laneField Solidus416Core.FieldProofs.toField
  rw [FieldArithmetic.value_congr (hr l hl), value_eq_scalar]

noncomputable section

local macro "packed_encode" "[" input:term "," valid:term "," width:term "," encode:ident ","
    scan:ident "," body:ident "," unpack:term "]" : tactic =>
  `(tactic| (
    classical
    obtain ⟨inLanes, eu, hu⟩ := $unpack $input
    let encoded (l : Nat) (hl : l < ($width : Usize).val) :=
      Classical.choose (encodeLane inLanes[l]! (unpack_valid $input inLanes $valid hu l hl))
    have spec (l : Nat) (hl : l < ($width : Usize).val) :
        field.canonical_limbs inLanes[l]! = ok (encoded l hl).1 ∧
          field.encode_limbs (encoded l hl).1 = ok (encoded l hl).2 ∧
          bytesToNat (encoded l hl).2 = (laneField $input l).val := by
      rw [unpack_field $input inLanes hu l hl]
      exact Classical.choose_spec (encodeLane inLanes[l]!
        (unpack_valid $input inLanes $valid hu l hl))
    let f (l : Nat) : Bytes := if h : l < ($width : Usize).val then (encoded l h).2
      else Array.repeat 52#usize 0#u8
    have ef (l : Nat) (hl : l < ($width : Usize).val) : f l = (encoded l hl).2 := by
      simp only [f, dite_eq_left hl]
    have loopSpec : ∃ out,
        $scan inLanes (Array.repeat $width (Array.repeat 52#usize 0#u8)) 0#usize = ok out ∧
          ∀ l < ($width : Usize).val, out[l]! = f l := by
      unfold $scan
      apply array_write_loop_spec (fun (out,i) => $body inLanes out i) (fun out i => (out,i)) f
      · intro out i hi
        have h8 : i.val < 8 := Nat.lt_of_lt_of_le hi (by decide)
        have hn := Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
        let j := Usize.ofNat (i.val + 1) hn
        have inc : i + 1#usize = ok j := next_index _ _ hn
        obtain ⟨ec, eb, _⟩ := spec i.val hi
        have u : Array.update out i (encoded i.val hi).2 =
            ok (out.set i (f i.val)) := by
          rw [ef i.val hi]
          exact update_ok out i _ hi
        refine ⟨j, rfl, ?_⟩
        unfold $body
        simp only [show i < $width from hi, ite_true, index_ok inLanes i hi,
          ec, eb, u, inc, bind_ok]
      · intro out i hi
        unfold $body
        simp only [show ¬i < $width from Nat.not_lt.mpr hi, ite_false]
      · decide
      · exact fun j h => (Nat.not_lt_zero j h).elim
    obtain ⟨out, er, hv⟩ := loopSpec
    refine ⟨out, ?_, fun l hl => ?_⟩
    · unfold $encode
      simp only [eu, er, bind_ok]
    · rw [hv l hl, ef l hl, (spec l hl).2.2]))

theorem fe4_to_bytes (a : field.Fe4) (ha : Valid a) :
    ∃ out, field.Fe4.to_bytes a = ok out ∧ ∀ l < 4, bytesToNat out[l]! = (laneField a l).val := by
  packed_encode [a, ha, 4#usize, field.Fe4.to_bytes, field.Fe4.to_bytes_loop,
    field.Fe4.to_bytes_loop.body, FieldProofs.fe4_unpack]

theorem fe8_to_bytes (a : field.Fe8) (ha : Valid a) :
    ∃ out, field.Fe8.to_bytes a = ok out ∧ ∀ l < 8, bytesToNat out[l]! = (laneField a l).val := by
  packed_encode [a, ha, 8#usize, field.Fe8.to_bytes, field.Fe8.to_bytes_loop,
    field.Fe8.to_bytes_loop.body, FieldProofs.fe8_unpack]

end

theorem sub_limbs_eq (a b : Limbs) :
    field.sub_limbs a b = solidus416.field.FieldElement.sub a b := by
  unfold field.sub_limbs solidus416.field.FieldElement.sub
    field.sub_limbs_loop solidus416.field.FieldElement.sub_loop
  rw [field.ZERO.eq_def]
  let m : Limbs := Array.make 8#usize [
    4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64,
    4503599627370494#u64, 4503599627370495#u64, 4503599627370495#u64, 4503599627370495#u64]
  have hm : solidus416.field.MODULUS = ok m := Solidus416Core.FieldProofs.modulus_ok
  have hm' : field.MODULUS = ok m := by
    rw [field.MODULUS.eq_def, mask_eq, Solidus416Core.FieldProofs.mask_ok, bind_ok]
    change Std.bind (ok 4503599627370494#u64) _ = _
    rw [bind_ok]
  have mb (i : Nat) (hi : i < 8) : m[i]!.val * 2 < 2^64 := by
    have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨r, h₁, h₂⟩ := loop_pair
    (fun (out,i) => field.sub_limbs_loop.body a b out i)
    (fun (a,b,out,i) => solidus416.field.FieldElement.sub_loop.body a b out i)
    (fun out i => (out,i)) (fun out i => (a,b,out,i)) id id
    (fun out i hi => by
      have h := Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let j := Usize.ofNat (i.val + 1) h
      have inc : i + 1#usize = ok j := next_index _ _ h
      let bias : U64 := UScalar.ofNatCore (m[i.val]!.val * 2) (mb i.val hi)
      have es : m[i.val]! <<< 1#i32 = ok bias :=
        Solidus416Core.FieldProofs.shl_one_exact _ (by decide) (mb i.val hi)
      have em : 2#u64 * m[i.val]! = ok bias := by
        have ht : (2#u64 : U64).val * m[i.val]!.val < 2^UScalarTy.U64.numBits := by
          change 2 * m[i.val]!.val < 2^64
          rw [Nat.mul_comm]
          exact mb i.val hi
        rw [Solidus416Core.FieldProofs.mul_ok _ _ ht]
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        exact Nat.mul_comm _ _
      let x := core.num.U64.wrapping_sub (core.num.U64.wrapping_add a[i.val]! bias) b[i.val]!
      have ex : Array.update out i
          (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a[i.val]! bias) b[i.val]!) =
          ok (out.set i x) := update_ok out i x hi
      refine ⟨out.set i x,j,rfl,?_,?_⟩
      · simp only [field.sub_limbs_loop.body, show i < 8#usize from hi, ite_true, bind_ok,
          index_ok a i hi, hm', index_ok m i hi, em, index_ok b i hi, lift, ex, inc]
      · simp only [solidus416.field.FieldElement.sub_loop.body, show i < 8#usize from hi, ite_true,
          bind_ok, index_ok a i hi, hm, index_ok m i hi, es, index_ok b i hi, lift, ex, inc])
    (fun out i hi => by
      simp only [field.sub_limbs_loop.body, solidus416.field.FieldElement.sub_loop.body,
        show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false, id, and_self])
    (Array.repeat 8#usize 0#u64)
  calc
    _ = field.carry_reduce_limbs r :=
      (congrArg (fun op => Std.bind op field.carry_reduce_limbs) h₁).trans (bind_ok _ _)
    _ = solidus416.field.FieldElement.carry_reduce_u64 r := carry_limbs_eq r
    _ = _ := ((congrArg (fun op => Std.bind op solidus416.field.FieldElement.carry_reduce_u64)
      h₂).trans (bind_ok _ _)).symm

theorem sub_limbs (a b : Limbs) (ha : Solidus416Core.FieldProofs.ValidRust a)
    (hb : Solidus416Core.FieldProofs.ValidRust b) :
    ∃ r, field.sub_limbs a b = ok r ∧ Solidus416Core.FieldProofs.ValidRust r ∧
      Solidus416Core.FieldProofs.toField r =
        Solidus416Core.FieldProofs.toField a - Solidus416Core.FieldProofs.toField b := by
  rw [sub_limbs_eq]
  exact Solidus416Core.FieldProofs.rust_sub_spec a b ha hb


/-! ### Intra-point multiplication by a word -/

open Solidus416Core.FieldProofs (ValidRust toField read_set)


/-! ### Carry propagation in a single array of limbs -/

private abbrev CarryState := Limbs × U64 × Usize

private def limbSum (x c : U64) : U64 := UScalar.wrapping_add x c

private def limbLow (x : U64) : U64 := x &&& 4503599627370495#u64

private def limbHigh (x : U64) : U64 := ⟨x.bv >>> (52 : Nat)⟩

private theorem limb_sum_val (x c : U64) (hc : x.val+c.val < 2^64) :
    (limbSum x c).val = x.val+c.val := by
  rw [limbSum, UScalar.wrapping_add_val_eq, UScalar.size_def, UScalarTy.U64_numBits_eq]
  exact Nat.mod_eq_of_lt hc

private theorem limb_low_val (x : U64) : (limbLow x).val = x.val % B := by
  change x.val &&& (2^52-1) = x.val % 2^52
  exact Nat.and_two_pow_sub_one_eq_mod ..

private theorem limb_shift (x : U64) : x >>> 52#i32 = ok (limbHigh x) := by
  change UScalar.shiftRight_IScalar x 52#i32 = _
  simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight,
    show (52#i32).val ≥ 0 by decide, show (52#i32).toNat = 52 by decide,
    show 52 < UScalarTy.U64.numBits by decide, ite_true]
  rfl

private theorem limb_scan {R : Type} (a : Limbs) (ha : ∀ i < 8, a[i]!.val < 2^61)
    (body : CarryState → Result (ControlFlow CarryState R)) (finish : Limbs → U64 → R)
    (step : ∀ (r : Limbs) (c : U64) (i : Usize), i.val < 8 →
      let sum := limbSum r[i.val]! c
      ∃ j : Usize, j.val = i.val+1 ∧
        body (r,c,i) = ok (cont (r.set i (limbLow sum), limbHigh sum, j)))
    (stop : ∀ r c (i : Usize), 8 ≤ i.val → body (r,c,i) = ok (done (finish r c))) :
    ∃ r c, loop body (a,0#u64,0#usize) = ok (finish r c) ∧
      (∀ i < 8, r[i]!.val = FieldArithmetic.digit (fun j => a[j]!.val) i) ∧
      c.val = FieldArithmetic.carry (fun j => a[j]!.val) 8 := by
  let f (i : Nat) := a[i]!.val
  have run (r : Limbs) (c : U64) (i : Usize) (hi : i.val ≤ 8)
      (hc : c.val = FieldArithmetic.carry f i.val) (bc : c.val < 1024)
      (before : ∀ n < i.val, r[n]!.val = FieldArithmetic.digit f n)
      (after : ∀ n < 8, i.val ≤ n → r[n]! = a[n]!) :
      ∃ out top, loop body (r,c,i) = ok (finish out top) ∧
        (∀ n < 8, out[n]!.val = FieldArithmetic.digit f n) ∧
        top.val = FieldArithmetic.carry f 8 := by
    generalize h : 8 - i.val = fuel
    induction fuel generalizing r c i with
    | zero =>
      have eq : i.val = 8 := by omega
      exact ⟨r,c,loop_last (stop r c i (by omega)), by simpa only [eq] using before,
        by simpa only [eq] using hc⟩
    | succ fuel ih =>
      have hi' : i.val < 8 := by omega
      obtain ⟨j, hj, hs⟩ := step r c i hi'
      let wide := limbSum r[i.val]! c
      have hw : wide.val = f i.val + c.val := by
        unfold wide
        rw [after i.val hi' (Nat.le_refl _)]
        apply limb_sum_val
        have hv := ha i.val hi'
        omega
      have bv : (limbHigh wide).val < 1024 := by
        rw [show (limbHigh wide).val = wide.val / B from Solidus416Core.FieldProofs.shifted_val _ _,
          hw]
        have hv : f i.val < 2^61 := ha i.val hi'
        simp only [B, Nat.reducePow]
        omega
      have carryNext : (limbHigh wide).val = FieldArithmetic.carry f j.val := by
        rw [show (limbHigh wide).val = wide.val / B from Solidus416Core.FieldProofs.shifted_val _ _,
          hw, hc, hj, FieldArithmetic.carry]
      obtain ⟨out,top,er,hr,ht⟩ := ih (r.set i (limbLow wide)) (limbHigh wide) j (by omega)
        carryNext bv (fun n hn => by
          by_cases e : i.val = n
          · rw [Solidus416Core.FieldProofs.read_set r i _ n e (show n < 8 by omega), ← e,
              limb_low_val, hw, hc]
            rfl
          · rw [Array.getElem!_Nat_set_ne _ _ _ _ e]
            exact before n (by omega))
        (fun n hn hge => by
          rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : i.val ≠ n)]
          exact after n hn (by omega)) (by omega)
      exact ⟨out,top,loop_next hs er,hr,ht⟩
  exact run a 0#u64 0#usize (by decide) rfl (by decide)
    (fun n hn => (Nat.not_lt_zero n hn).elim) (fun _ _ _ => rfl)

local macro "limb_scan_step" body:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
    intro r c i hi
    have fit := Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
    let j := Usize.ofNat (i.val+1) fit
    have hj : i + 1#usize = ok j := next_index _ _ fit
    refine ⟨j, rfl, ?_⟩
    simp only [$body, show i < 8#usize from hi, ite_true, index_ok r i hi, bind_ok,
      lift, core.num.U64.wrapping_add, limb_shift, hj, limbSum, limbLow, update_ok r i _ hi]))

private theorem limb_scan_first (a : Limbs) (ha : ∀ i < 8, a[i]!.val < 2^61) :
    ∃ r c, field.carry_reduce_limbs_loop0 4503599627370495#u64 a 0#u64 0#usize = ok (r,c) ∧
      (∀ i < 8, r[i]!.val = FieldArithmetic.digit (fun j => a[j]!.val) i) ∧
      c.val = FieldArithmetic.carry (fun j => a[j]!.val) 8 := by
  unfold field.carry_reduce_limbs_loop0
  apply limb_scan a ha (fun (r,c,i) => field.carry_reduce_limbs_loop0.body 4503599627370495#u64 r c i)
    (fun r c => (r,c))
  · limb_scan_step field.carry_reduce_limbs_loop0.body
  · intro r c i hi
    simp only [field.carry_reduce_limbs_loop0.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false]

private theorem limb_scan_second (a : Limbs) (ha : ∀ i < 8, a[i]!.val < 2^61) :
    ∃ r, field.carry_reduce_limbs_loop1 4503599627370495#u64 a 0#u64 0#usize = ok r ∧
      ∀ i < 8, r[i]!.val = FieldArithmetic.digit (fun j => a[j]!.val) i := by
  unfold field.carry_reduce_limbs_loop1
  obtain ⟨r,c,er,hr,_⟩ := limb_scan a ha
    (fun (r,c,i) => field.carry_reduce_limbs_loop1.body 4503599627370495#u64 r c i)
    (fun r _ => r)
    (by limb_scan_step field.carry_reduce_limbs_loop1.body)
    (fun r c i hi => by simp only [field.carry_reduce_limbs_loop1.body,
      show ¬ i < 8#usize from Nat.not_lt.mpr hi, ite_false])
  exact ⟨r,er,hr⟩

private def limbFold (a : Limbs) (c : U64) : Limbs :=
  (a.set 0#usize (limbSum a[0]! c)).set 4#usize (limbSum a[4]! c)

private theorem limbFold_val (a : Limbs) (c : U64)
    (i : Nat) (hi : i < 8) (hb : ∀ j < 8, a[j]!.val+c.val < 2^64) :
    (limbFold a c)[i]!.val = FieldArithmetic.fold (fun j => a[j]!.val) c.val i := by
  unfold limbFold FieldArithmetic.fold
  by_cases h0 : i = 0
  · subst i
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (by decide : (4#usize : Usize).val ≠ 0),
      read_set _ _ _ 0 rfl (by decide), limb_sum_val _ _ (hb 0 (by decide))]
    rfl
  · by_cases h4 : i = 4
    · subst i
      rw [read_set _ _ _ 4 rfl (by decide), limb_sum_val _ _ (hb 4 (by decide))]
      rfl
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ (show (4#usize : Usize).val ≠ i from Ne.symm h4),
        Array.getElem!_Nat_set_ne _ _ _ _ (show (0#usize : Usize).val ≠ i from Ne.symm h0),
        ite_eq_right (show ¬ (i = 0 ∨ i = 4) from fun h => h.elim h0 h4), Nat.add_zero]

private theorem limbFold_run {T : Type} (a : Limbs) (c : U64) (f : Limbs → Result T) :
    (do
      let x ← a.index_usize 0#usize
      let u ← a.update 0#usize (limbSum x c)
      let y ← u.index_usize 4#usize
      let v ← u.update 4#usize (limbSum y c)
      f v) = f (limbFold a c) := by
  let u := a.set 0#usize (limbSum a[0]! c)
  have read : u[(4#usize : Usize).val]! = a[4]! :=
    Array.getElem!_Nat_set_ne a 0#usize 4 _ (by decide)
  simp only [index_ok a 0#usize (by decide), bind_ok, update_ok a 0#usize _ (by decide)]
  change (do
    let y ← u.index_usize 4#usize
    let v ← u.update 4#usize (limbSum y c)
    f v) = _
  simp only [Aeneas.Std.bind_tc_eq, index_ok u 4#usize (by decide), bind_ok, read,
    update_ok u 4#usize _ (by decide)]
  rfl

private theorem scalar_carry_reduce (a : Limbs) (ha : ∀ i < 8, a[i]!.val < 2^60) :
    ∃ r, field.carry_reduce_limbs a = ok r ∧ ValidRust r ∧ toField r = toField a := by
  let f (i : Nat) := a[i]!.val
  let c := limbHigh a[7]!
  let clipped := a.set 7#usize (limbLow a[7]!)
  let pre := limbFold clipped c
  have cv : c.val = f 7 / B := Solidus416Core.FieldProofs.shifted_val _ _
  have clip (i : Nat) (hi : i < 8) :
      clipped[i]!.val = if i = 7 then f i % B else f i := by
    unfold clipped
    by_cases h : i = 7
    · subst i
      rw [read_set a 7#usize (limbLow a[7]!) 7 rfl hi, limb_low_val, ite_eq_left rfl]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ (show (7#usize : Usize).val ≠ i from Ne.symm h),
        ite_eq_right h]
  have pv (i : Nat) (hi : i < 8) : pre[i]!.val = FieldArithmetic.preFold f i := by
    rw [limbFold_val _ _ i hi, FieldArithmetic.fold, clip i hi, cv]
    · rfl
    · intro j hj
      rw [clip j hj, cv]
      have h7 : f 7 < 2^60 := ha 7 (by decide)
      have h : f j < 2^60 := ha j hj
      have hm := Nat.mod_lt (f j) (show 0 < B by decide)
      simp only [B, Nat.reducePow] at *
      split <;> omega
  obtain ⟨mid,carry,em,dm,cm⟩ := limb_scan_first pre (fun i hi =>
    pv i hi ▸ (FieldArithmetic.preFold_bound f ha).1 i hi)
  have dm' (i : Nat) (hi : i < 8) :
      mid[i]!.val = FieldArithmetic.digit (FieldArithmetic.preFold f) i :=
    (dm i hi).trans (FieldArithmetic.digit_congr (fun j hj => pv j (by omega)))
  have cm' : carry.val = FieldArithmetic.carry (FieldArithmetic.preFold f) 8 :=
    cm.trans (FieldArithmetic.carry_congr pv)
  let second := limbFold mid carry
  have sv (i : Nat) (hi : i < 8) : second[i]!.val = FieldArithmetic.secondPass f i := by
    rw [limbFold_val _ _ i hi, FieldArithmetic.fold, dm' i hi, cm']
    · rfl
    · intro j hj
      rw [dm' j hj, cm']
      have h := FieldArithmetic.digit_lt (FieldArithmetic.preFold f) j
      have hb := FieldArithmetic.first_carry_le_one f ha
      simp only [B, Nat.reducePow] at h
      omega
  obtain ⟨r, er, dr⟩ := limb_scan_second second (fun i hi => by
    rw [sv i hi, FieldArithmetic.secondPass, FieldArithmetic.fold]
    have h := FieldArithmetic.digit_lt (FieldArithmetic.preFold f) i
    have hc := FieldArithmetic.first_carry_le_one f ha
    simp only [B, Nat.reducePow] at h
    split <;> omega)
  have digit (i : Nat) (hi : i < 8) :
      r[i]!.val = FieldArithmetic.digit (FieldArithmetic.secondPass f) i :=
    (dr i hi).trans (FieldArithmetic.digit_congr (fun j hj => sv j (by omega)))
  refine ⟨r, ?_, fun i hi => digit i hi ▸ FieldArithmetic.digit_lt _ _, ?_⟩
  · have mask : field.MASK = ok 4503599627370495#u64 := by
      rw [mask_eq, Solidus416Core.FieldProofs.mask_ok]
    let afterFold (v : Limbs) : Result Limbs := do
      let (m,k) ← field.carry_reduce_limbs_loop0 4503599627370495#u64 v 0#u64 0#usize
      let x ← m.index_usize 0#usize
      let u ← m.update 0#usize (limbSum x k)
      let y ← u.index_usize 4#usize
      let n ← u.update 4#usize (limbSum y k)
      field.carry_reduce_limbs_loop1 4503599627370495#u64 n 0#u64 0#usize
    unfold field.carry_reduce_limbs
    simp only [index_ok a 7#usize (by decide), limb_shift, mask, lift, bind_ok,
      update_ok a 7#usize _ (by decide)]
    change (do
      let x ← clipped.index_usize 0#usize
      let u ← clipped.update 0#usize (limbSum x c)
      let y ← u.index_usize 4#usize
      let v ← u.update 4#usize (limbSum y c)
      afterFold v) = _
    refine (limbFold_run clipped c afterFold).trans ?_
    unfold afterFold
    change Std.bind (field.carry_reduce_limbs_loop0 4503599627370495#u64 pre 0#u64 0#usize) _ = _
    rw [em, bind_ok]
    change (do
      let x ← mid.index_usize 0#usize
      let u ← mid.update 0#usize (limbSum x carry)
      let y ← u.index_usize 4#usize
      let v ← u.update 4#usize (limbSum y carry)
      field.carry_reduce_limbs_loop1 4503599627370495#u64 v 0#u64 0#usize) = _
    exact (limbFold_run mid carry (fun v =>
      field.carry_reduce_limbs_loop1 4503599627370495#u64 v 0#u64 0#usize)).trans er
  · unfold Solidus416Core.FieldProofs.toField
    rw [← value_eq_scalar r, ← value_eq_scalar a, FieldArithmetic.value_congr digit]
    exact FieldArithmetic.carry_reduce_residue f ha

private def wideProduct (x : U64) (k : U32) : U128 :=
  core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from x)
    (core.convert.num.FromU128U32.from k)

private def productHigh (x : U128) : U128 := ⟨x.bv >>> (52 : Nat)⟩

private def scalarProductHigh (x : U64) (k : U32) : U64 :=
  UScalar.cast .U64 (productHigh (wideProduct x k))

private def scalarProductLow (x : U64) (k : U32) (c : U64) : U64 :=
  (UScalar.cast .U64 (wideProduct x k) &&& 4503599627370495#u64).wrapping_add c

private theorem wide_product (x : U64) (k : U32) (hx : x.val < B) :
    (wideProduct x k).val = x.val * k.val ∧ x.val * k.val < 2^32 * B := by
  have hk : k.val < 2^32 := k.bv.isLt
  have bound : x.val * k.val < 2^32 * B := by
    exact (Nat.mul_le_mul (show x.val ≤ B-1 by omega) (show k.val ≤ 2^32-1 by omega)).trans_lt
      (by decide : (B-1)*(2^32-1) < 2^32 * B)
  refine ⟨?_, bound⟩
  unfold wideProduct core.num.U128.wrapping_mul
  rw [UScalar.wrapping_mul_val_eq, core.convert.num.FromU128U64.from_val_eq,
    core.convert.num.FromU128U32.from_val_eq, Nat.mod_eq_of_lt]
  exact bound.trans (by rw [UScalar.size_def]; decide)

private theorem scalar_product_high (x : U64) (k : U32) (hx : x.val < B) :
    (scalarProductHigh x k).val = x.val*k.val / B ∧ (scalarProductHigh x k).val < 2^32 := by
  obtain ⟨product, bound⟩ := wide_product x k hx
  have div : x.val * k.val / B < 2^32 := (Nat.div_lt_iff_lt_mul (by decide)).2 bound
  have eq : (scalarProductHigh x k).val = x.val*k.val / B := by
    unfold scalarProductHigh productHigh
    rw [UScalar.cast_val_eq, Solidus416Core.FieldProofs.shifted_val, product]
    exact Nat.mod_eq_of_lt (div.trans (by decide))
  exact ⟨eq, eq ▸ div⟩

private theorem scalar_product_low (x : U64) (k : U32) (c : U64)
    (hx : x.val < B) (hc : c.val < 2^32) :
    (scalarProductLow x k c).val = x.val*k.val % B + c.val := by
  have lo : (UScalar.cast .U64 (wideProduct x k) &&& 4503599627370495#u64).val =
      x.val*k.val % B := by
    change (UScalar.cast .U64 (wideProduct x k)).val &&& (2^52-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq, (wide_product x k hx).1]
    have h : (2^64 : Nat) % B = 0 := by decide
    exact Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h)
  unfold scalarProductLow
  rw [UScalar.wrapping_add_val_eq, lo, Nat.mod_eq_of_lt]
  have h := Nat.mod_lt (x.val*k.val) (show 0 < B by decide)
  rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
  simp only [B, Nat.reducePow] at h hc ⊢
  omega

private theorem shifted_product (x : U128) : x >>> 52#i32 = ok (productHigh x) := by
  change UScalar.shiftRight_IScalar x 52#i32 = _
  simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight,
    show (52#i32).val ≥ 0 by decide, show (52#i32).toNat = 52 by decide,
    show 52 < UScalarTy.U128.numBits by decide, ite_true]
  rfl

private theorem mul_small_words (a : Limbs) (k : U32) (ha : ValidRust a) :
    let f := fun i => a[i]!.val * k.val
    ∃ (r : Limbs) (c : U64), field.mul_small_limbs_loop a k field.ZERO 0#u64 0#usize =
        ok (r,c) ∧
      (∀ i < 8, r[i]!.val = FieldArithmetic.productDigit f i) ∧
      c.val = FieldArithmetic.productCarry f 8 ∧ c.val < 2^32 := by
  let f (i : Nat) := a[i]!.val * k.val
  let body (s : Limbs × U64 × Usize) := field.mul_small_limbs_loop.body a k s.1 s.2.1 s.2.2
  have run (r : Limbs) (c : U64) (i : Usize) (hi : i.val ≤ 8)
      (hc : c.val = FieldArithmetic.productCarry f i.val) (bc : c.val < 2^32)
      (pre : ∀ n < i.val, r[n]!.val = FieldArithmetic.productDigit f n) :
      ∃ (out : Limbs) (top : U64), loop body (r,c,i) = ok (out,top) ∧
        (∀ n < 8, out[n]!.val = FieldArithmetic.productDigit f n) ∧
        top.val = FieldArithmetic.productCarry f 8 ∧ top.val < 2^32 := by
    generalize h : 8 - i.val = fuel
    induction fuel generalizing r c i with
    | zero =>
      have eq : i.val = 8 := by omega
      refine ⟨r,c,loop_last ?_, by simpa only [eq] using pre, by simpa only [eq] using hc, bc⟩
      simp only [body, field.mul_small_limbs_loop.body,
        show ¬ i < 8#usize from Nat.not_lt.mpr (by omega : 8 ≤ i.val), ite_false]
    | succ fuel ih =>
      have hi' : i.val < 8 := by omega
      have h' := Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let j := Usize.ofNat (i.val+1) h'
      have hj : j.val = i.val+1 := rfl
      have inc : i + 1#usize = ok j := next_index _ _ h'
      let x := a[i.val]!
      let lo := scalarProductLow x k c
      let high := scalarProductHigh x k
      have step : body (r,c,i) = ok (cont (r.set i lo, high, j)) := by
        have mask : field.MASK = ok 4503599627370495#u64 := by
          rw [mask_eq, Solidus416Core.FieldProofs.mask_ok]
        have write : r.update i lo = ok (r.set i lo) := update_ok r i lo hi'
        simp only [body, field.mul_small_limbs_loop.body, show i < 8#usize from hi',
          ite_true, index_ok a i hi', bind_ok, lift, mask, inc, shifted_product]
        change Std.bind (r.update i lo) (fun updated => ok (cont (updated, high, j))) = _
        rw [write, bind_ok]
      obtain ⟨hs,bhs⟩ := scalar_product_high x k (ha i.val hi')
      have hs' : high.val = FieldArithmetic.productCarry f j.val := by
        rw [hj, FieldArithmetic.productCarry]
        exact hs
      obtain ⟨out,top,hr,hd,ht,bt⟩ := ih (r.set i lo) high j (by omega) hs' bhs (fun n hn => by
        by_cases eq : i.val = n
        · rw [read_set r i lo n eq (show n < 8 by omega), ← eq]
          change (scalarProductLow x k c).val = _
          rw [scalar_product_low x k c (ha i.val hi') bc, hc]
          rfl
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
          exact pre n (by omega)) (by omega)
      exact ⟨out,top,loop_next step hr,hd,ht,bt⟩
  exact run _ _ 0#usize (by decide) rfl (by decide) (fun n h => (Nat.not_lt_zero n h).elim)

theorem mul_small_limbs (a : Limbs) (k : U32) (ha : ValidRust a) :
    ∃ r, field.mul_small_limbs a k = ok r ∧ ValidRust r ∧
      toField r = toField a * residue k.val := by
  let f (i : Nat) := a[i]!.val * k.val
  obtain ⟨r,c,er,hd,hc,bc⟩ := mul_small_words a k ha
  let out := limbFold r c
  have bd (i : Nat) (hi : i < 8) : r[i]!.val < B+2^32 := by
    rw [hd i hi, FieldArithmetic.productDigit]
    change f i % B + FieldArithmetic.productCarry f i < B+2^32
    have hm := Nat.mod_lt (f i) (show 0 < B by decide)
    have hcarry : FieldArithmetic.productCarry f i < 2^32 := by
      cases i with
      | zero => exact (by decide : 0 < 2^32)
      | succ i =>
        obtain ⟨e,h⟩ := scalar_product_high a[i]! k (ha i (by omega))
        rw [e] at h
        exact h
    omega
  have read (i : Nat) (hi : i < 8) :
      out[i]!.val = FieldArithmetic.fold (FieldArithmetic.productDigit f)
        (FieldArithmetic.productCarry f 8) i := by
    rw [limbFold_val _ _ i hi, FieldArithmetic.fold, hd i hi, hc]
    · rfl
    · intro j hj
      have h := bd j hj
      simp only [B, Nat.reducePow] at h bc
      omega
  obtain ⟨ans, ea, va, la⟩ := scalar_carry_reduce out (fun i hi => by
    rw [read i hi, FieldArithmetic.fold, ← hd i hi, ← hc]
    have h := bd i hi
    simp only [B, Nat.reducePow] at h bc
    split <;> omega)
  refine ⟨ans, ?_, va, ?_⟩
  · unfold field.mul_small_limbs
    rw [er, bind_ok]
    simp only [lift, core.num.U64.wrapping_add, bind_ok]
    change (do
      let x ← r.index_usize 0#usize
      let u ← r.update 0#usize (limbSum x c)
      let y ← u.index_usize 4#usize
      let v ← u.update 4#usize (limbSum y c)
      field.carry_reduce_limbs v) = _
    exact (limbFold_run r c field.carry_reduce_limbs).trans ea
  · rw [la]
    change residue (Solidus416Core.FieldProofs.toNatRust out) =
      residue (Solidus416Core.FieldProofs.toNatRust a) * residue k.val
    rw [← value_eq_scalar out, ← value_eq_scalar a, FieldArithmetic.value_congr read,
      FieldArithmetic.product_fold_residue, FieldArithmetic.value_mul, Solidus416Math.PrimeP.res_mul]


/-! ### Exact raw serialization at the scalar boundary -/

open Solidus416Core.FieldProofs (leDigits leDigits_append leDigits_congr leDigits_lt
  mul_index shifted_val toNatRust to_le_bytes64_value)

local macro "codec_radix_omega" : tactic =>
  `(tactic| (simp only [B, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul] at *; omega))

private theorem wire_pair_value (a : Limbs) (bs : Array U8 52#usize)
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
  rw [← value_eq_scalar a]
  simp only [FieldArithmetic.value]
  ring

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
    ∃ r, _root_.solidus416.field.FieldElement.to_bytes_loop0_loop0 out (core.num.U64.to_le_bytes v) off 0#usize = ok r ∧
      ∀ k < 52, r[k]! = if off.val ≤ k ∧ k < off.val+6 then
        (core.num.U64.to_le_bytes v)[k-off.val]! else out[k]! := by
  unfold _root_.solidus416.field.FieldElement.to_bytes_loop0_loop0
  apply copyBytes _ _ _ 6 (by omega)
  · intro bs i hi
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 52) (by decide))
    let w := Usize.ofNat (off.val+i.val) (Nat.le_trans (by omega : off.val+i.val ≤ 52) (by decide))
    have hw : w.val < 52 := by change off.val+i.val < 52; omega
    refine ⟨j,w,rfl,rfl,?_⟩
    simp only [_root_.solidus416.field.FieldElement.to_bytes_loop0_loop0.body, show i < 6#usize from hi, ite_true,
      index_ok (core.num.U64.to_le_bytes v) i (show i.val < 8 from by omega), show off+i = ok w from next_index _ _ _,
      bind_ok, update_ok bs w _ hw, show i+1#usize = ok j from next_index _ _ _]
  · intro bs i hi
    simp only [_root_.solidus416.field.FieldElement.to_bytes_loop0_loop0.body, show ¬i < 6#usize from by change ¬i.val < 6; omega,
      ite_false]

private theorem write_high (out : Array U8 52#usize) (v : U64) (off : Usize)
    (hf : off.val + 13 ≤ 52) :
    ∃ r, _root_.solidus416.field.FieldElement.to_bytes_loop0_loop1 out (core.num.U64.to_le_bytes v) off 0#usize = ok r ∧
      ∀ k < 52, r[k]! = if off.val+6 ≤ k ∧ k < off.val+6+7 then
        (core.num.U64.to_le_bytes v)[k-(off.val+6)]! else out[k]! := by
  unfold _root_.solidus416.field.FieldElement.to_bytes_loop0_loop1
  apply copyBytes _ _ _ 7 (by omega)
  · intro bs i hi
    let j := Usize.ofNat (i.val+1) (Nat.le_trans (by omega : i.val+1 ≤ 52) (by decide))
    let start := Usize.ofNat (off.val+6) (Nat.le_trans (by omega : off.val+6 ≤ 52) (by decide))
    let w := Usize.ofNat (start.val+i.val)
      (Nat.le_trans (by change off.val+6+i.val ≤ 52; omega) (by decide))
    have hw : w.val < 52 := by change off.val+6+i.val < 52; omega
    refine ⟨j,w,rfl,rfl,?_⟩
    simp only [_root_.solidus416.field.FieldElement.to_bytes_loop0_loop1.body, show i < 7#usize from hi, ite_true,
      index_ok (core.num.U64.to_le_bytes v) i (show i.val < 8 from by omega), show off+6#usize = ok start from next_index _ _ _,
      bind_ok, show start+i = ok w from next_index _ _ _, update_ok bs w _ hw,
      show i+1#usize = ok j from next_index _ _ _]
  · intro bs i hi
    simp only [_root_.solidus416.field.FieldElement.to_bytes_loop0_loop1.body, show ¬i < 7#usize from by change ¬i.val < 7; omega,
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

private theorem encode_pair (a : Limbs) (ha : ValidRust a)
    (out : Array U8 52#usize) (i : Usize) (hi : i.val < 4) :
    ∃ r j, j.val = i.val+1 ∧ _root_.solidus416.field.FieldElement.to_bytes_loop0.body a out i = ok (cont (r,j)) ∧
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
  · simp +zetaHave only [_root_.solidus416.field.FieldElement.to_bytes_loop0.body, show i < 4#usize from hi,
      ite_true, bind_ok, lift,
      show 2#usize*i = ok loIdx from mul_index _ _ _, index_ok a loIdx h0,
      show loIdx+1#usize = ok hiIdx from next_index _ _ _, index_ok a hiIdx h1,
      show 13#usize*i = ok off from mul_index _ _ _,
      show i+1#usize = ok j from next_index _ _ _]
    change (do
      let l ← low >>> 48#i32
      let h ← high <<< 4#i32
      let bs ← _root_.solidus416.field.FieldElement.to_bytes_loop0_loop0 out (core.num.U64.to_le_bytes low) off 0#usize
      let result ← _root_.solidus416.field.FieldElement.to_bytes_loop0_loop1 bs (core.num.U64.to_le_bytes (l ||| h)) off 0#usize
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
      exact Nat.mod_eq_of_lt (by change high.val*16 < 2^64; codec_radix_omega)
    have u4 : u.val < 2^4 := by rw [vu]; codec_radix_omega
    have packv : pack.val = high.val * 16 + low.val / 256^6 := by
      change (u ||| v).val = _
      rw [UScalar.val_or, Nat.or_comm, vv, Nat.mul_comm high.val,
        ← Nat.two_pow_add_eq_or_of_lt u4, vu]
    have hb : pack.val < 256^7 := by
      rw [packv]
      clear * - hv0 hv1
      codec_radix_omega
    rw [hlow, hhigh, Nat.mod_eq_of_lt hb, packv]
    have e := Nat.mod_add_div low.val (256^6)
    clear * - e
    codec_radix_omega

theorem encode_limbs_value (a : Limbs) (ha : ValidRust a) :
    ∃ bs, field.encode_limbs a = ok bs ∧ bytesToNat bs = toNatRust a := by
  let body := fun (out, i) => _root_.solidus416.field.FieldElement.to_bytes_loop0.body a out i
  let P := fun (out : Array U8 52#usize) (i : Nat) => ∀ k < i,
    a[2*k]!.val + B*a[2*k+1]!.val = leDigits 256 13 (fun j => out[13*k+j]!.val)
  have run (out : Array U8 52#usize) (i : Usize) (hi : i.val ≤ 4) (hp : P out i.val) :
      ∃ r, loop body (out,i) = ok r ∧ P r 4 := by
    generalize hf : 4-i.val = fuel
    induction fuel generalizing out i with
    | zero =>
      have eq : i.val = 4 := by omega
      refine ⟨out, loop_last ?_, eq ▸ hp⟩
      simp only [body, _root_.solidus416.field.FieldElement.to_bytes_loop0.body,
        show ¬ i < 4#usize from by change ¬ i.val < 4; omega, ite_false]
    | succ fuel ih =>
      obtain ⟨r,j,hj,e,unchanged,he⟩ := encode_pair a ha out i (by omega)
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
  exact ⟨bs, (encode_limbs_eq a).trans eb, (wire_pair_value a bs ep).symm⟩


theorem to_bytes (a : Limbs) (ha : ValidRust a) :
    ∃ out, field.to_bytes a = ok out ∧ bytesToNat out = (toField a).val := by
  rw [field.to_bytes, canonical_encoding]
  exact Solidus416Core.FieldProofs.rust_to_bytes_spec a ha

end Solidus416IfmaCore.FieldCodecProofs
