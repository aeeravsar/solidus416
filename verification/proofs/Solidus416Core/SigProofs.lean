import Solidus416Core.MathlibBridge
import Solidus416Core.SolidusProofs

/-! MIR refinement for SolSig416. -/

open Aeneas Aeneas.Std Result ControlFlow solidus416
open Solidus416Math

namespace Solidus416Core.SigProofs

open FieldProofs (array_write_loop_spec array_ext_of_reads index_ok update_ok next_index)
open ScalarCompleteProofs
open EdwardsCoreProofs (toModelPoint)
open SolidusProofs
open Shake256Proofs (ValidSponge toByte fromByte)
open scoped BigOperators Classical

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
attribute [local irreducible] Decaf.decompress

abbrev Bytes52 := Array U8 52#usize
abbrev Point := solidus.SolidusPoint
abbrev scalarVal := ScalarProofs.toNatRust
abbrev ValidScalar := ScalarProofs.ValidRust

def ascii (tag : String) : List U8 :=
  tag.toList.map fun c => fromByte (UInt8.ofNat c.toNat)

def shakeBytes (input : List U8) (len : Nat) : List U8 :=
  (Solidus416Math.Shake256.shake256 (input.map toByte) len).map fromByte

def xofBytes (tag input : List U8) (len : Nat) : List U8 :=
  ((Solidus416Math.Shake256.expandMessageXof (input.map toByte) (tag.map toByte) len).getD []).map fromByte

def hashScalar (tag input : List U8) : Nat :=
  FieldProofs.decodeBytes (xofBytes tag input 104) % n

theorem xofBytes_eq {N : Usize} {dst : Slice U8} {acc : List U8} {out : Array U8 N}
    (h : Solidus416Math.Shake256.expandMessageXof (acc.map toByte) (dst.val.map toByte) N.val =
      some (out.val.map toByte)) :
    out.val = xofBytes dst.val acc N.val := by
  simp only [xofBytes, h, Option.getD_some, List.map_map, Function.comp_def,
    Shake256Proofs.fromByte_toByte, List.map_id']

theorem xofBytes_spec (tag input : List U8) (len : Nat) (out : List U8)
    (h : out = xofBytes tag input len) (hlen : len ≤ 65535) :
    Solidus416Math.Shake256.expandMessageXof (input.map toByte) (tag.map toByte) len =
      some (out.map toByte) := by
  unfold Solidus416Math.Shake256.expandMessageXof
  simp only [Nat.not_lt.mpr hlen, ite_false]
  rw [h]
  simp only [xofBytes, Solidus416Math.Shake256.expandMessageXof, Nat.not_lt.mpr hlen, ite_false,
    Option.getD_some, List.map_map, Function.comp_def, Shake256Proofs.toByte_fromByte, List.map_id']

def byteArray (size : Usize) (f : Nat → U8) : Array U8 size :=
  Array.from (List.ofFn fun i : Fin size.val => f i.val) (by simp)

theorem byteArray_get (size : Usize) (f : Nat → U8) (i : Nat) (hi : i < size.val) :
    (byteArray size f)[i]! = f i := by
  rw [Array.getElem!_Nat_eq, getElem!_pos _ _ (by simpa using hi)]
  simp [byteArray]

def window {size : Usize} (bs : Array U8 size) (offset : Nat) (len : Usize) : Array U8 len :=
  byteArray len fun i => bs[offset + i]!

theorem window_get {size len : Usize} (bs : Array U8 size) (offset i : Nat) (hi : i < len.val) :
    (window bs offset len)[i]! = bs[offset + i]! :=
  byteArray_get _ _ i hi

theorem next_small (i : Usize) (hi : i.val < 156) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  ⟨_, next_index i 1#usize (by change i.val + 1 ≤ 4294967295; omega), rfl⟩

theorem offset_small (offset i : Usize) (h : offset.val + i.val ≤ 4294967295) :
    ∃ j, offset + i = ok j ∧ j.val = offset.val + i.val :=
  ⟨_, next_index offset i h, rfl⟩

theorem bytes_nat_list {size : Usize} (bs : Array U8 size) : bytesToNat bs = FieldProofs.decodeBytes bs.val := by
  rw [decodeBytes_digits, bytesToNat, Array.property]

theorem finish_copy {S : Type} {size : Usize} (body : S → Result (ControlFlow S (Array U8 size)))
    (state : Array U8 size → Usize → S) (f : Nat → U8)
    (step : ∀ out i, i.val < size.val → ∃ j, j.val = i.val + 1 ∧
      body (state out i) = ok (cont (state (out.set i (f i.val)) j)))
    (stop : ∀ out i, size.val ≤ i.val → body (state out i) = ok (done out)) :
    loop body (state (Array.repeat size 0#u8) 0#usize) = ok (byteArray size f) := by
  obtain ⟨r, hr, h⟩ := array_write_loop_spec body state f step stop
    (Array.repeat size 0#u8) 0#usize (Nat.zero_le _) (by simp)
  rw [hr, array_ext_of_reads fun i hi => (h i hi).trans (byteArray_get _ _ i hi).symm]

theorem ct_decode_point (bs : Bytes52) :
    ∃ result, solidus.CompressedSolidus.decompress bs = ok result ∧
      (result.flag = 0#u8 ∨ result.flag = 1#u8) ∧
      (result.flag = 1#u8 ↔ (Solidus416Math.Decaf.decompress (FieldProofs.toByteVector bs)).isSome) ∧
      (result.flag = 1#u8 → ValidSolidusRust result.value ∧
        solidus.SolidusPoint.compress result.value = ok bs) := by
  obtain ⟨r, er, bit, _, flag, good, _⟩ := rust_solidus_decompress_spec bs
  exact ⟨r, er, bit, flag, fun h => (good h).2.2⟩

theorem unwrap_point (r : subtle.CtOption Point) (hr : ValidSolidusRust r.value) (flag : r.flag = 1#u8)
    (I : Point) (hi : ValidSolidusRust I) :
    subtle.CtOption.unwrap_or solidus.SolidusPoint.Insts.SubtleConditionallySelectable r I =
      ok r.value := by
  simp only [subtle.CtOption.unwrap_or, flag,
    rust_solidus_conditional_select_spec I _ _ hi hr (Or.inr rfl), ite_true]

theorem unwrap_scalar (r : subtle.CtOption scalar.Scalar) (hr : ValidScalar r.value) (flag : r.flag = 1#u8)
    (s : scalar.Scalar) (hs : ValidScalar s) :
    subtle.CtOption.unwrap_or scalar.Scalar.Insts.SubtleConditionallySelectable r s =
      ok r.value := by
  obtain ⟨t, et, _, ht, _⟩ := rust_scalar_conditional_select_spec hs hr (choice := 1#u8) (Or.inr rfl)
  simpa only [subtle.CtOption.unwrap_or, flag] using et.trans (congrArg ok (ht rfl))

theorem decode_commitment_spec (bytes : Bytes52) :
    (sig.decode_commitment bytes = ok (.Err .InvalidSignature) ↔
      Solidus416Math.Decaf.decompress (FieldProofs.toByteVector bytes) = none) ∧
    ((Solidus416Math.Decaf.decompress (FieldProofs.toByteVector bytes)).isSome →
      ∃ R, sig.decode_commitment bytes = ok (.Ok R) ∧ ValidSolidusRust R ∧
        solidus.SolidusPoint.compress R = ok bytes) := by
  obtain ⟨r, er, bit, flag, good⟩ := ct_decode_point bytes
  rcases bit with h | h
  · have bad : Solidus416Math.Decaf.decompress (FieldProofs.toByteVector bytes) = none := by
      have hn := mt flag.mpr (h ▸ (by decide : (0#u8 : U8) ≠ 1#u8))
      simpa using hn
    have run : sig.decode_commitment bytes = ok (.Err .InvalidSignature) := by
      simp only [sig.decode_commitment, er, subtle.CtOption.is_some, bind_ok, h,
        Bool.Insts.CoreConvertFromChoice.from]
      rfl
    simp [bad, run]
  · obtain ⟨hr, enc⟩ := good h
    obtain ⟨I, ei, hi, _⟩ := rust_solidus_identity_spec
    have run : sig.decode_commitment bytes = ok (.Ok r.value) := by
      rw [sig.decode_commitment]
      simp only [er, subtle.CtOption.is_some, bind_ok, Bool.Insts.CoreConvertFromChoice.from, h]
      change (do let I ← solidus.SolidusPoint.IDENTITY
                 let P ← subtle.CtOption.unwrap_or _ r I
                 ok (core.result.Result.Ok (E := sig.Error) P)) = _
      rw [ei]
      change Std.bind (ok I) (fun I => Std.bind (subtle.CtOption.unwrap_or _ r I) _) = _
      rw [bind_ok, unwrap_point r hr h I hi, bind_ok]
    exact ⟨by simp [run, ← Option.isSome_iff_ne_none, flag.mp h], fun _ => ⟨_, run, hr, enc⟩⟩

theorem decode_response_spec (bytes : Bytes52) :
    (sig.decode_response bytes = ok (.Err .InvalidSignature) ↔ n ≤ bytesToNat bytes) ∧
    (bytesToNat bytes < n → ∃ s, sig.decode_response bytes = ok (.Ok s) ∧
      ValidScalar s ∧ scalarVal s = bytesToNat bytes) := by
  obtain ⟨r, er, hr, flag, value, _⟩ := rust_scalar_from_canonical_bytes_spec bytes
  change r.flag = (if bytesToNat bytes < n then 1#u8 else 0#u8) at flag
  change scalarVal r.value = (if bytesToNat bytes < n then bytesToNat bytes else 0) at value
  by_cases h : bytesToNat bytes < n
  · rw [ite_eq_left h] at flag value
    obtain ⟨z, ez, hz, _⟩ := rust_scalar_zero_spec
    have run : sig.decode_response bytes = ok (.Ok r.value) := by
      rw [sig.decode_response]
      simp only [er, subtle.CtOption.is_some, bind_ok, Bool.Insts.CoreConvertFromChoice.from, flag]
      change (do let z ← scalar.Scalar.ZERO
                 let s ← subtle.CtOption.unwrap_or _ r z
                 ok (core.result.Result.Ok (E := sig.Error) s)) = _
      rw [ez]
      change Std.bind (ok z) (fun z => Std.bind (subtle.CtOption.unwrap_or _ r z) _) = _
      rw [bind_ok, unwrap_scalar r hr flag z hz, bind_ok]
    exact ⟨by simp [run, Nat.not_le.mpr h], fun _ => ⟨_, run, hr, value⟩⟩
  · rw [ite_eq_right h] at flag
    have run : sig.decode_response bytes = ok (.Err .InvalidSignature) := by
      simp only [sig.decode_response, er, subtle.CtOption.is_some, bind_ok, flag,
        Bool.Insts.CoreConvertFromChoice.from]
      rfl
    simp [run, h, Nat.le_of_not_gt h]

theorem signature_commitment_spec (signature : sig.Signature) :
    sig.signature_commitment signature = ok (window signature 0 52#usize) := by
  simp only [sig.signature_commitment, sig.signature_commitment_loop]
  apply finish_copy _ (fun out i => (signature, out, i)) (fun i => signature[0 + i]!)
  · intro out i hi
    have hi' : i.val < 52 := hi
    obtain ⟨j, ej, hj⟩ := next_small i (by omega)
    exact ⟨j, hj, by
      simp only [sig.signature_commitment_loop.body, show i < 52#usize from hi, ite_true,
        index_ok signature i (by change i.val < 104; omega), Nat.zero_add, bind_ok,
        update_ok out i _ hi, ej]⟩
  · intro out i hi
    simp only [sig.signature_commitment_loop.body, ite_eq_right (show ¬ i < 52#usize from Nat.not_lt.mpr hi)]

theorem signature_response_spec (signature : sig.Signature) :
    sig.signature_response signature = sig.decode_response (window signature 52 52#usize) := by
  simp only [sig.signature_response, sig.signature_response_loop]
  have run := finish_copy
    (fun s : sig.Signature × Bytes52 × Usize => sig.signature_response_loop.body s.1 s.2.1 s.2.2)
    (fun out i => (signature, out, i)) (fun i => signature[52 + i]!)
    (fun out i hi => by
      have hi' : i.val < 52 := hi
      obtain ⟨j, ej, hj⟩ := next_small i (by omega)
      obtain ⟨off, eoff, voff⟩ := offset_small 52#usize i (by change 52 + i.val ≤ 4294967295; omega)
      have bound : off.val < (104#usize : Usize).val := by rw [voff]; change 52 + i.val < 104; omega
      exact ⟨j, hj, by
        simp only [sig.signature_response_loop.body, show i < 52#usize from hi, ite_true, eoff,
          bind_ok, index_ok signature off bound, voff,
          update_ok out i _ hi, ej]
        rfl⟩)
    (fun out i hi => by
      simp only [sig.signature_response_loop.body, ite_eq_right (show ¬ i < 52#usize from Nat.not_lt.mpr hi)])
  rw [run, bind_ok]
  rfl

def contextByte (ctx : Slice U8) : U8 := fromByte (UInt8.ofNat ctx.val.length)

def contextBytes (ctx : Slice U8) : Array U8 1#usize := Array.make 1#usize [contextByte ctx]

theorem context_len_spec (ctx : Slice U8) :
    sig.context_len ctx = ok (if 255 < ctx.val.length then .Err .InvalidContext else .Ok (contextBytes ctx)) := by
  have mx : (UScalar.cast .Usize core.num.U8.MAX).val = 255 := by rw [U8.cast_Usize_val_eq]; rfl
  have len : UScalar.cast .U8 (Slice.len ctx) = contextByte ctx := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 8 (Slice.len ctx).bv).toNat = ctx.val.length % 256
    rw [BitVec.toNat_setWidth, show (Slice.len ctx).bv.toNat = (Slice.len ctx).val from rfl, Slice.len_val]
  have guard : (Slice.len ctx > UScalar.cast .Usize core.num.U8.MAX) ↔ 255 < ctx.val.length := by
    change ((UScalar.cast .Usize core.num.U8.MAX).val < (Slice.len ctx).val) ↔ _
    rw [mx, Slice.len_val]
  by_cases h : 255 < ctx.val.length
  · simp only [sig.context_len, lift, bind_ok, ite_eq_left h, ite_eq_left (guard.mpr h)]
  · simp only [sig.context_len, lift, bind_ok, ite_eq_right h, ite_eq_right (mt guard.mp h), len, contextBytes]

theorem challenge_spec (r pk : Bytes52) (msg ctx : Slice U8) (len : Array U8 1#usize) :
    ∃ c, sig.challenge r pk msg ctx len = ok c ∧ ValidScalar c ∧
      scalarVal c = hashScalar (ascii "Solidus416/challenge") (r.val ++ pk.val ++
        len.val ++ ctx.val ++ msg.val) := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec _ _ r.to_slice hn
  obtain ⟨d, ed, hd⟩ := Shake256Proofs.update_spec _ _ pk.to_slice hb
  obtain ⟨e, ee, he⟩ := Shake256Proofs.update_spec _ _ len.to_slice hd
  obtain ⟨f, ef, hf⟩ := Shake256Proofs.update_spec _ _ ctx he
  obtain ⟨g, eg, hg⟩ := Shake256Proofs.update_spec _ _ msg hf
  obtain ⟨h, eh, hv⟩ := Shake256Proofs.finalize_xof_dst_spec _ _ sig.CHALLENGE_TAG (Array.repeat 104#usize 0#u8) hg
    (by decide) (by rw [sig.CHALLENGE_TAG.eq_def]; decide)
  obtain ⟨c, ec, hc, cv⟩ := rust_scalar_from_bytes_mod_order_wide_spec h
  have tag : sig.CHALLENGE_TAG.val = ascii "Solidus416/challenge" := by rw [sig.CHALLENGE_TAG.eq_def]; rfl
  refine ⟨c, ?_, hc, ?_⟩
  · simp only [sig.challenge, en, eb, ed, ee, ef, eg, lift, bind_ok, eh, ec]
  · change ScalarProofs.toNatRust c = _
    rw [cv, bytes_nat_list, xofBytes_eq hv]
    simp only [hashScalar, tag, Array.val_to_slice, List.nil_append, List.append_assoc]
    rfl

theorem signing_key_verifying_key (key : sig.SigningKey) :
    sig.SigningKey.verifying_key key = ok key.public := rfl

theorem verifying_key_to_bytes (key : sig.VerifyingKey) :
    sig.VerifyingKey.to_bytes key = ok key.bytes := rfl

theorem verifying_key_as_bytes (key : sig.VerifyingKey) :
    sig.VerifyingKey.as_bytes key = ok key.bytes := rfl

theorem verifying_key_as_point (key : sig.VerifyingKey) :
    sig.VerifyingKey.as_point key = ok key.point := rfl

theorem signature_from_bytes (bs : Array U8 104#usize) : sig.Signature.from_bytes bs = ok bs := rfl

theorem signature_to_bytes (signature : sig.Signature) : sig.Signature.to_bytes signature = ok signature := rfl

theorem signature_as_bytes (signature : sig.Signature) :
    sig.Signature.as_bytes signature = ok signature := rfl


open Solidus416Math.Edwards (OnCurve ProjEq scalarAction scalarAction_onCurve)

def decafClass (P : Edwards.Coords) (hp : OnCurve P) (he : Decaf.IsEven P) : Decaf.Point :=
  Quotient.mk Decaf.evenSetoid ⟨P, hp, he⟩

theorem decafClass_eq {P Q : Edwards.Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (he : Decaf.IsEven P) (hf : Decaf.IsEven Q) :
    decafClass P hp he = decafClass Q hq hf ↔ Decaf.DecafEq P Q :=
  ⟨fun e => @Quotient.exact _ Decaf.evenSetoid ⟨P, hp, he⟩ ⟨Q, hq, hf⟩ e,
    fun h => @Quotient.sound _ Decaf.evenSetoid ⟨P, hp, he⟩ ⟨Q, hq, hf⟩ h⟩

theorem decaf_of_projective {P Q : Edwards.Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : ProjEq P Q) : Decaf.DecafEq P Q :=
  (Decaf.decafEq_iff_torsion hp hq).mpr (Or.inl h)

instance : Add Decaf.Point where
  add := Quotient.lift₂
    (fun P Q => decafClass (Edwards.add P.val Q.val)
      (Edwards.add_complete P.property.1 Q.property.1)
      (Decaf.even_add P.property.1 Q.property.1 P.property.2 Q.property.2))
    (fun P Q P' Q' hp hq => (decafClass_eq ..).mpr
      (Decaf.decafEq_add_compat P.property.1 P'.property.1 Q.property.1 Q'.property.1 hp hq))

instance : Zero Decaf.Point where
  zero := decafClass Edwards.identity Edwards.identity_onCurve Decaf.even_identity

instance : Neg Decaf.Point where
  neg := Quotient.lift
    (fun P => decafClass (Edwards.neg P.val) (Edwards.neg_onCurve P.property.1)
      (Decaf.even_neg P.property.2))
    (fun _P _Q h => (decafClass_eq ..).mpr (Decaf.decafEq_neg_compat h))

instance : AddCommGroup Decaf.Point where
  add_assoc A B C := by
    induction A using Quotient.inductionOn with
    | h P =>
      induction B using Quotient.inductionOn with
      | h Q =>
        induction C using Quotient.inductionOn with
        | h R =>
          have p := P.property.1
          have q := Q.property.1
          have r := R.property.1
          have pq := Edwards.add_complete p q
          have qr := Edwards.add_complete q r
          exact (decafClass_eq (Edwards.add_complete pq r) (Edwards.add_complete p qr)
            (Decaf.even_add pq r (Decaf.even_add p q P.property.2 Q.property.2) R.property.2)
            (Decaf.even_add p qr P.property.2 (Decaf.even_add q r Q.property.2 R.property.2))).mpr
            (decaf_of_projective (Edwards.add_complete pq r) (Edwards.add_complete p qr)
              (Edwards.add_assoc p q r))
  zero_add A := by
    induction A using Quotient.inductionOn with
    | h P =>
      have hp := P.property.1
      have h := Edwards.add_complete Edwards.identity_onCurve hp
      exact (decafClass_eq h hp (Decaf.even_add Edwards.identity_onCurve hp Decaf.even_identity P.property.2)
        P.property.2).mpr (decaf_of_projective h hp (Edwards.add_identity_left hp))
  add_zero A := by
    induction A using Quotient.inductionOn with
    | h P =>
      have hp := P.property.1
      have h := Edwards.add_complete hp Edwards.identity_onCurve
      exact (decafClass_eq h hp (Decaf.even_add hp Edwards.identity_onCurve P.property.2 Decaf.even_identity)
        P.property.2).mpr (decaf_of_projective h hp (Edwards.add_identity_right hp))
  neg_add_cancel A := by
    induction A using Quotient.inductionOn with
    | h P =>
      have hp := P.property.1
      have hn := Edwards.neg_onCurve hp
      have h := Edwards.add_complete hn hp
      exact (decafClass_eq h Edwards.identity_onCurve
        (Decaf.even_add hn hp (Decaf.even_neg P.property.2) P.property.2) Decaf.even_identity).mpr
        (decaf_of_projective h Edwards.identity_onCurve
          (Edwards.projEq_trans (Edwards.add_complete hp hn) Edwards.add_comm (Edwards.add_neg_right hp)))
  add_comm A B := by
    induction A using Quotient.inductionOn with
    | h P =>
      induction B using Quotient.inductionOn with
      | h Q =>
        have hp := P.property.1
        have hq := Q.property.1
        have hpq := Edwards.add_complete hp hq
        have hqp := Edwards.add_complete hq hp
        exact (decafClass_eq hpq hqp (Decaf.even_add hp hq P.property.2 Q.property.2)
          (Decaf.even_add hq hp Q.property.2 P.property.2)).mpr
          (decaf_of_projective hpq hqp Edwards.add_comm)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  sub_eq_add_neg := by intros; rfl

theorem decafClass_scalarAction (k : Nat) {P : Edwards.Coords} (hp : OnCurve P) (he : Decaf.IsEven P) :
    decafClass (scalarAction k P) (scalarAction_onCurve k hp) (Decaf.even_scalarAction k hp he) =
      k • decafClass P hp he := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change decafClass (scalarAction k P) (scalarAction_onCurve k hp)
      (Decaf.even_scalarAction k hp he) + decafClass P hp he = _
    rw [ih, succ_nsmul]

def generator : Decaf.Point := decafClass Decaf.generator Decaf.generator_onCurve Decaf.even_generator

theorem generator_period : n • generator = 0 := by
  rw [generator, ← decafClass_scalarAction]
  exact (decafClass_eq (scalarAction_onCurve n Decaf.generator_onCurve) Edwards.identity_onCurve
    (Decaf.even_scalarAction n Decaf.generator_onCurve Decaf.even_generator) Decaf.even_identity).mpr
    (decaf_of_projective (scalarAction_onCurve n Decaf.generator_onCurve) Edwards.identity_onCurve
      Edwards.basepoint_period)

theorem nsmul_mod {X : Decaf.Point} (hX : n • X = 0) (a : Nat) : (a % n) • X = a • X := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  rw [add_nsmul, mul_nsmul, hX, smul_zero, add_zero]

theorem nsmul_neg {X : Decaf.Point} (hX : n • X = 0) {a b : Nat} (h : (a + b) % n = 0) :
    a • X = -(b • X) := by
  have sum : a • X + b • X = 0 := by rw [← add_nsmul, ← nsmul_mod hX (a + b), h, zero_nsmul]
  exact eq_neg_of_add_eq_zero_left sum

theorem quotient_mul_base (s : scalar.Scalar) (hs : ValidScalar s) :
    ∃ R, solidus.SolidusPoint.mul_base s = ok R ∧
      ∃ hR : ValidSolidusRust R, quotientPoint R hR = scalarVal s • generator := by
  obtain ⟨R, e, hR, eq⟩ := rust_solidus_mul_base_spec s hs
  have on := scalarAction_onCurve (scalarVal s) Decaf.generator_onCurve
  have even := Decaf.even_scalarAction (scalarVal s) Decaf.generator_onCurve Decaf.even_generator
  exact ⟨R, e, hR, ((decafClass_eq hR.1.2 on hR.2 even).mpr
    (decaf_of_projective hR.1.2 on eq)).trans
    (decafClass_scalarAction _ Decaf.generator_onCurve Decaf.even_generator)⟩

theorem quotient_mul (P : Point) (s : scalar.Scalar) (hp : ValidSolidusRust P) (hs : ValidScalar s) :
    ∃ R, solidus.SolidusPoint.mul_scalar P s = ok R ∧
      ∃ hR : ValidSolidusRust R, quotientPoint R hR = scalarVal s • quotientPoint P hp := by
  obtain ⟨R, e, hR, eq⟩ := rust_solidus_mul_scalar_spec P s hp hs
  have on := scalarAction_onCurve (scalarVal s) hp.1.2
  have even := Decaf.even_scalarAction (scalarVal s) hp.1.2 hp.2
  exact ⟨R, e, hR, ((decafClass_eq hR.1.2 on hR.2 even).mpr
    (decaf_of_projective hR.1.2 on eq)).trans (decafClass_scalarAction _ hp.1.2 hp.2)⟩

theorem quotient_double_mul (a : scalar.Scalar) (P : Point) (b : scalar.Scalar)
    (hp : ValidSolidusRust P) (ha : ValidScalar a) (hb : ValidScalar b) :
    ∃ R, solidus.SolidusPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧
      ∃ hR : ValidSolidusRust R,
        quotientPoint R hR = scalarVal a • quotientPoint P hp + scalarVal b • generator := by
  obtain ⟨R, e, hR, eq⟩ := rust_solidus_vartime_double_scalar_mul_basepoint_spec a P b hp ha hb
  have ha' := scalarAction_onCurve (scalarVal a) hp.1.2
  have hb' := scalarAction_onCurve (scalarVal b) Decaf.generator_onCurve
  have ea := Decaf.even_scalarAction (scalarVal a) hp.1.2 hp.2
  have eb := Decaf.even_scalarAction (scalarVal b) Decaf.generator_onCurve Decaf.even_generator
  have on := Edwards.add_complete ha' hb'
  refine ⟨R, e, hR, ((decafClass_eq hR.1.2 on hR.2 (Decaf.even_add ha' hb' ea eb)).mpr
    (decaf_of_projective hR.1.2 on eq)).trans ?_⟩
  change decafClass _ ha' ea + decafClass _ hb' eb = _
  rw [decafClass_scalarAction (scalarVal a) hp.1.2 hp.2,
    decafClass_scalarAction (scalarVal b) Decaf.generator_onCurve Decaf.even_generator]
  rfl

theorem quotient_sub (P Q : Point) (hp : ValidSolidusRust P) (hq : ValidSolidusRust Q) :
    ∃ R, solidus.SolidusPoint.sub P Q = ok R ∧ ∃ hR : ValidSolidusRust R,
      quotientPoint R hR = quotientPoint P hp - quotientPoint Q hq := by
  obtain ⟨R, e, hR, eq⟩ := rust_solidus_sub_spec P Q hp hq
  have on := Edwards.add_complete hp.1.2 (Edwards.neg_onCurve hq.1.2)
  have even := Decaf.even_add hp.1.2 (Edwards.neg_onCurve hq.1.2) hp.2 (Decaf.even_neg hq.2)
  refine ⟨R, e, hR, (decafClass_eq hR.1.2 on hR.2 even).mpr ?_⟩
  exact decaf_of_projective hR.1.2 on eq

theorem quotient_identity :
    ∃ I, solidus.SolidusPoint.IDENTITY = ok I ∧ ∃ hI : ValidSolidusRust I, quotientPoint I hI = 0 := by
  obtain ⟨I, e, hI, eq⟩ := rust_solidus_identity_spec
  refine ⟨I, e, hI, (decafClass_eq hI.1.2 Edwards.identity_onCurve hI.2 Decaf.even_identity).mpr ?_⟩
  rw [eq]
  exact Decaf.decafEq_refl _

theorem quotient_eq_flag (P Q : Point) (hp : ValidSolidusRust P) (hq : ValidSolidusRust Q) :
    solidus.SolidusPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if quotientPoint P hp = quotientPoint Q hq then 1#u8 else 0#u8) := by
  classical
  rw [rust_solidus_ct_eq_spec P Q hp hq]
  split <;> rename_i h
  · rw [ite_eq_left ((quotientPoint_eq hp hq).mpr h)]
  · rw [ite_eq_right (mt (quotientPoint_eq hp hq).mp h)]

def ValidKey (key : sig.VerifyingKey) : Prop :=
  ∃ hp : ValidSolidusRust key.point, quotientPoint key.point hp ≠ 0 ∧
    solidus.SolidusPoint.compress key.point = ok key.bytes

theorem verifying_key_from_point_spec (point : Point) (hp : ValidSolidusRust point) :
    (sig.VerifyingKey.from_point point = ok (.Err .InvalidPublicKey) ↔ quotientPoint point hp = 0) ∧
    (quotientPoint point hp ≠ 0 → ∃ key,
      sig.VerifyingKey.from_point point = ok (.Ok key) ∧ key.point = point ∧
      solidus.SolidusPoint.compress point = ok key.bytes) := by
  obtain ⟨I, ei, hi, iz⟩ := quotient_identity
  have cmp := quotient_eq_flag point I hp hi
  rw [iz] at cmp
  by_cases h : quotientPoint point hp = 0
  · have err : sig.VerifyingKey.from_point point = ok (.Err .InvalidPublicKey) := by
      simp only [sig.VerifyingKey.from_point, ei, bind_ok, cmp, ite_eq_left h,
        Bool.Insts.CoreConvertFromChoice.from]
      rfl
    simp [h, err]
  · obtain ⟨bytes, ebytes, _, _⟩ := rust_solidus_compress_spec point hp
    let key : sig.VerifyingKey := ⟨point, bytes⟩
    have accepted : sig.VerifyingKey.from_point point = ok (.Ok key) := by
      simp only [sig.VerifyingKey.from_point, ei, bind_ok, cmp, ite_eq_right h,
        Bool.Insts.CoreConvertFromChoice.from]
      change (do
        let cs ← solidus.SolidusPoint.compress point
        let a ← solidus.CompressedSolidus.to_bytes cs
        ok (core.result.Result.Ok (E := sig.Error) (sig.VerifyingKey.mk point a))) = _
      simp only [ebytes, solidus.CompressedSolidus.to_bytes, key, bind_tc_ok]
    exact ⟨by simp [accepted, h], fun _ => ⟨key, accepted, rfl, ebytes⟩⟩

def DerivedKey (key : sig.SigningKey) : Prop :=
  ValidScalar key.scalar ∧ ∃ hp : ValidSolidusRust key.public.point,
    quotientPoint key.public.point hp = scalarVal key.scalar • generator ∧
      solidus.SolidusPoint.compress key.public.point = ok key.public.bytes

theorem verifying_key_from_bytes_spec (bytes : Bytes52) :
    (∃ key, sig.VerifyingKey.from_bytes bytes = ok (.Ok key) ∧ key.bytes = bytes ∧ ValidKey key) ∨
    (sig.VerifyingKey.from_bytes bytes = ok (.Err .InvalidPublicKey) ∧
      (Solidus416Math.Decaf.decompress (FieldProofs.toByteVector bytes) = none ∨
        ∃ I, solidus.SolidusPoint.IDENTITY = ok I ∧ solidus.SolidusPoint.compress I = ok bytes)) := by
  classical
  obtain ⟨r, er, bit, flag, good⟩ := ct_decode_point bytes
  rcases bit with bad | yes
  · have hNone : Decaf.decompress (FieldProofs.toByteVector bytes) = none :=
      Classical.byContradiction (fun h => (by decide : (0#u8 : U8) ≠ 1#u8)
        (bad.symm.trans (flag.mpr (Option.isSome_iff_ne_none.mpr h))))
    exact Or.inr ⟨by simp only [sig.VerifyingKey.from_bytes, er, subtle.CtOption.is_some, bind_ok,
      bad, Bool.Insts.CoreConvertFromChoice.from]; rfl, Or.inl hNone⟩
  · obtain ⟨hp, enc⟩ := good yes
    obtain ⟨I, ei, hi, iz⟩ := quotient_identity
    have cmp := quotient_eq_flag r.value I hp hi
    rw [iz] at cmp
    have run : sig.VerifyingKey.from_bytes bytes = (do
        let b ← solidus.SolidusPoint.Insts.SubtleConstantTimeEq.ct_eq r.value I
        if b != 0#u8 then ok (.Err .InvalidPublicKey) else ok (.Ok ⟨r.value, bytes⟩)) := by
      simp only [sig.VerifyingKey.from_bytes, er, subtle.CtOption.is_some, yes,
        Bool.Insts.CoreConvertFromChoice.from, bind_ok, ei, unwrap_point r hp yes I hi]
      rfl
    by_cases zero : quotientPoint r.value hp = 0
    · obtain ⟨_, _, _, inv⟩ := rust_solidus_compress_spec r.value hp
      exact Or.inr ⟨by rw [run, cmp, ite_eq_left zero, bind_ok]; rfl, Or.inr
        ⟨I, ei, (inv I hi ((quotientPoint_eq hp hi).mp (zero.trans iz.symm))).symm.trans enc⟩⟩
    · exact Or.inl ⟨⟨r.value, bytes⟩, by rw [run, cmp, ite_eq_right zero, bind_ok]; rfl,
        rfl, hp, zero, enc⟩



theorem residual_err {T E : Type} (error : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err error) = ok (.Err error) := by
  change Std.bind (ok error) (fun e => ok (core.result.Result.Err (T := T) e)) = _
  rw [bind_ok]

def signatureChallenge (r : Bytes52) (key : sig.VerifyingKey) (msg ctx : Slice U8) : Nat :=
  hashScalar (ascii "Solidus416/challenge") (r.val ++ key.bytes.val ++
    [contextByte ctx] ++ ctx.val ++ msg.val)

def Commitment (bytes : Bytes52) (R : Point) : Prop :=
  ValidSolidusRust R ∧ solidus.SolidusPoint.compress R = ok bytes

def CheckTerms (key : sig.VerifyingKey) (msg ctx : Slice U8) (signature : sig.Signature)
    (R : Point) (s c : scalar.Scalar) : Prop :=
  ctx.val.length ≤ 255 ∧ Commitment (window signature 0 52#usize) R ∧
    ValidScalar s ∧ scalarVal s = bytesToNat (window signature 52 52#usize) ∧
    ValidScalar c ∧ scalarVal c = signatureChallenge (window signature 0 52#usize) key msg ctx

def InvalidEncoding (signature : sig.Signature) : Prop :=
  Solidus416Math.Decaf.decompress (FieldProofs.toByteVector (window signature 0 52#usize)) = none ∨
    n ≤ bytesToNat (window signature 52 52#usize)

theorem verification_terms_spec (key : sig.VerifyingKey) (msg ctx : Slice U8) (signature : sig.Signature) :
    if 255 < ctx.val.length then sig.verification_terms key msg ctx signature = ok (.Err .InvalidContext)
    else if InvalidEncoding signature then
      sig.verification_terms key msg ctx signature = ok (.Err .InvalidSignature)
    else ∃ R s c, sig.verification_terms key msg ctx signature = ok (.Ok (R,s,c)) ∧
      CheckTerms key msg ctx signature R s c := by
  classical
  let r := window signature 0 52#usize
  let sb := window signature 52 52#usize
  have hctx := context_len_spec ctx
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h]
    rw [ite_eq_left h] at hctx
    simp only [sig.verification_terms, hctx, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      residual_err]
  · rw [ite_eq_right h]
    rw [ite_eq_right h] at hctx
    obtain ⟨badR, goodR⟩ := decode_commitment_spec r
    obtain ⟨badS, goodS⟩ := decode_response_spec sb
    by_cases hr : Decaf.decompress (FieldProofs.toByteVector r) = none
    · have bad : InvalidEncoding signature := Or.inl hr
      rw [ite_eq_left bad]
      simp only [sig.verification_terms, hctx, signature_commitment_spec, badR.mpr hr, r, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        residual_err]
    · obtain ⟨R, eR, hR, encR⟩ := goodR (Option.isSome_iff_ne_none.mpr hr)
      by_cases hs : bytesToNat sb < n
      · have valid : ¬ InvalidEncoding signature := fun hb => hb.elim hr (Nat.not_le.mpr hs)
        obtain ⟨s, es, hv, ls⟩ := goodS hs
        obtain ⟨c, ec, hc, lc⟩ := challenge_spec r key.bytes msg ctx (contextBytes ctx)
        rw [ite_eq_right valid]
        refine ⟨R, s, c, ?_, Nat.le_of_not_gt h, ⟨hR, encR⟩, hv, ls, hc, ?_⟩
        · simp only [sig.verification_terms, hctx, signature_commitment_spec, signature_response_spec,
            eR, es, ec, r, sb, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        · simpa only [signatureChallenge, contextBytes, Array.make_val, r] using lc
      · have bad : InvalidEncoding signature := Or.inr (Nat.le_of_not_gt hs)
        rw [ite_eq_left bad]
        simp only [sig.verification_terms, hctx, signature_commitment_spec, signature_response_spec,
          eR, badS.mpr (Nat.le_of_not_gt hs), r, sb, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          residual_err]

theorem verification_equation_spec (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (R : Point) (s c : scalar.Scalar)
    (e : sig.verification_terms key msg ctx signature = ok (.Ok (R,s,c)))
    (hA : ValidSolidusRust key.point) (hR : ValidSolidusRust R) (hs : ValidScalar s)
    (hc : ValidScalar c) (period : n • quotientPoint key.point hA = 0) :
    sig.VerifyingKey.verify_with_context key msg ctx signature =
      ok (if scalarVal s • generator = quotientPoint R hR + scalarVal c • quotientPoint key.point hA
        then .Ok () else .Err .VerificationFailed) := by
  classical
  obtain ⟨nc, enc, hnc, lnc⟩ := rust_scalar_neg_trait_spec hc
  obtain ⟨expected, ee, he, le⟩ := quotient_double_mul nc key.point s hA hnc hs
  have cmp := quotient_eq_flag expected R he hR
  rw [le, nsmul_neg period lnc, add_comm (-(scalarVal c • quotientPoint key.point hA)),
    ← sub_eq_add_neg] at cmp
  simp only [sub_eq_iff_eq_add] at cmp
  have run : sig.VerifyingKey.verify_with_context key msg ctx signature =
      (do let b ← solidus.SolidusPoint.Insts.SubtleConstantTimeEq.ct_eq expected R
          if b != 0#u8 then ok (.Ok ()) else ok (.Err .VerificationFailed)) := by
    simp only [sig.VerifyingKey.verify_with_context, e, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    change Std.bind (scalar.Scalar.Insts.CoreOpsArithNegScalar.neg c) (fun a =>
      Std.bind (solidus.SolidusPoint.vartime_double_scalar_mul_basepoint a key.point s) _) = _
    simp only [enc, ee, bind_ok, Bool.Insts.CoreConvertFromChoice.from]
  rw [run, cmp]
  split
  · change Std.bind (ok 1#u8) _ = _
    rw [bind_ok]
    rfl
  · change Std.bind (ok 0#u8) _ = _
    rw [bind_ok]
    rfl

theorem verify_with_context_rejects_context (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (h : 255 < ctx.val.length) :
    sig.VerifyingKey.verify_with_context key msg ctx signature = ok (.Err .InvalidContext) := by
  have spec := verification_terms_spec key msg ctx signature
  rw [ite_eq_left h] at spec
  simp only [sig.VerifyingKey.verify_with_context, spec, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    residual_err]

theorem verify_with_context_rejects_encoding (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (h : ctx.val.length ≤ 255) (bad : InvalidEncoding signature) :
    sig.VerifyingKey.verify_with_context key msg ctx signature = ok (.Err .InvalidSignature) := by
  have spec := verification_terms_spec key msg ctx signature
  rw [ite_eq_right (Nat.not_lt.mpr h), ite_eq_left bad] at spec
  simp only [sig.VerifyingKey.verify_with_context, spec, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    residual_err]

def emptyContext : Slice U8 := (Aeneas.Std.Array.empty U8).to_slice

theorem verify_spec (key : sig.VerifyingKey) (msg : Slice U8) (signature : sig.Signature) :
    sig.VerifyingKey.verify key msg signature =
      sig.VerifyingKey.verify_with_context key msg emptyContext signature := by
  simp only [sig.VerifyingKey.verify, lift, bind_ok, emptyContext]

theorem sum_weighted_equations {ι : Type} (indices : Finset ι) (z s c : ι → Nat)
    (R A : ι → Decaf.Point)
    (equation : ∀ i ∈ indices, s i • generator = R i + c i • A i) :
    ((∑ i ∈ indices, z i * s i) % n) • generator =
      (∑ i ∈ indices, z i • R i) + (∑ i ∈ indices, (z i * c i) • A i) := by
  rw [nsmul_mod generator_period]
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert i tail hi ih =>
    rw [Finset.sum_insert hi, add_nsmul, Nat.mul_comm (z i) (s i), mul_nsmul, equation i (Finset.mem_insert_self i tail), smul_add,
      ← mul_nsmul, Nat.mul_comm (c i) (z i), ih (fun j hj => equation j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, Finset.sum_insert hi]
    abel



theorem byte_mask (x : U8) (valid : U8) (hv : valid = 0#u8 ∨ valid = 1#u8) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_select 0#u8 x valid =
      ok (if valid = 1#u8 then x else 0#u8) := by
  rcases hv with rfl | rfl
  · apply congrArg ok
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    change 0#8 ^^^ (0#8 &&& (0#8 ^^^ x.bv)) = 0#8
    simp
  · apply congrArg ok
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    change 0#8 ^^^ (BitVec.allOnes 8 &&& (0#8 ^^^ x.bv)) = x.bv
    simp

def mask (valid x : U8) : U8 := if valid = 1#u8 then x else 0#u8

theorem bounded_loop {S T : Type} (body : S → Result (ControlFlow S T))
    (invariant : S → Prop) (remaining : S → Nat) (target : T)
    (step : ∀ state, invariant state →
      body state = ok (done target) ∨ ∃ next, body state = ok (cont next) ∧
        invariant next ∧ remaining next < remaining state)
    (start : S) (initial : invariant start) :
    loop body start = ok target := by
  induction h : remaining start using Nat.strongRecOn generalizing start with
  | ind k ih =>
    rcases step start initial with stop | ⟨next, run, valid, smaller⟩
    · exact FieldProofs.loop_last stop
    · exact FieldProofs.loop_next run (ih _ (h ▸ smaller) next valid rfl)

theorem mask_bytes_spec (bytes : Bytes52) (valid : U8) (hv : valid = 0#u8 ∨ valid = 1#u8) :
    sig.mask_bytes_52 bytes valid = ok (byteArray 52#usize fun i => mask valid bytes[i]!) := by
  simp only [sig.mask_bytes_52, sig.mask_bytes_52_loop]
  apply finish_copy _ Prod.mk (fun i => mask valid bytes[i]!)
  · intro out i hi
    have bound : i.val < 52 := hi
    obtain ⟨j, ej, hj⟩ := next_small i (by omega)
    exact ⟨j, hj, by
      simp only [sig.mask_bytes_52_loop.body, show i < 52#usize from hi, ite_true, index_ok bytes i hi,
        byte_mask _ _ hv, bind_ok, mask, update_ok out i _ hi, ej]⟩
  · intro out i hi
    simp only [sig.mask_bytes_52_loop.body, ite_eq_right (show ¬ i < 52#usize from Nat.not_lt.mpr hi)]

theorem mask_prefix_spec (h : Array U8 156#usize) (valid : U8) (hv : valid = 0#u8 ∨ valid = 1#u8) :
    sig.mask_prefix h valid = ok (byteArray 52#usize fun i => mask valid h[104 + i]!) := by
  simp only [sig.mask_prefix, sig.mask_prefix_loop]
  apply finish_copy _ Prod.mk (fun i => mask valid h[104 + i]!)
  · intro out i hi
    have bound : i.val < 52 := hi
    obtain ⟨j, ej, hj⟩ := next_small i (by omega)
    obtain ⟨off, eo, lo⟩ := offset_small 104#usize i (by change 104 + i.val ≤ 4294967295; omega)
    have inBounds : off.val < (156#usize : Usize).val := by rw [lo]; change 104 + i.val < 156; omega
    exact ⟨j, hj, by
      simp only [sig.mask_prefix_loop.body, show i < 52#usize from hi, ite_true, eo,
        bind_ok, index_ok h off inBounds, lo, byte_mask _ _ hv, mask,
        update_ok out i _ hi, ej]
      rfl⟩
  · intro out i hi
    simp only [sig.mask_prefix_loop.body, ite_eq_right (show ¬ i < 52#usize from Nat.not_lt.mpr hi)]

theorem first_104_spec (h : Array U8 156#usize) :
    sig.first_104 h = ok (window h 0 104#usize) := by
  simp only [sig.first_104, sig.first_104_loop]
  apply finish_copy _ Prod.mk (fun i => h[0 + i]!)
  · intro out i hi
    have bound : i.val < 104 := hi
    obtain ⟨j, ej, hj⟩ := next_small i (by omega)
    exact ⟨j, hj, by
      simp only [sig.first_104_loop.body, show i < 104#usize from hi, ite_true,
        index_ok h i (by change i.val < 156; omega), Nat.zero_add, bind_ok, update_ok out i _ hi, ej]⟩
  · intro out i hi
    simp only [sig.first_104_loop.body, ite_eq_right (show ¬ i < 104#usize from Nat.not_lt.mpr hi)]

def deriveKey (seed : Bytes52) : List U8 := xofBytes (ascii "Solidus416/key") seed.val 156

/-- The cached public point is the exact Rust decoding of its public bytes. -/
theorem signing_key_from_bytes_spec (seed : Bytes52) :
    ∃ opt, ∃ hash : Array U8 156#usize, sig.SigningKey.from_bytes seed = ok opt ∧
      hash.val = deriveKey seed ∧
      let a := bytesToNat (window hash 0 104#usize) % n
      opt.flag = (if a = 0 then 0#u8 else 1#u8) ∧
      scalarVal opt.value.scalar = a ∧
      opt.value.prefix = byteArray 52#usize (fun i => mask opt.flag hash[104 + i]!) ∧
      DerivedKey opt.value ∧
      (∃ decoded, solidus.CompressedSolidus.decompress opt.value.public.bytes = ok decoded ∧
        decoded.flag = 1#u8 ∧ decoded.value = opt.value.public.point) ∧
      (opt.flag = 0#u8 → opt.value.public.bytes = Array.repeat 52#usize 0#u8) := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec _ _ seed.to_slice hn
  obtain ⟨hash, eh, hv⟩ := Shake256Proofs.finalize_xof_dst_spec _ _ sig.KEY_TAG (Array.repeat 156#usize 0#u8) hb
    (by decide) (by rw [sig.KEY_TAG.eq_def]; decide)
  obtain ⟨s, es, hs, ls⟩ := rust_scalar_from_bytes_mod_order_wide_spec (window hash 0 104#usize)
  obtain ⟨P, eP, hp, lp⟩ := quotient_mul_base s hs
  obtain ⟨enc, decoded, eenc, edec, accepted, hdec, ldec⟩ := rust_solidus_quotient_roundtrip P hp
  obtain ⟨out, eout, _, _, good⟩ := ct_decode_point enc
  have same : out = decoded := Result.ok_injective (eout.symm.trans edec)
  subst out
  have reencode := (good accepted).2
  obtain ⟨zero, ez, hz, lz⟩ := rust_scalar_zero_spec
  obtain ⟨I, ei, hi, iz⟩ := quotient_identity
  have decode := unwrap_point decoded hdec accepted I hi
  have tag : sig.KEY_TAG.val = ascii "Solidus416/key" := by rw [sig.KEY_TAG.eq_def]; rfl
  have hashVal : hash.val = deriveKey seed := by
    simpa only [deriveKey, tag, List.nil_append, Array.val_to_slice,
      show (156#usize : Usize).val = 156 from rfl] using xofBytes_eq hv
  let flag : U8 := if scalarVal s = 0 then 0#u8 else 1#u8
  have bit : flag = 0#u8 ∨ flag = 1#u8 := by unfold flag; split <;> simp
  obtain ⟨secret, esc, eZero, eNonzero, hsecret⟩ :=
    rust_scalar_conditional_select_spec hz hs bit
  have ef : (do let isZero ← scalar.Scalar.is_zero s
                subtle.Choice.Insts.CoreOpsBitNotChoice.not isZero) = ok flag := by
    by_cases z : scalarVal s = 0 <;>
      simp only [flag, rust_scalar_is_zero_spec, z, ite_true, ite_false, bind_ok] <;> rfl
  have encZero (h : flag = 0#u8) : enc = Array.repeat 52#usize 0#u8 := by
    have z : scalarVal s = 0 := by
      by_contra nz
      exact (by decide : (1#u8 : U8) ≠ 0#u8) ((ite_eq_right nz).symm.trans h)
    have eq : quotientPoint P hp = quotientPoint I hi := by rw [lp, z, zero_nsmul, iz]
    obtain ⟨bs, ebs, lbs, _⟩ := rust_solidus_compress_spec I hi
    have ident : toModelPoint I = Edwards.identity := by
      obtain ⟨J, ej, _, lj⟩ := rust_solidus_identity_spec
      exact (congrArg toModelPoint (Result.ok_injective (ei.symm.trans ej))).trans lj
    have zeroBytes : FieldProofs.toByteVector bs =
        FieldProofs.toByteVector (Array.repeat 52#usize 0#u8) := by
      rw [lbs, ident]
      decide
    have bsZero : bs = Array.repeat 52#usize 0#u8 := by
      apply array_ext_of_reads
      intro i hi
      apply UScalar.eq_of_val_eq
      have bytes := congrArg (fun b : Vector UInt8 52 => b[i]) zeroBytes
      rw [FieldProofs.vector_byte _ i hi, FieldProofs.vector_byte _ i hi] at bytes
      exact congrArg UInt8.toNat bytes
    obtain ⟨_, _, _, invariant⟩ := rust_solidus_compress_spec P hp
    exact Result.ok_injective (eenc.symm.trans
      ((invariant I hi ((quotientPoint_eq hp hi).mp eq)).trans (bsZero ▸ ebs)))
  have public_run : sig.mask_bytes_52 enc flag = ok enc := by
    rw [mask_bytes_spec enc flag bit]
    apply congrArg ok
    apply array_ext_of_reads
    intro i h
    rcases bit with zeroFlag | oneFlag
    · simp only [byteArray_get _ _ _ h, mask, zeroFlag, show (0#u8 : U8) ≠ 1#u8 by decide,
        ite_false, encZero zeroFlag, FieldProofs.read_repeat _ _ h]
    · simp only [byteArray_get _ _ _ h, mask, oneFlag, ite_true]
  have run : sig.SigningKey.from_bytes seed =
      ok ⟨⟨secret, byteArray 52#usize (fun i => mask flag hash[104 + i]!), ⟨decoded.value, enc⟩⟩, flag⟩ := by
    simp only [sig.SigningKey.from_bytes, en, eb, lift, bind_ok,
      zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    change Std.bind (shake256.Shake256.finalize_xof_dst b sig.KEY_TAG (Array.repeat 156#usize 0#u8)) _ = _
    simp only [eh, bind_ok]
    change Std.bind (sig.first_104 hash) (fun wide =>
      Std.bind (scalar.Scalar.from_bytes_mod_order_wide wide) _) = _
    simp only [first_104_spec, bind_ok, es]
    rw [← Std.bind_assoc]
    change Std.bind (do let isZero ← scalar.Scalar.is_zero s
                        subtle.Choice.Insts.CoreOpsBitNotChoice.not isZero) _ = _
    simp only [ef, bind_ok, eP, eenc, mask_prefix_spec hash flag bit, public_run,
      ez, esc, edec, ei, decode, subtle.CtOption.new]
  have scalarEq : scalarVal secret = scalarVal s := by
    by_cases z : scalarVal s = 0
    · rw [eZero (ite_eq_left z)]
      exact lz.trans z.symm
    · rw [eNonzero (ite_eq_right z)]
  exact ⟨_, hash, run, hashVal, by rw [← ls], scalarEq.trans ls, rfl,
    ⟨hsecret, hdec, ldec.trans (lp.trans (congrArg (· • generator) scalarEq.symm)), reencode⟩,
    ⟨decoded, edec, accepted, rfl⟩, encZero⟩



private theorem decaf_double_y_ne {P : Edwards.Coords} (hP : OnCurve P) :
    (Edwards.double P).y ≠ 0 := by
  intro hy
  have hz := (Edwards.double_complete hP).1
  change (P.x ^ 2 + P.y ^ 2) * (P.x ^ 2 + P.y ^ 2 - P.z ^ 2 * 2) ≠ 0 at hz
  have hxy : P.x ^ 2 = P.y ^ 2 := by
    change (P.x ^ 2 + P.y ^ 2) * (P.x ^ 2 - P.y ^ 2) = 0 at hy
    rcases PrimeP.zero_product hy with h | h
    · simp [h] at hz
    · exact sub_eq_zero.mp h
  obtain ⟨x, y, hc, eq⟩ := Edwards.chart hP
  rw [eq] at hxy
  change (P.z * x) ^ 2 = (P.z * y) ^ 2 at hxy
  have hxy' : x ^ 2 = y ^ 2 := by
    have h : P.z^2 * (x^2 - y^2) = 0 := by grobner
    have hz : P.z^2 ≠ 0 := fun zero => PrimeP.mul_ne hP.1 hP.1 (by grobner)
    exact sub_eq_zero.mp ((PrimeP.zero_product h).resolve_left hz)
  apply PrimeP.one_minus_d_nonsquare (1 - PrimeP.d * x ^ 2)
  unfold Edwards.AffineCurve at hc
  rw [← hxy'] at hc
  grobner

private theorem decaf_two_torsion (X : Decaf.Point) (h : (2 : Nat) • X = 0) : X = 0 := by
  induction X using Quotient.inductionOn with
  | h P =>
    let Q := P.val
    have hp := P.property.1
    have he := P.property.2
    have h' : decafClass (scalarAction 2 Q) (scalarAction_onCurve 2 hp)
        (Decaf.even_scalarAction 2 hp he) = 0 := (decafClass_scalarAction 2 hp he).trans h
    have p2 : ProjEq (scalarAction 2 Q) (Edwards.double Q) := by
      change ProjEq (Edwards.add (Edwards.add Edwards.identity Q) Q) (Edwards.double Q)
      exact Edwards.projEq_trans (Edwards.add_complete hp hp)
        (Edwards.add_projEq_compat (Edwards.add_complete Edwards.identity_onCurve hp) hp hp hp
          (Edwards.add_identity_left hp) (Edwards.projEq_refl _))
        (Edwards.projEq_symm (Edwards.double_eq_add_self hp))
    have dx : (Edwards.double Q).x = 0 := by
      have ca := (decafClass_eq (scalarAction_onCurve 2 hp) Edwards.identity_onCurve
        (Decaf.even_scalarAction 2 hp he) Decaf.even_identity).mp h'
      have em := Decaf.decafEq_trans (Edwards.double_complete hp) (scalarAction_onCurve 2 hp)
        Edwards.identity_onCurve
        (decaf_of_projective (Edwards.double_complete hp) (scalarAction_onCurve 2 hp) (Edwards.projEq_symm p2)) ca
      simpa only [Decaf.DecafEq, Edwards.identity, mul_one, mul_zero] using em
    have qy : Q.y ≠ 0 := by
      obtain ⟨T, ht, eq⟩ := (Decaf.isEven_iff_projective_double hp).mp he
      intro hy
      apply decaf_double_y_ne ht
      have := eq.2
      rw [hy, zero_mul] at this
      exact (PrimeP.zero_product this.symm).resolve_right hp.1
    have e : Q.x = 0 := by
      change ((Q.x + Q.y)^2 - (Q.x^2 + Q.y^2)) *
        (Q.x^2 + Q.y^2 - Q.z^2 * 2) = 0 at dx
      have hz := (Edwards.double_complete hp).1
      change (Q.x^2 + Q.y^2) * (Q.x^2 + Q.y^2 - Q.z^2 * 2) ≠ 0 at hz
      have hj : Q.x^2 + Q.y^2 - Q.z^2 * 2 ≠ 0 := fun h => hz (by rw [h, mul_zero])
      have hx := (PrimeP.zero_product dx).resolve_right hj
      have prod : (2 : PrimeP.F) * (Q.x * Q.y) = 0 := by grobner
      exact (PrimeP.zero_product ((PrimeP.zero_product prod).resolve_left (by decide))).resolve_right qy
    apply (decafClass_eq hp Edwards.identity_onCurve he Decaf.even_identity).mpr
    change Q.x * 1 = Q.y * 0
    rw [e, mul_zero, zero_mul]

theorem generator_order : addOrderOf generator = n := by
  apply (addOrderOf_eq_iff Solidus416Math.n_pos).mpr
  refine ⟨generator_period, fun k hk hkn eq => ?_⟩
  obtain ⟨G, _, _, _, hG, _, _, smaller, _, _, _⟩ := rust_solidus_generator_spec
  have h := (decafClass_eq (scalarAction_onCurve k Decaf.generator_onCurve) Edwards.identity_onCurve
    (Decaf.even_scalarAction k Decaf.generator_onCurve Decaf.even_generator) Decaf.even_identity).mp
    ((decafClass_scalarAction k Decaf.generator_onCurve Decaf.even_generator).trans eq)
  rw [hG] at smaller
  exact smaller k hkn hk h

private theorem canonical_decaf_bytes {P : Edwards.Coords} (hp : OnCurve P) (he : Decaf.IsEven P) :
    let value := PrimeP.leBytes (Decaf.compress P)
    value < p ∧ value % 2 = 0 := by
  obtain ⟨Q, h, _⟩ := Decaf.decompress_compress hp he
  rw [Decaf.decompress] at h
  split at h
  · rename_i good
    exact ⟨good.1, by
      have even := PrimeP.isNeg_false.mp good.2.1
      change (PrimeP.leBytes (Decaf.compress P) % p) % 2 = 0 at even
      rwa [Nat.mod_eq_of_lt good.1] at even⟩
  · contradiction

attribute [local irreducible] Decaf.compress PrimeP.leBytes

private def decafIndex : Decaf.Point → Fin ((p + 1) / 2) :=
  Quotient.lift
    (fun P => ⟨PrimeP.leBytes (Decaf.compress P.val) / 2, by
      have h := (canonical_decaf_bytes P.property.1 P.property.2).1
      exact Nat.div_lt_of_lt_mul (by omega)⟩)
    (fun P Q h => by
      change Decaf.DecafEq P.val Q.val at h
      apply Fin.ext
      change PrimeP.leBytes (Decaf.compress P.val) / 2 = PrimeP.leBytes (Decaf.compress Q.val) / 2
      exact congrArg (fun b => PrimeP.leBytes b / 2)
        (Decaf.compress_invariant P.property.1 Q.property.1 h))

private theorem decafIndex_injective : Function.Injective decafIndex := by
  intro P Q
  induction P using Quotient.inductionOn with
  | h P =>
    induction Q using Quotient.inductionOn with
    | h Q =>
      intro same
      have half := congrArg Fin.val same
      change PrimeP.leBytes (Decaf.compress P.val) / 2 = PrimeP.leBytes (Decaf.compress Q.val) / 2 at half
      have ep := (canonical_decaf_bytes P.property.1 P.property.2).2
      have eq := (canonical_decaf_bytes Q.property.1 Q.property.2).2
      have whole : PrimeP.leBytes (Decaf.compress P.val) = PrimeP.leBytes (Decaf.compress Q.val) := by omega
      have sameBytes : Decaf.compress P.val = Decaf.compress Q.val := by
        simpa only [PrimeP.toLEBytes_leBytes] using congrArg (PrimeP.toLEBytes 52) whole
      obtain ⟨R, er, lr⟩ := Decaf.decompress_compress P.property.1 P.property.2
      obtain ⟨S, es, ls⟩ := Decaf.decompress_compress Q.property.1 Q.property.2
      rw [sameBytes] at er
      have hrs := Option.some.inj (er.symm.trans es)
      subst S
      exact (decafClass_eq P.property.1 Q.property.1 P.property.2 Q.property.2).mpr
        (Decaf.decafEq_trans P.property.1 (Decaf.decompress_onCurve er) Q.property.1 (Decaf.decafEq_symm lr) ls)

theorem decaf_period (X : Decaf.Point) : n • X = 0 := by
  let : Finite Decaf.Point := Finite.of_injective decafIndex decafIndex_injective
  have upper := Nat.card_le_card_of_injective decafIndex decafIndex_injective
  rw [Nat.card_fin] at upper
  have three : (p + 1) / 2 < 3 * n := by decide
  have size := Nat.card_pos (α := Decaf.Point)
  obtain ⟨k, hk⟩ : n ∣ Nat.card Decaf.Point := by
    rw [← generator_order]
    exact addOrderOf_dvd_natCard generator
  have kn : k < 3 := by
    have h := lt_of_le_of_lt upper three
    rw [hk, Nat.mul_comm 3 n] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have killed : Nat.card Decaf.Point • X = 0 := card_nsmul_eq_zero'
  rw [hk] at killed
  have kpos : k ≠ 0 := by rintro rfl; rw [hk, Nat.mul_zero] at size; exact Nat.lt_irrefl _ size
  have cases : k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl
  · rwa [Nat.mul_one] at killed
  · rw [Nat.mul_comm, ← smul_smul] at killed
    exact decaf_two_torsion _ killed


theorem verify_with_context_spec (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (hA : ValidSolidusRust key.point) :
    if 255 < ctx.val.length then key.verify_with_context msg ctx signature = ok (.Err .InvalidContext)
    else if InvalidEncoding signature then key.verify_with_context msg ctx signature = ok (.Err .InvalidSignature)
    else ∃ R s c, ∃ hR : ValidSolidusRust R, CheckTerms key msg ctx signature R s c ∧
      key.verify_with_context msg ctx signature =
        ok (if scalarVal s • generator = quotientPoint R hR + scalarVal c • quotientPoint key.point hA
          then .Ok () else .Err .VerificationFailed) := by
  have spec := verification_terms_spec key msg ctx signature
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h]
    exact verify_with_context_rejects_context key msg ctx signature h
  · rw [ite_eq_right h] at spec ⊢
    by_cases bad : InvalidEncoding signature
    · rw [ite_eq_left bad]
      exact verify_with_context_rejects_encoding key msg ctx signature (Nat.le_of_not_gt h) bad
    · rw [ite_eq_right bad] at spec ⊢
      obtain ⟨R, s, c, run, hs⟩ := spec
      exact ⟨R, s, c, hs.2.1.1, hs, verification_equation_spec key msg ctx signature
        R s c run hA hs.2.1.1 hs.2.2.1 hs.2.2.2.2.1 (decaf_period _)⟩


def signatureBytes (r s : Bytes52) (flag : U8) : sig.Signature :=
  byteArray 104#usize (fun i => mask flag (if i < 52 then r[i]! else s[i - 52]!))

theorem sign_inner_loop_spec (r s : Bytes52) (flag : U8) (bit : flag = 0#u8 ∨ flag = 1#u8) :
    sig.SigningKey.sign_inner_loop r s flag (Array.repeat 104#usize 0#u8) 0#usize =
      ok (signatureBytes r s flag) := by
  unfold sig.SigningKey.sign_inner_loop
  let inv (state : sig.Signature × Usize) :=
    ∀ k < state.2.val, k < 52 →
      state.1[k]! = mask flag r[k]! ∧ state.1[52 + k]! = mask flag s[k]!
  apply bounded_loop _ inv (fun state => 52 - state.2.val)
  · rintro ⟨out, i⟩ hinv
    change (∀ k < i.val, k < 52 → _) at hinv
    by_cases h : i < 52#usize
    · have hk : i.val < 52 := h
      obtain ⟨j, ej, lj⟩ := next_small i (by omega)
      obtain ⟨off, eo, lo⟩ := offset_small 52#usize i (by change 52 + i.val ≤ 4294967295; omega)
      have hi : i.val < (104#usize : Usize).val := by change i.val < 104; omega
      have hoff : off.val < (104#usize : Usize).val := by rw [lo]; change 52 + i.val < 104; omega
      let mid := out.set i (mask flag r[i.val]!)
      let next := mid.set off (mask flag s[i.val]!)
      refine Or.inr ⟨(next, j), ?_, ?_, ?_⟩
      · simp only [sig.SigningKey.sign_inner_loop.body, h, ite_true, index_ok r i h, index_ok s i h,
          bind_ok, byte_mask _ _ bit,
          update_ok _ i _ hi, eo, update_ok _ off _ hoff, ej, next, mid, mask]
      · intro k hkj klim
        change k < j.val at hkj
        change next[k]! = _ ∧ next[52 + k]! = _
        have different₁ : off.val ≠ k := by rw [lo]; change 52 + i.val ≠ k; omega
        have different₂ : i.val ≠ 52 + k := by omega
        unfold next mid
        rw [Array.getElem!_Nat_set_ne _ _ _ _ different₁]
        by_cases same : i.val = k
        · have same' : off.val = 52 + k := by rw [lo, same]; rfl
          rw [FieldProofs.read_set _ _ _ _ same (by change k < 104; omega),
            FieldProofs.read_set _ _ _ _ same' (by change 52 + k < 104; omega), same]
          exact ⟨rfl, rfl⟩
        · have diff' : off.val ≠ 52 + k := by rw [lo]; change 52 + i.val ≠ 52 + k; omega
          rw [Array.getElem!_Nat_set_ne _ _ _ _ same, Array.getElem!_Nat_set_ne _ _ _ _ diff',
            Array.getElem!_Nat_set_ne _ _ _ _ different₂]
          exact hinv k (by omega) klim
      · change 52 - j.val < 52 - i.val
        omega
    · apply Or.inl
      have hi : 52 ≤ i.val := Nat.le_of_not_gt h
      have eq : out = signatureBytes r s flag := by
        apply array_ext_of_reads
        intro k hk
        change k < 104 at hk
        rw [signatureBytes, byteArray_get _ _ _ hk]
        by_cases ks : k < 52
        · rw [ite_eq_left ks]
          exact (hinv k (by omega) ks).1
        · rw [ite_eq_right ks]
          have v := (hinv (k - 52) (by omega) (by omega)).2
          rwa [show 52 + (k - 52) = k by omega] at v
      simp only [sig.SigningKey.sign_inner_loop.body, ite_eq_right h, eq]
  · intro k h
    exact (Nat.not_lt_zero _ h).elim

theorem signatureWindows (r s : Bytes52) :
    window (signatureBytes r s 1#u8) 0 52#usize = r ∧
    window (signatureBytes r s 1#u8) 52 52#usize = s := by
  constructor <;> apply array_ext_of_reads <;> intro i hi
  · change i < 52 at hi
    rw [window_get _ _ _ hi, signatureBytes, byteArray_get _ _ _ (by change 0 + i < 104; omega)]
    simp only [Nat.zero_add, ite_eq_left hi, mask, ite_true]
  · change i < 52 at hi
    rw [window_get _ _ _ hi, signatureBytes, byteArray_get _ _ _ (by change 52 + i < 104; omega)]
    simp only [ite_eq_right (show ¬ 52 + i < 52 by omega), Nat.add_sub_cancel_left,
      mask, ite_true]

theorem signature_from_components_spec (r : solidus.CompressedSolidus) (s : scalar.Scalar)
    (hs : ValidScalar s) :
    ∃ signature response, sig.Signature.from_components r s = ok signature ∧
      scalar.Scalar.to_bytes s = ok response ∧ bytesToNat response = scalarVal s ∧
      window signature 0 52#usize = r ∧ window signature 52 52#usize = response := by
  obtain ⟨response, er, value⟩ := rust_scalar_to_bytes_spec s hs
  have copy : sig.Signature.from_components_loop r response =
      sig.SigningKey.sign_inner_loop r response 1#u8 := by
    unfold sig.Signature.from_components_loop sig.SigningKey.sign_inner_loop
    simp only [sig.Signature.from_components_loop.body, sig.SigningKey.sign_inner_loop.body,
      byte_mask _ _ (Or.inr rfl), ite_true, bind_ok]
  refine ⟨signatureBytes r response 1#u8, response, ?_, er, value, signatureWindows r response⟩
  simp only [sig.Signature.from_components, solidus.CompressedSolidus.as_bytes, er, bind_ok, copy,
    sign_inner_loop_spec r response 1#u8 (Or.inr rfl)]

theorem signature_from_point_components_spec (point : Point) (s : scalar.Scalar)
    (hp : ValidSolidusRust point) (hs : ValidScalar s) :
    ∃ r signature response, solidus.SolidusPoint.compress point = ok r ∧
      sig.Signature.from_components r s = ok signature ∧ scalar.Scalar.to_bytes s = ok response ∧
      bytesToNat response = scalarVal s ∧ window signature 0 52#usize = r ∧
      window signature 52 52#usize = response := by
  obtain ⟨r, er, _, _⟩ := rust_solidus_compress_spec point hp
  obtain ⟨signature, response, spec⟩ := signature_from_components_spec r s hs
  exact ⟨r, signature, response, er, spec⟩

def nonceDst (aux : Option Bytes52) : Slice U8 :=
  match aux with
  | none => sig.NONCE_TAG
  | some _ => sig.HEDGED_NONCE_TAG

def nonceTag (aux : Option Bytes52) : List U8 :=
  match aux with
  | none => ascii "Solidus416/nonce"
  | some _ => ascii "Solidus416/hedged-nonce"

private theorem nonceDst_val (aux : Option Bytes52) : (nonceDst aux).val = nonceTag aux := by
  cases aux
  · simp only [nonceDst, nonceTag, sig.NONCE_TAG.eq_def]
    rfl
  · simp only [nonceDst, nonceTag, sig.HEDGED_NONCE_TAG.eq_def]
    rfl

def noncePrefix (key : sig.SigningKey) (aux : Option Bytes52) : List U8 :=
  match aux with
  | none => key.prefix.val
  | some bytes => key.prefix.val ++ bytes.val

def nonceInput (key : sig.SigningKey) (msg ctx : Slice U8) (aux : Option Bytes52) : List U8 :=
  noncePrefix key aux ++ key.public.bytes.val ++ [contextByte ctx] ++ ctx.val ++ msg.val

def SigningSpec (key : sig.SigningKey) (msg ctx : Slice U8) (aux : Option Bytes52)
    (out : subtle.CtOption sig.Signature) : Prop :=
  ∃ R rb sb,
    ∃ hR : ValidSolidusRust R, solidus.SolidusPoint.compress R = ok rb ∧
      let r := hashScalar (nonceTag aux) (nonceInput key msg ctx aux)
      let c := signatureChallenge rb key.public msg ctx
      quotientPoint R hR = r • generator ∧
      bytesToNat sb = (r + c * scalarVal key.scalar) % n ∧
      out.flag = (if r = 0 ∨ scalarVal key.scalar = 0 then 0#u8 else 1#u8) ∧
      out.value = signatureBytes rb sb out.flag

private theorem sign_inner_spec (key : sig.SigningKey) (msg ctx : Slice U8) (aux : Option Bytes52)
    (nonce : shake256.Shake256) (hk : ValidScalar key.scalar)
    (hNonce : ValidSponge nonce (noncePrefix key aux)) :
    ∃ out, sig.SigningKey.sign_inner key msg ctx (contextBytes ctx) nonce (nonceDst aux) = ok out ∧
      SigningSpec key msg ctx aux out := by
  obtain ⟨a, ea, ha⟩ := Shake256Proofs.update_spec _ _ key.public.bytes.to_slice hNonce
  obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec _ _ (contextBytes ctx).to_slice ha
  obtain ⟨d, ed, hd⟩ := Shake256Proofs.update_spec _ _ ctx hb
  obtain ⟨e, ee, he⟩ := Shake256Proofs.update_spec _ _ msg hd
  obtain ⟨hash, eh, lh⟩ := Shake256Proofs.finalize_xof_dst_spec _ _ (nonceDst aux) (Array.repeat 104#usize 0#u8) he
    (by decide) (by rw [nonceDst_val]; cases aux <;> simp only [nonceTag] <;> decide)
  obtain ⟨r, er, hr, lr⟩ := rust_scalar_from_bytes_mod_order_wide_spec hash
  obtain ⟨R, eR, hR, lR⟩ := quotient_mul_base r hr
  obtain ⟨rb, eB, _, _⟩ := rust_solidus_compress_spec R hR
  obtain ⟨c, ec, hc, lc⟩ := challenge_spec rb key.public.bytes msg ctx (contextBytes ctx)
  obtain ⟨ca, eca, hca, lca⟩ := ScalarProofs.rust_scalar_mul_spec hc hk
  obtain ⟨s, es, hs, ls⟩ := ScalarProofs.rust_scalar_add_spec hr hca
  obtain ⟨sb, esb, lsb⟩ := rust_scalar_to_bytes_spec s hs
  have rVal : ScalarProofs.toNatRust r = hashScalar (nonceTag aux) (nonceInput key msg ctx aux) := by
    rw [lr, bytes_nat_list, xofBytes_eq lh]
    simp only [hashScalar, nonceDst_val, nonceInput, Array.val_to_slice, contextBytes, Array.make_val, List.append_assoc]
    rfl
  have cVal : ScalarProofs.toNatRust c = signatureChallenge rb key.public msg ctx := by
    simpa only [signatureChallenge, contextBytes, Array.make_val] using lc
  have sVal : bytesToNat sb =
      (hashScalar (nonceTag aux) (nonceInput key msg ctx aux) + signatureChallenge rb key.public msg ctx *
        scalarVal key.scalar) % n := by
    rw [lsb, ls, lca, rVal, cVal]
    change (_ + (signatureChallenge _ _ _ _ * scalarVal key.scalar) % n) % n = _
    exact Nat.add_mod_mod ..
  let flag : U8 := if ScalarProofs.toNatRust r = 0 ∨ ScalarProofs.toNatRust key.scalar = 0 then 0#u8 else 1#u8
  have bit : flag = 0#u8 ∨ flag = 1#u8 := by unfold flag; split <;> simp
  have valid : subtle.Choice.Insts.CoreOpsBitNotChoice.not
      ((if ScalarProofs.toNatRust r = 0 then 1#u8 else 0#u8) |||
        (if ScalarProofs.toNatRust key.scalar = 0 then 1#u8 else 0#u8)) = ok flag := by
    unfold flag
    by_cases z : ScalarProofs.toNatRust r = 0 <;>
      by_cases k : ScalarProofs.toNatRust key.scalar = 0 <;> simp only [z, k, ite_true, ite_false,
        true_or, false_or] <;> rfl
  refine ⟨⟨signatureBytes rb sb flag, flag⟩, ?_, R, rb, sb, hR, eB, ?_, sVal, ?_, rfl⟩
  · simp only [sig.SigningKey.sign_inner, lift, bind_ok, ea, eb, ed, ee,
      zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    change Std.bind (shake256.Shake256.finalize_xof_dst e (nonceDst aux) (Array.repeat 104#usize 0#u8)) _ = _
    rw [eh, bind_ok]
    change Std.bind (scalar.Scalar.from_bytes_mod_order_wide hash) _ = _
    simp only [er, eR, eB, ec, eca, es, esb, bind_ok, rust_scalar_is_zero_spec,
      subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor, valid,
      sign_inner_loop_spec rb sb flag bit, subtle.CtOption.new]
  · exact lR.trans (congrArg (· • generator) rVal)
  · unfold flag
    rw [rVal]

theorem nonce_prefix (key : sig.SigningKey) :
    ∃ sponge, (do
      let st ← shake256.Shake256.new
      shake256.Shake256.update st key.prefix.to_slice) = ok sponge ∧
      ValidSponge sponge key.prefix.val := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨out, eo, ho⟩ := Shake256Proofs.update_spec _ _ key.prefix.to_slice hn
  exact ⟨out, by simp only [en, eo, bind_ok],
    by simpa only [List.nil_append, Array.val_to_slice] using ho⟩

theorem hedged_nonce_prefix (key : sig.SigningKey) (aux : Bytes52) :
    ∃ sponge, (do
      let st ← (do
        let st ← shake256.Shake256.new
        shake256.Shake256.update st key.prefix.to_slice)
      shake256.Shake256.update st aux.to_slice) = ok sponge ∧
      ValidSponge sponge (key.prefix.val ++ aux.val) := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec _ _ key.prefix.to_slice hn
  obtain ⟨c, ec, hc⟩ := Shake256Proofs.update_spec _ _ aux.to_slice hb
  exact ⟨c, by simp only [en, eb, ec, bind_ok],
    by simpa only [List.nil_append, Array.val_to_slice] using hc⟩

theorem sign_spec (key : sig.SigningKey) (msg : Slice U8) (hk : ValidScalar key.scalar) :
    ∃ out, key.sign msg = ok out ∧ SigningSpec key msg emptyContext none out := by
  obtain ⟨sponge, es, hs⟩ := nonce_prefix key
  obtain ⟨out, eo, ho⟩ := sign_inner_spec key msg emptyContext none sponge hk hs
  refine ⟨out, ?_, ho⟩
  simp only [sig.SigningKey.sign, lift, bind_ok]
  change Std.bind shake256.Shake256.new (fun a =>
    Std.bind (shake256.Shake256.update a key.prefix.to_slice) _) = _
  rw [← Std.bind_assoc]
  rw [es, bind_ok]
  exact eo

theorem sign_hedged_spec (key : sig.SigningKey) (msg : Slice U8) (aux : Bytes52)
    (hk : ValidScalar key.scalar) :
    ∃ out, key.sign_hedged msg aux = ok out ∧ SigningSpec key msg emptyContext (some aux) out := by
  obtain ⟨sponge, es, hs⟩ := hedged_nonce_prefix key aux
  obtain ⟨out, eo, ho⟩ := sign_inner_spec key msg emptyContext (some aux) sponge hk hs
  refine ⟨out, ?_, ho⟩
  simp only [sig.SigningKey.sign_hedged, lift, bind_ok]
  change Std.bind shake256.Shake256.new (fun a =>
    Std.bind (shake256.Shake256.update a key.prefix.to_slice) (fun c =>
      Std.bind (shake256.Shake256.update c aux.to_slice) _)) = _
  rw [← Std.bind_assoc, ← Std.bind_assoc]
  rw [es, bind_ok]
  exact eo

theorem sign_with_context_spec (key : sig.SigningKey) (msg ctx : Slice U8) (hk : ValidScalar key.scalar) :
    if 255 < ctx.val.length then key.sign_with_context msg ctx = ok (.Err .InvalidContext)
    else ∃ out, key.sign_with_context msg ctx = ok (.Ok out) ∧ SigningSpec key msg ctx none out := by
  have guard := context_len_spec ctx
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h] at guard ⊢
    simp only [sig.SigningKey.sign_with_context, guard, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      residual_err]
  · rw [ite_eq_right h] at guard ⊢
    obtain ⟨sponge, es, hs⟩ := nonce_prefix key
    obtain ⟨out, eo, ho⟩ := sign_inner_spec key msg ctx none sponge hk hs
    refine ⟨out, ?_, ho⟩
    simp only [sig.SigningKey.sign_with_context, guard, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, lift]
    change Std.bind shake256.Shake256.new (fun a =>
      Std.bind (shake256.Shake256.update a key.prefix.to_slice) _) = _
    rw [← Std.bind_assoc]
    simp only [nonceDst] at eo
    rw [es, bind_ok, eo, bind_ok]

theorem sign_hedged_with_context_spec (key : sig.SigningKey) (msg ctx : Slice U8) (aux : Bytes52)
    (hk : ValidScalar key.scalar) :
    if 255 < ctx.val.length then key.sign_hedged_with_context msg ctx aux = ok (.Err .InvalidContext)
    else ∃ out, key.sign_hedged_with_context msg ctx aux = ok (.Ok out) ∧
      SigningSpec key msg ctx (some aux) out := by
  have guard := context_len_spec ctx
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h] at guard ⊢
    simp only [sig.SigningKey.sign_hedged_with_context, guard, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      residual_err]
  · rw [ite_eq_right h] at guard ⊢
    obtain ⟨sponge, es, hs⟩ := hedged_nonce_prefix key aux
    obtain ⟨out, eo, ho⟩ := sign_inner_spec key msg ctx (some aux) sponge hk hs
    refine ⟨out, ?_, ho⟩
    simp only [sig.SigningKey.sign_hedged_with_context, guard, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, lift]
    change Std.bind shake256.Shake256.new (fun a =>
      Std.bind (shake256.Shake256.update a key.prefix.to_slice) (fun c =>
        Std.bind (shake256.Shake256.update c aux.to_slice) _)) = _
    rw [← Std.bind_assoc, ← Std.bind_assoc]
    simp only [nonceDst] at eo
    rw [es, bind_ok, eo, bind_ok]



def patchBytes {size : Usize} (base count : Nat) (source : Nat → U8) (initial : Array U8 size) :
    Array U8 size :=
  byteArray size fun i => if base ≤ i ∧ i < base + count then source (i - base) else initial[i]!

theorem finish_patch {S : Type} {size : Usize} (base count : Nat)
    (body : S → Result (ControlFlow S (Array U8 size))) (state : Array U8 size → Usize → S)
    (source : Nat → U8) (initial : Array U8 size)
    (step : ∀ out i, i.val < count → ∃ j k, j.val = i.val + 1 ∧ k.val = base + i.val ∧
      body (state out i) = ok (cont (state (out.set k (source i.val)) j)))
    (stop : ∀ out i, count ≤ i.val → body (state out i) = ok (done out)) :
    loop body (state initial 0#usize) = ok (patchBytes base count source initial) := by
  let expected (i k : Nat) := if base ≤ k ∧ k < base + i then source (k - base) else initial[k]!
  let inv (out : Array U8 size) (i : Usize) := ∀ k < size.val, out[k]! = expected i.val k
  have run (out : Array U8 size) (i : Usize) (hi : i.val ≤ count) (h : inv out i) :
      loop body (state out i) = ok (patchBytes base count source initial) := by
    generalize eq : count - i.val = remaining
    induction remaining generalizing out i with
    | zero =>
      have full : i.val = count := by omega
      have same : out = patchBytes base count source initial := by
        apply array_ext_of_reads
        intro k hk
        rw [h k hk, full, patchBytes, byteArray_get _ _ _ hk]
      rw [← same]
      exact FieldProofs.loop_last (stop out i (by omega))
    | succ remaining ih =>
      have lt : i.val < count := by omega
      obtain ⟨j, k, lj, lk, run⟩ := step out i lt
      apply FieldProofs.loop_next run
      apply ih _ j (by omega) _ (by omega)
      intro m hm
      by_cases same : k.val = m
      · rw [FieldProofs.read_set _ _ _ _ same hm]
        have pos : base ≤ m ∧ m < base + j.val := by omega
        simp only [expected, ite_eq_left pos, show m - base = i.val by omega]
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ same, h m hm]
        have eq : (base ≤ m ∧ m < base + i.val) ↔ (base ≤ m ∧ m < base + j.val) := by omega
        simp only [expected, eq]
  apply run initial 0#usize (Nat.zero_le _)
  intro k _
  simp only [expected, show (0#usize : Usize).val = 0 from rfl, Nat.add_zero,
    show ¬ (base ≤ k ∧ k < base) by omega, ite_false]

def le64 (x : Usize) : List U8 := (core.num.U64.to_le_bytes (UScalar.cast .U64 x)).val

theorem le64_spec (x : Usize) : (le64 x).length = 8 ∧ FieldProofs.decodeBytes (le64 x) = x.val := by
  refine ⟨Array.property _, ?_⟩
  let bytes := core.num.U64.to_le_bytes (UScalar.cast .U64 x)
  have same : FieldProofs.decodeBytes bytes.val = FieldProofs.bytesToNat bytes := by
    simp only [FieldProofs.decodeBytes_leDigits, Array.property, FieldProofs.bytesToNat, Array.getElem!_Nat_eq]
  refine same.trans ((FieldProofs.to_le_bytes64_value _).trans ?_)
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth, x.bv_toNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) System.Platform.numBits_le)

theorem half_agg_transcript_spec (count : Usize) :
    ∃ st, sig.half_agg_transcript count = ok st ∧
      ValidSponge st (le64 count) := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec _ _
    (core.num.U64.to_le_bytes (UScalar.cast .U64 count)).to_slice hn
  exact ⟨b, by simp only [sig.half_agg_transcript, en, eb, lift, bind_ok],
    by simpa only [le64, Array.val_to_slice, List.nil_append] using hb⟩

def halfAggEntry (key : sig.VerifyingKey) (ctx msg : Slice U8) (r : Bytes52) : List U8 :=
  key.bytes.val ++ r.val ++ [contextByte ctx] ++ ctx.val ++ le64 (Slice.len msg) ++ msg.val

theorem half_agg_transcript_entry_spec (st : shake256.Shake256) (acc : List U8) (h : ValidSponge st acc)
    (key : sig.VerifyingKey) (ctx msg : Slice U8) (r : Bytes52) :
    if 255 < ctx.val.length then sig.half_agg_transcript_entry st key ctx msg r = ok (.Err .InvalidContext, st)
    else ∃ out, sig.half_agg_transcript_entry st key ctx msg r = ok (.Ok (), out) ∧
      ValidSponge out (acc ++ halfAggEntry key ctx msg r) := by
  have ectx := context_len_spec ctx
  by_cases bad : 255 < ctx.val.length
  · rw [ite_eq_left bad] at ectx ⊢
    simp only [sig.half_agg_transcript_entry, ectx, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      residual_err]
  · rw [ite_eq_right bad] at ectx ⊢
    obtain ⟨a, ea, ha⟩ := Shake256Proofs.update_spec _ _ key.bytes.to_slice h
    obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec _ _ r.to_slice ha
    obtain ⟨c, ec, hc⟩ := Shake256Proofs.update_spec _ _ (contextBytes ctx).to_slice hb
    obtain ⟨d, ed, hd⟩ := Shake256Proofs.update_spec _ _ ctx hc
    obtain ⟨e, ee, he⟩ := Shake256Proofs.update_spec _ _
      (core.num.U64.to_le_bytes (UScalar.cast .U64 (Slice.len msg))).to_slice hd
    obtain ⟨out, eo, ho⟩ := Shake256Proofs.update_spec _ _ msg he
    exact ⟨out, by simp only [sig.half_agg_transcript_entry, ectx, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, lift, ea, eb, ec, ed, ee, eo],
      by simpa only [halfAggEntry, le64, Array.val_to_slice, contextBytes, Array.make_val,
        List.append_assoc] using ho⟩

theorem half_agg_weight_spec (transcript : Array U8 64#usize) (idx : Usize) :
    ∃ z, sig.half_agg_weight transcript idx = ok z ∧ ValidScalar z ∧
      scalarVal z = hashScalar (ascii "Solidus416/half-agg-weight") (transcript.val ++ le64 idx) := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec _ _ transcript.to_slice hn
  obtain ⟨d, ed, hd⟩ := Shake256Proofs.update_spec _ _
    (core.num.U64.to_le_bytes (UScalar.cast .U64 idx)).to_slice hb
  obtain ⟨hash, eh, lh⟩ := Shake256Proofs.finalize_xof_dst_spec _ _ sig.HALF_AGG_WEIGHT_TAG (Array.repeat 104#usize 0#u8) hd
    (by decide) (by rw [sig.HALF_AGG_WEIGHT_TAG.eq_def]; decide)
  obtain ⟨z, ez, hz, lz⟩ := rust_scalar_from_bytes_mod_order_wide_spec hash
  have tag : sig.HALF_AGG_WEIGHT_TAG.val = ascii "Solidus416/half-agg-weight" := by
    rw [sig.HALF_AGG_WEIGHT_TAG.eq_def]
    rfl
  refine ⟨z, ?_, hz, ?_⟩
  · simp only [sig.half_agg_weight, en, eb, ed, eh, lift, bind_ok]
    exact ez
  · change ScalarProofs.toNatRust z = _
    rw [lz, bytes_nat_list, xofBytes_eq lh]
    simp only [hashScalar, tag, le64, Array.val_to_slice, List.nil_append]
    rfl

theorem half_agg_entry_terms_spec (key : sig.VerifyingKey) (ctx msg : Slice U8)
    (r : Bytes52) (z : scalar.Scalar) (hz : ValidScalar z) :
    if 255 < ctx.val.length then sig.half_agg_entry_terms key ctx msg r z = ok (.Err .InvalidContext)
    else if Decaf.decompress (FieldProofs.toByteVector r) = none then
      sig.half_agg_entry_terms key ctx msg r z = ok (.Err .InvalidSignature)
    else ∃ R zc, sig.half_agg_entry_terms key ctx msg r z = ok (.Ok (R, zc)) ∧
      Commitment r R ∧ ValidScalar zc ∧ scalarVal zc = (scalarVal z * signatureChallenge r key msg ctx) % n := by
  have guard := context_len_spec ctx
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h] at guard ⊢
    simp only [sig.half_agg_entry_terms, guard, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      residual_err]
  · rw [ite_eq_right h] at guard ⊢
    obtain ⟨bad, good⟩ := decode_commitment_spec r
    by_cases hr : Decaf.decompress (FieldProofs.toByteVector r) = none
    · rw [ite_eq_left hr]
      simp only [sig.half_agg_entry_terms, guard, bind_ok, bad.mpr hr,
        core.result.Result.Insts.CoreOpsTry.branch, residual_err]
    · rw [ite_eq_right hr]
      obtain ⟨R, er, hR, encR⟩ := good (Option.isSome_iff_ne_none.mpr hr)
      obtain ⟨c, ec, hc, lc⟩ := challenge_spec r key.bytes msg ctx (contextBytes ctx)
      obtain ⟨zc, ez, hv, lz⟩ := rust_scalar_mul_trait_spec hz hc
      have lc' : ScalarProofs.toNatRust c = signatureChallenge r key msg ctx := by
        simpa only [signatureChallenge, contextBytes, Array.make_val, scalarVal] using lc
      exact ⟨R, zc, by simp only [sig.half_agg_entry_terms, guard, er, ec, ez, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch], ⟨hR, encR⟩, hv, by rw [scalarVal, lz, lc']⟩



theorem compressed_is_canonical (P : Point) (hP : ValidSolidusRust P) (bs : Bytes52)
    (e : solidus.SolidusPoint.compress P = ok bs) :
    (Decaf.decompress (FieldProofs.toByteVector bs)).isSome := by
  obtain ⟨w, opt, ew, eo, flag, _⟩ := rust_solidus_quotient_roundtrip P hP
  have sameW := ok_injective (ew.symm.trans e)
  subst w
  obtain ⟨out, eout, _, accept, _⟩ := ct_decode_point bs
  have sameOut := ok_injective (eout.symm.trans eo)
  subst out
  exact accept.mp flag

theorem equal_compression (P Q : Point) (hp : ValidSolidusRust P) (hq : ValidSolidusRust Q)
    (eq : solidus.SolidusPoint.compress P = solidus.SolidusPoint.compress Q) :
    quotientPoint P hp = quotientPoint Q hq := by
  obtain ⟨a, ea, la, _⟩ := rust_solidus_compress_spec P hp
  obtain ⟨b, eb, lb, _⟩ := rust_solidus_compress_spec Q hq
  have e := ok_injective (ea.symm.trans (eq.trans eb))
  have same := la.symm.trans ((congrArg FieldProofs.toByteVector e).trans lb)
  obtain ⟨R, er, hr⟩ := Decaf.decompress_compress hp.1.2 hp.2
  obtain ⟨S, es, hs⟩ := Decaf.decompress_compress hq.1.2 hq.2
  rw [same] at er
  have samePoint := Option.some.inj (er.symm.trans es)
  subst S
  exact (quotientPoint_eq hp hq).mpr
    (Decaf.decafEq_trans hp.1.2 (Decaf.decompress_onCurve er) hq.1.2 (Decaf.decafEq_symm hr) hs)

theorem response_equation (G : Decaf.Point) (period : n • G = 0) (r a c : Nat) :
    ((r + c * a) % n) • G = r • G + c • (a • G) := by
  rw [nsmul_mod period, add_nsmul, Nat.mul_comm c a, mul_nsmul]

theorem signing_spec_verifies (key : sig.SigningKey) (msg ctx : Slice U8) (aux : Option Bytes52)
    (out : subtle.CtOption sig.Signature) (hkey : DerivedKey key) (hctx : ctx.val.length ≤ 255)
    (h : SigningSpec key msg ctx aux out) (accepted : out.flag = 1#u8) :
    key.public.verify_with_context msg ctx out.value = ok (.Ok ()) := by
  obtain ⟨_, hA, lA, _⟩ := hkey
  obtain ⟨R, rb, sb, hR, eR, lR, ls, _, wire⟩ := h
  rw [accepted] at wire
  have windows := signatureWindows rb sb
  have wr : window out.value 0 52#usize = rb := by rw [wire, windows.1]
  have ws : window out.value 52 52#usize = sb := by rw [wire, windows.2]
  have goodR := Option.isSome_iff_ne_none.mp (compressed_is_canonical R hR rb eR)
  have goodS : bytesToNat sb < n := by rw [ls]; exact Nat.mod_lt _ Solidus416Math.n_pos
  have enc : ¬ InvalidEncoding out.value := by
    unfold InvalidEncoding
    rw [wr, ws]
    exact fun bad => bad.elim goodR (Nat.not_le.mpr goodS)
  have verify := verify_with_context_spec key.public msg ctx out.value hA
  rw [ite_eq_right (Nat.not_lt.mpr hctx), ite_eq_right enc] at verify
  obtain ⟨R', s, c, hR', terms, check⟩ := verify
  obtain ⟨_, ⟨_, encR⟩, _, valS, _, valC⟩ := terms
  rw [wr] at encR valC
  rw [ws] at valS
  have sameR := equal_compression R' R hR' hR (encR.trans eR.symm)
  rw [valS, valC, ls, sameR, lR, lA, response_equation _ generator_period] at check
  exact check.trans (congrArg ok (ite_eq_left rfl))

theorem sign_verify_completeness (key : sig.SigningKey) (msg : Slice U8)
    (hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (run : key.sign msg = ok out) (accepted : out.flag = 1#u8) :
    key.public.verify msg out.value = ok (.Ok ()) := by
  obtain ⟨t, e, spec⟩ := sign_spec key msg hkey.1
  have same := ok_injective (run.symm.trans e)
  subst t
  rw [verify_spec]
  exact signing_spec_verifies key msg emptyContext none out hkey (by decide) spec accepted

theorem sign_hedged_verify_completeness (key : sig.SigningKey) (msg : Slice U8) (aux : Bytes52)
    (hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (run : key.sign_hedged msg aux = ok out) (accepted : out.flag = 1#u8) :
    key.public.verify msg out.value = ok (.Ok ()) := by
  obtain ⟨t, e, spec⟩ := sign_hedged_spec key msg aux hkey.1
  have same := ok_injective (run.symm.trans e)
  subst t
  rw [verify_spec]
  exact signing_spec_verifies key msg emptyContext (some aux) out hkey (by decide) spec accepted

theorem sign_with_context_verify_completeness (key : sig.SigningKey) (msg ctx : Slice U8)
    (hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (run : key.sign_with_context msg ctx = ok (.Ok out)) (accepted : out.flag = 1#u8) :
    key.public.verify_with_context msg ctx out.value = ok (.Ok ()) := by
  have spec := sign_with_context_spec key msg ctx hkey.1
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h, run] at spec
    cases ok_injective spec
  · rw [ite_eq_right h] at spec
    obtain ⟨t, e, ht⟩ := spec
    have same : out = t := by cases ok_injective (run.symm.trans e); rfl
    subst t
    exact signing_spec_verifies key msg ctx none out hkey (Nat.le_of_not_gt h) ht accepted

theorem sign_hedged_with_context_verify_completeness (key : sig.SigningKey) (msg ctx : Slice U8)
    (aux : Bytes52) (hkey : DerivedKey key) (out : subtle.CtOption sig.Signature)
    (run : key.sign_hedged_with_context msg ctx aux = ok (.Ok out)) (accepted : out.flag = 1#u8) :
    key.public.verify_with_context msg ctx out.value = ok (.Ok ()) := by
  have spec := sign_hedged_with_context_spec key msg ctx aux hkey.1
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h, run] at spec
    cases ok_injective spec
  · rw [ite_eq_right h] at spec
    obtain ⟨t, e, ht⟩ := spec
    have same : out = t := by cases ok_injective (run.symm.trans e); rfl
    subst t
    exact signing_spec_verifies key msg ctx (some aux) out hkey (Nat.le_of_not_gt h) ht accepted

private theorem padded_weight (weight : U128) :
    ∃ bs, sig.batch_entry_terms_loop (Array.repeat 52#usize 0#u8) (core.num.U128.to_le_bytes weight)
        0#usize = ok bs ∧ bytesToNat bs = weight.val := by
  let le := core.num.U128.to_le_bytes weight
  let zero := Array.repeat 52#usize 0#u8
  let wide := patchBytes 0 16 (fun i => le[i]!) zero
  have loopEq : sig.batch_entry_terms_loop zero le 0#usize = ok wide := by
    unfold sig.batch_entry_terms_loop
    apply finish_patch 0 16 _ (fun out i => (out, i)) (fun i => le[i]!) zero
    · intro out i hi
      obtain ⟨j, ej, vj⟩ := next_small i (by omega)
      exact ⟨j, i, vj, (Nat.zero_add _).symm, by
        simp only [sig.batch_entry_terms_loop.body, show i < 16#usize from hi, ite_true,
          index_ok le i hi, bind_ok, update_ok out i _ (by change i.val < 52; omega), ej]⟩
    · intro out i hi
      simp only [sig.batch_entry_terms_loop.body, ite_eq_right (show ¬ i < 16#usize from Nat.not_lt.mpr hi)]
  have leVal : bytesToNat le = weight.val := by
    rw [bytes_nat_list, ← FieldProofs.fromLEBytes_nat]
    have eq : le.val.map U8.bv = weight.bv.toLEBytes := by
      simp only [le, core.num.U128.to_le_bytes, Array.from_val, List.map_map]
      rw [show U8.bv ∘ UScalar.mk = id from rfl, List.map_id]
    rw [eq]
    simpa only [BitVec.toNat_cast, UScalar.val] using
      congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (by decide) weight.bv)
  refine ⟨wide, loopEq, ?_⟩
  rw [← leVal]

  have unify {N : Usize} (bs : Array U8 N) : bytesToNat bs = FieldProofs.bytesToNat bs := by
    rw [bytes_nat_list]
    simp only [FieldProofs.decodeBytes_leDigits, Array.property, FieldProofs.bytesToNat, Array.getElem!_Nat_eq]
  rw [unify wide, unify le]
  change FieldProofs.leDigits 256 (16 + 36) (fun i => wide[i]!.val) =
    FieldProofs.leDigits 256 16 (fun i => le[i]!.val)
  rw [FieldProofs.leDigits_append]
  have low : FieldProofs.leDigits 256 16 (fun i => wide[i]!.val) = FieldProofs.leDigits 256 16 (fun i => le[i]!.val) := by
    apply FieldProofs.leDigits_congr _ _
    intro i h
    have bound : i < (52#usize : Usize).val := by change i < 52; omega
    have read : wide[i]! = (if 0 ≤ i ∧ i < 0 + 16 then le[i - 0]! else zero[i]!) :=
      byteArray_get _ _ i bound
    rw [read, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
  have high : FieldProofs.leDigits 256 36 (fun i => wide[16 + i]!.val) = 0 := by
    have eq : FieldProofs.leDigits 256 36 (fun i => wide[16 + i]!.val) =
        FieldProofs.leDigits 256 36 (fun _ => 0) := by
      apply FieldProofs.leDigits_congr _ _
      intro i h
      have bound : 16 + i < (52#usize : Usize).val := by change 16 + i < 52; omega
      have read : wide[16 + i]! =
          (if 0 ≤ 16 + i ∧ 16 + i < 0 + 16 then le[16 + i - 0]! else zero[16 + i]!) :=
        byteArray_get _ _ (16 + i) bound
      rw [read, ite_eq_right (by omega), FieldProofs.read_repeat 0#u8 (16 + i) bound]
      rfl
    rw [eq]
    rfl
  rw [low, high, Nat.mul_zero, Nat.add_zero]

theorem batch_entry_terms_spec (key : sig.VerifyingKey) (msg ctx : Slice U8)
    (signature : sig.Signature) (weight : U128) :
    if 255 < ctx.val.length then sig.batch_entry_terms key msg ctx signature weight = ok (.Err .InvalidContext)
    else if InvalidEncoding signature then sig.batch_entry_terms key msg ctx signature weight = ok (.Err .InvalidSignature)
    else ∃ R s c out, sig.batch_entry_terms key msg ctx signature weight = ok (.Ok out) ∧
      CheckTerms key msg ctx signature R s c ∧
      out.key_point = key.point ∧ out.commitment_point = R ∧
      ValidScalar out.base_scalar ∧ ValidScalar out.key_scalar ∧ ValidScalar out.commitment_scalar ∧
      scalarVal out.base_scalar = (weight.val * scalarVal s) % n ∧
      (scalarVal out.key_scalar + weight.val * scalarVal c) % n = 0 ∧
      (scalarVal out.commitment_scalar + weight.val) % n = 0 := by
  have terms := verification_terms_spec key msg ctx signature
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left h] at terms ⊢
    simp only [sig.batch_entry_terms, terms, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, residual_err]
  · rw [ite_eq_right h] at terms ⊢
    by_cases bad : InvalidEncoding signature
    · rw [ite_eq_left bad] at terms ⊢
      simp only [sig.batch_entry_terms, terms, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, residual_err]
    · rw [ite_eq_right bad] at terms ⊢
      obtain ⟨R, s, c, run, spec⟩ := terms
      obtain ⟨bs, ebs, lbs⟩ := padded_weight weight
      obtain ⟨z, ez, hz, lz⟩ := rust_scalar_from_bytes_mod_order_spec bs
      have wlt : weight.val < n := weight.bv.isLt.trans (by decide)
      have lz' : ScalarProofs.toNatRust z = weight.val := by rw [lz, lbs, Nat.mod_eq_of_lt wlt]
      obtain ⟨zs, ezs, hzs, lzs⟩ := rust_scalar_mul_trait_spec hz spec.2.2.1
      obtain ⟨zc, ezc, hzc, lzc⟩ := rust_scalar_mul_trait_spec hz spec.2.2.2.2.1
      obtain ⟨nc, enc, hnc, lnc⟩ := rust_scalar_neg_trait_spec hzc
      obtain ⟨nz, enz, hnz, lnz⟩ := rust_scalar_neg_trait_spec hz
      refine ⟨R, s, c, ⟨zs, nc, key.point, nz, R⟩, ?_, spec, rfl, rfl, hzs, hnc, hnz, ?_, ?_, ?_⟩
      · simp only [sig.batch_entry_terms, run, bind_ok, lift, core.result.Result.Insts.CoreOpsTry.branch]
        change Std.bind (sig.batch_entry_terms_loop (Array.repeat 52#usize 0#u8)
          (core.num.U128.to_le_bytes weight) 0#usize) _ = _
        simp only [ebs, ez, ezs, ezc, enc, enz, bind_ok]
      · change ScalarProofs.toNatRust zs = _
        rw [lzs, lz']
      · rw [lzc, lz', Nat.add_mod_mod] at lnc
        exact lnc
      · rw [lz'] at lnz
        exact lnz

theorem batch_weighted_equation (weight s c b k r : Nat) (R A : Decaf.Point)
    (base : b = weight * s % n) (key : (k + weight * c) % n = 0) (commit : (r + weight) % n = 0) :
    b • generator + k • A + r • R = weight • (s • generator - (R + c • A)) := by
  rw [base, nsmul_mod generator_period, nsmul_neg (decaf_period A) key, nsmul_neg (decaf_period R) commit,
    smul_sub, smul_add, ← mul_nsmul, ← mul_nsmul, Nat.mul_comm s weight, Nat.mul_comm c weight]
  abel


end Solidus416Core.SigProofs
