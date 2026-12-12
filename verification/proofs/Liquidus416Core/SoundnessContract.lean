import Liquidus416Core.ContractBridge

/-! # Liquidus416 soundness contract

An equation with `ok` is a claim about the function extracted from Rust MIR.
A valid field or scalar input uses a canonical seven-limb representation.
-/

open Aeneas Aeneas.Std Result liquidus416
open scoped BigOperators

namespace Liquidus416Core.SoundnessContract

set_option Elab.async false
set_option exponentiation.threshold 1024

def pL : Nat :=
  42307582002575910332922579714097346549017899709713998034217522710281512856295463049753891817547981643775955664749539200474189

def nL : Nat :=
  10576895500643977583230644928524336637254474927428499508554380652286506645962430691450561702146127910697614965284797643059053

open private order from Liquidus416Core.ScalarProofs

private theorem field_prime_model : Solidus416Math.n = pL := rfl
private theorem field_modulus_model : FieldProofs.p = pL := rfl
private theorem scalar_modulus_model : order = nL := rfl
private theorem scalar_order_model : Solidus416Math.nL = nL := rfl

def leBytes {n : Usize} (bs : Array U8 n) : Nat :=
  ∑ i ∈ Finset.range n.val, bs[i]!.val * 256 ^ i

def fieldVal (a : field.FieldElement) : Nat :=
  ∑ i ∈ Finset.range 7, a[i]!.val * 2 ^ (64 * i)

def validField (a : field.FieldElement) : Prop := fieldVal a < pL

def scalarVal (s : scalar.Scalar) : Nat :=
  ∑ i ∈ Finset.range 7, s[i]!.val * 2 ^ (64 * i)

def validScalar (s : scalar.Scalar) : Prop := scalarVal s < nL

def onTwistedEdwards (P : edwards.ExtendedPoint) : Prop :=
  let x := fieldVal P.x
  let y := fieldVal P.y
  let z := fieldVal P.z
  let t := fieldVal P.t
  x < pL ∧ y < pL ∧ z < pL ∧ t < pL ∧ z ≠ 0 ∧
    (x * y) % pL = (z * t) % pL ∧
    (y^2 + 12918 * t^2) % pL = (x^2 + z^2) % pL

def edwardsEq (P Q : edwards.ExtendedPoint) : Prop :=
  (fieldVal P.x * fieldVal Q.z) % pL = (fieldVal Q.x * fieldVal P.z) % pL ∧
  (fieldVal P.y * fieldVal Q.z) % pL = (fieldVal Q.y * fieldVal P.z) % pL

private abbrev Coordinates := Nat × Nat × Nat × Nat

private def coordinates (P : edwards.ExtendedPoint) : Coordinates :=
  (fieldVal P.x, fieldVal P.y, fieldVal P.z, fieldVal P.t)

private def sumCoords (P Q : Coordinates) : Coordinates :=
  let (x, y, z, t) := P
  let (u, v, w, s) := Q
  let a := (y + pL - x) * (v + pL - u) % pL
  let b := (y + x) * (v + u) % pL
  let c := (pL - 25836 * t * s % pL) % pL
  let d := 2 * z * w % pL
  let e := (b + pL - a) % pL
  let f := (d + pL - c) % pL
  let g := (d + c) % pL
  let h := (b + a) % pL
  (e * f % pL, g * h % pL, f * g % pL, e * h % pL)

private def multiple (P : Coordinates) : Nat → Coordinates
  | 0 => (0, 1, 1, 0)
  | k + 1 => sumCoords (multiple P k) P

private def identityCoordinates (P : Coordinates) : Prop :=
  let (x, y, z, _) := P
  x = 0 ∧ y = z

def inPrimeSubgroup (P : edwards.ExtendedPoint) : Prop :=
  onTwistedEdwards P ∧ identityCoordinates (multiple (coordinates P) nL)

theorem field_modulus_prime : ∀ k, 1 < k → k < pL → ¬ k ∣ pL :=
  Solidus416Math.n_prime

theorem subgroup_order_prime : ∀ k, 1 < k → k < nL → ¬ k ∣ nL :=
  Solidus416Math.nL_prime

private theorem scalar_model (a : scalar.Scalar) :
    ScalarProofs.toNatRust a = scalarVal a :=
  ContractBridge.scalar_sum a

private theorem scalar_valid_model (a : scalar.Scalar) :
    ScalarProofs.ValidRust a ↔ validScalar a := by
  unfold ScalarProofs.ValidRust validScalar
  rw [scalar_model]
  rfl

private theorem byte_model {n : Usize} (bs : Array U8 n) :
    FieldProofs.bytesToNat bs = leBytes bs :=
  ContractBridge.bytes_sum bs

theorem scalar_from_u64 (v : U64) :
    ∃ r, scalar.Scalar.from_u64 v = ok r ∧ validScalar r ∧ scalarVal r = v.val := by
  simpa only [scalar_model, scalar_valid_model] using ScalarProofs.rust_scalar_from_u64_spec v

theorem scalar_zero : ∃ r, scalar.Scalar.ZERO = ok r ∧ validScalar r ∧ scalarVal r = 0 := by
  simpa only [scalar_model, scalar_valid_model] using ScalarProofs.rust_scalar_zero_spec

theorem scalar_minus_one :
    ∃ r, scalar.Scalar.MINUS_ONE = ok r ∧ validScalar r ∧ scalarVal r = nL - 1 := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using ScalarProofs.rust_scalar_minus_one_spec

theorem scalar_to_bytes (a : scalar.Scalar) (h : validScalar a) :
    ∃ bs, scalar.Scalar.to_bytes a = ok bs ∧ leBytes bs = scalarVal a := by
  simpa only [scalar_model, byte_model] using
    ScalarProofs.rust_scalar_to_bytes_spec a ((scalar_valid_model a).mpr h)

theorem scalar_from_canonical_bytes (bs : Array U8 52#usize) :
    ∃ r, scalar.Scalar.from_canonical_bytes bs = ok r ∧ validScalar r.value ∧
      r.flag = (if leBytes bs < nL then 1#u8 else 0#u8) ∧
      scalarVal r.value = (if leBytes bs < nL then leBytes bs else 0) := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model, byte_model, FieldProofs.choiceOfBool,
    decide_eq_true_eq] using ScalarProofs.rust_scalar_from_canonical_bytes_spec bs

theorem scalar_from_bytes_mod_order (bs : Array U8 52#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order bs = ok r ∧ validScalar r ∧
      scalarVal r = leBytes bs % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model, byte_model] using
    ScalarProofs.rust_scalar_from_bytes_mod_order_spec bs

theorem scalar_from_bytes_mod_order_wide (bs : Array U8 104#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order_wide bs = ok r ∧ validScalar r ∧
      scalarVal r = leBytes bs % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model, byte_model] using
    ScalarProofs.rust_scalar_from_bytes_mod_order_wide_spec bs

theorem scalar_add (a b : scalar.Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, scalar.Scalar.add a b = ok r ∧ validScalar r ∧
      scalarVal r = (scalarVal a + scalarVal b) % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    ScalarProofs.rust_scalar_add_spec ((scalar_valid_model a).mpr ha) ((scalar_valid_model b).mpr hb)

theorem scalar_sub (a b : scalar.Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, scalar.Scalar.sub a b = ok r ∧ validScalar r ∧
      scalarVal r = (scalarVal a + nL - scalarVal b) % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    ScalarProofs.rust_scalar_sub_spec ((scalar_valid_model a).mpr ha) ((scalar_valid_model b).mpr hb)

theorem scalar_mul (a b : scalar.Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, scalar.Scalar.mul a b = ok r ∧ validScalar r ∧
      scalarVal r = (scalarVal a * scalarVal b) % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    ScalarProofs.rust_scalar_mul_spec ((scalar_valid_model a).mpr ha) ((scalar_valid_model b).mpr hb)

theorem scalar_double (a : scalar.Scalar) (ha : validScalar a) :
    ∃ r, scalar.Scalar.double a = ok r ∧ validScalar r ∧
      scalarVal r = (scalarVal a + scalarVal a) % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    (ScalarProofs.rust_scalar_double_spec a ((scalar_valid_model a).mpr ha))

theorem scalar_square (a : scalar.Scalar) (ha : validScalar a) :
    ∃ r, scalar.Scalar.square a = ok r ∧ validScalar r ∧
      scalarVal r = (scalarVal a * scalarVal a) % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    (ScalarProofs.rust_scalar_square_spec a ((scalar_valid_model a).mpr ha))

theorem scalar_neg (a : scalar.Scalar) (ha : validScalar a) :
    ∃ r, scalar.Scalar.neg a = ok r ∧ validScalar r ∧ scalarVal r = (nL - scalarVal a) % nL := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    ScalarProofs.rust_scalar_neg_spec ((scalar_valid_model a).mpr ha)

theorem scalar_invert (a : scalar.Scalar) (ha : validScalar a) :
    ∃ r, scalar.Scalar.invert a = ok r ∧ validScalar r ∧
      (if scalarVal a = 0 then scalarVal r = 0 else (scalarVal r * scalarVal a) % nL = 1) := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    ScalarProofs.rust_scalar_invert_spec a ((scalar_valid_model a).mpr ha)

theorem scalar_batch_invert (inputs : Slice scalar.Scalar)
    (hv : ∀ i < inputs.val.length, validScalar inputs.val[i]!) :
    ∃ out, scalar.Scalar.batch_invert inputs = ok out ∧ out.val.length = inputs.val.length ∧
      (∀ i < out.val.length, validScalar out.val[i]!) ∧
      ∀ i < inputs.val.length,
        if scalarVal inputs.val[i]! = 0 then scalarVal out.val[i]! = 0
        else (scalarVal out.val[i]! * scalarVal inputs.val[i]!) % nL = 1 := by
  simpa only [scalar_model, scalar_valid_model, scalar_modulus_model] using
    (ScalarProofs.rust_scalar_batch_invert_spec inputs fun i hi => (scalar_valid_model _).mpr (hv i hi))

theorem scalar_is_zero (a : scalar.Scalar) :
    scalar.Scalar.is_zero a = ok (if scalarVal a = 0 then 1#u8 else 0#u8) := by
  simpa only [scalar_model] using ScalarProofs.rust_scalar_is_zero_spec a

theorem scalar_bit (a : scalar.Scalar) (i : Usize) :
    scalar.Scalar.bit a i =
      ok (if i.val < 412 ∧ (scalarVal a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  simpa only [scalar_model] using ScalarProofs.rust_scalar_bit_raw_spec a i

theorem scalar_ct_eq (a b : scalar.Scalar) :
    scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if scalarVal a = scalarVal b then 1#u8 else 0#u8) := by
  simpa only [scalar_model] using ScalarProofs.rust_scalar_ct_eq_spec a b

theorem scalar_conditional_select (a b : scalar.Scalar) (flag : Bool) :
    scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b
      (if flag then 1#u8 else 0#u8) = ok (if flag then b else a) :=
  ScalarProofs.rust_scalar_conditional_select_spec a b flag

private theorem field_model (a : field.FieldElement) :
    FieldProofs.toNatRust a = fieldVal a :=
  ContractBridge.field_sum a

private theorem field_valid_model (a : field.FieldElement) :
    FieldProofs.ValidRust a ↔ validField a := by
  unfold FieldProofs.ValidRust validField
  rw [field_model]
  rfl

private theorem field_canonical (a : field.FieldElement) (h : FieldProofs.ValidRust a) :
    (FieldProofs.toField a).val = fieldVal a :=
  (ContractBridge.field_canonical_val a h).trans (field_model a)

open field (FieldElement)

theorem field_to_bytes (a : FieldElement) (ha : validField a) :
    ∃ bs, FieldElement.to_bytes a = ok bs ∧ leBytes bs = fieldVal a := by
  simpa only [byte_model, field_model] using
    FieldProofs.rust_to_bytes_spec a ((field_valid_model a).mpr ha)

theorem field_from_bytes_canonical (bs : Array U8 52#usize) :
    ∃ r, FieldElement.from_bytes_canonical bs = ok r ∧ validField r.value ∧
      r.flag = (if leBytes bs < pL then 1#u8 else 0#u8) ∧
      fieldVal r.value = (if leBytes bs < pL then leBytes bs else 0) := by
  simpa only [field_model, field_valid_model, field_modulus_model, byte_model, FieldProofs.choiceOfBool,
    decide_eq_true_eq] using FieldProofs.rust_from_bytes_canonical_spec bs

theorem field_from_bytes_mod_p (bs : Array U8 52#usize) :
    ∃ r, FieldElement.from_bytes_mod_p bs = ok r ∧ validField r ∧ fieldVal r = leBytes bs % pL := by
  simpa only [field_model, field_valid_model, field_modulus_model, byte_model] using FieldProofs.rust_from_bytes_mod_p_spec bs

theorem field_from_bytes_mod_p_wide (bs : Array U8 104#usize) :
    ∃ r, FieldElement.from_bytes_mod_p_wide bs = ok r ∧ validField r ∧ fieldVal r = leBytes bs % pL := by
  simpa only [field_model, field_valid_model, field_modulus_model, byte_model] using FieldProofs.rust_from_bytes_mod_p_wide_spec bs

theorem field_add (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.add a b = ok r ∧ validField r ∧ fieldVal r = (fieldVal a + fieldVal b) % pL := by
  have va := (field_valid_model a).mpr ha
  have vb := (field_valid_model b).mpr hb
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_add_spec a b va vb
  exact ⟨r, e, (field_valid_model r).mp hr, by
    simpa only [field_canonical _ hr, field_canonical _ va, field_canonical _ vb, Fin.val_add, field_prime_model]
      using congrArg Fin.val eq⟩

theorem field_mul (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.mul a b = ok r ∧ validField r ∧ fieldVal r = (fieldVal a * fieldVal b) % pL := by
  have va := (field_valid_model a).mpr ha
  have vb := (field_valid_model b).mpr hb
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_mul_spec a b va vb
  exact ⟨r, e, (field_valid_model r).mp hr, by
    simpa only [field_canonical _ hr, field_canonical _ va, field_canonical _ vb, Fin.val_mul, field_prime_model]
      using congrArg Fin.val eq⟩

theorem field_square (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.square a = ok r ∧ validField r ∧ fieldVal r = fieldVal a^2 % pL := by
  have va := (field_valid_model a).mpr ha
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_square_spec a va
  exact ⟨r, e, (field_valid_model r).mp hr, by
    simpa only [field_canonical _ hr, field_canonical _ va, Fin.val_pow, field_prime_model] using congrArg Fin.val eq⟩

theorem field_invert (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.invert a = ok r ∧ validField r ∧
      (if fieldVal a = 0 then fieldVal r = 0 else (fieldVal r * fieldVal a) % pL = 1) := by
  have va := (field_valid_model a).mpr ha
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_invert_spec a va
  exact ⟨r, e, (field_valid_model r).mp hr, by
    simpa only [field_model, field_prime_model] using ContractBridge.inverse_to_arithmetic a r va hr eq⟩

theorem field_sqrt_ratio_i (u v : FieldElement) (hu : validField u) (hv : validField v) :
    ∃ c r, FieldElement.sqrt_ratio_i u v = ok (c, r) ∧ validField r ∧
      (c = 0#u8 ∨ c = 1#u8) ∧ fieldVal r % 2 = 0 ∧
      (fieldVal v = 0 → c = 0#u8 ∧ fieldVal r = 0) ∧
      (fieldVal v ≠ 0 →
        (c = 1#u8 ↔ ∃ w : Nat, (fieldVal v * w^2) % pL = fieldVal u) ∧
        (fieldVal v * fieldVal r^2) % pL =
          (if c = 1#u8 then fieldVal u
           else (Solidus416Math.SQRT_M1.val * fieldVal u) % pL)) := by
  simpa only [field_model, field_valid_model, field_prime_model] using
    ContractBridge.sqrt_ratio_arithmetic u v ((field_valid_model u).mpr hu)
      ((field_valid_model v).mpr hv)

theorem field_from_u64 (v : U64) :
    ∃ r, FieldElement.from_u64 v = ok r ∧ validField r ∧ fieldVal r = v.val := by
  simpa only [field_valid_model, field_model] using FieldProofs.rust_from_u64_spec v

theorem field_zero : ∃ r, FieldElement.ZERO = ok r ∧ validField r ∧ fieldVal r = 0 := by
  simpa only [FieldElement.ZERO, show (0#u64 : U64).val = 0 from rfl] using field_from_u64 0#u64

theorem field_one : ∃ r, FieldElement.ONE = ok r ∧ validField r ∧ fieldVal r = 1 := by
  simpa only [FieldElement.ONE, show (1#u64 : U64).val = 1 from rfl] using field_from_u64 1#u64

theorem field_minus_one : ∃ r, FieldElement.MINUS_ONE = ok r ∧ validField r ∧ fieldVal r = pL - 1 := by
  obtain ⟨r, e, h, eq⟩ := FieldProofs.rust_minus_one_spec
  refine ⟨r, e, (field_valid_model r).mp h, ?_⟩
  rw [← field_canonical r h, eq]
  rfl

theorem field_sqrt_m1 :
    validField FieldElement.SQRT_M1 ∧ fieldVal FieldElement.SQRT_M1 % 2 = 0 ∧
      fieldVal FieldElement.SQRT_M1 ^ 2 % pL = pL - 1 := by
  obtain ⟨h, e⟩ := FieldProofs.rust_sqrt_m1_spec
  refine ⟨(field_valid_model _).mp h, ?_, ?_⟩
  · rw [← field_canonical _ h, e]
    exact Solidus416Math.SQRT_M1_even
  · rw [← field_canonical _ h, ← field_prime_model, ← Fin.val_pow, e, Solidus416Math.SQRT_M1_sq]
    rfl

theorem field_sub (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.sub a b = ok r ∧ validField r ∧
      fieldVal r = ((pL - fieldVal b) + fieldVal a) % pL := by
  have va := (field_valid_model a).mpr ha
  have vb := (field_valid_model b).mpr hb
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_sub_spec a b va vb
  exact ⟨r, e, (field_valid_model r).mp hr, by
    simpa only [field_canonical _ hr, field_canonical _ va, field_canonical _ vb, Fin.val_sub, field_prime_model]
      using congrArg Fin.val eq⟩

theorem field_neg (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.neg a = ok r ∧ validField r ∧ fieldVal r = (pL - fieldVal a) % pL := by
  have va := (field_valid_model a).mpr ha
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_neg_spec a va
  exact ⟨r, e, (field_valid_model r).mp hr, by
    simpa only [field_canonical _ hr, field_canonical _ va, Fin.val_neg', field_prime_model] using congrArg Fin.val eq⟩

theorem field_double (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.double a = ok r ∧ validField r ∧ fieldVal r = (2 * fieldVal a) % pL := by
  simpa only [FieldElement.double, two_mul] using field_add a a ha ha

theorem field_mul_small (a : FieldElement) (k : U32) (ha : validField a) :
    ∃ r, FieldElement.mul_small a k = ok r ∧ validField r ∧ fieldVal r = (fieldVal a * k.val) % pL := by
  have va := (field_valid_model a).mpr ha
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_mul_small_spec a va k
  refine ⟨r, e, (field_valid_model r).mp hr, ?_⟩
  have v := congrArg Fin.val eq
  rw [field_canonical _ hr, Fin.val_mul, field_canonical _ va] at v
  change _ = (fieldVal a * (k.val % pL)) % pL at v
  rwa [Nat.mul_mod_mod] at v

theorem field_pow_p_minus_5_div_8 (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.pow_p_minus_5_div_8 a = ok r ∧ validField r ∧
      fieldVal r = fieldVal a ^ ((pL - 5) / 8) % pL := by
  have va := (field_valid_model a).mpr ha
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_pow_p_minus_5_div_8_spec a va
  exact ⟨r, e, (field_valid_model r).mp hr, by
    simpa only [field_canonical _ hr, field_canonical _ va, Fin.val_pow, field_prime_model, field_modulus_model] using congrArg Fin.val eq⟩

theorem field_ct_eq (a b : FieldElement) (ha : validField a) (hb : validField b) :
    FieldElement.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if fieldVal a = fieldVal b then 1#u8 else 0#u8) := by
  have va := (field_valid_model a).mpr ha
  have vb := (field_valid_model b).mpr hb
  simpa only [FieldProofs.choiceOfBool, decide_eq_true_eq, Fin.ext_iff,
    field_canonical _ va, field_canonical _ vb] using FieldProofs.rust_ct_eq_spec a b va vb

theorem field_is_zero (a : FieldElement) (ha : validField a) :
    FieldElement.is_zero a = ok (if fieldVal a = 0 then 1#u8 else 0#u8) := by
  have va := (field_valid_model a).mpr ha
  simpa only [FieldProofs.choiceOfBool, decide_eq_true_eq, Fin.ext_iff,
    field_canonical _ va, show (0 : Fin Solidus416Math.n).val = 0 from rfl] using
    FieldProofs.rust_is_zero_spec a va

theorem field_is_negative (a : FieldElement) (ha : validField a) :
    FieldElement.is_negative a = ok (if fieldVal a % 2 = 1 then 1#u8 else 0#u8) := by
  have va := (field_valid_model a).mpr ha
  simpa only [FieldProofs.choiceOfBool, Solidus416Math.Liquidus416.isNeg,
    beq_iff_eq, field_canonical _ va] using FieldProofs.rust_is_negative_spec a va

theorem field_ct_abs (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.ct_abs a = ok r ∧ validField r ∧
      fieldVal r = (if fieldVal a % 2 = 1 then (pL - fieldVal a) % pL else fieldVal a) := by
  have va := (field_valid_model a).mpr ha
  obtain ⟨r, e, hr, eq⟩ := FieldProofs.rust_ct_abs_spec a va
  refine ⟨r, e, (field_valid_model r).mp hr, ?_⟩
  rw [← field_canonical _ hr, eq, Solidus416Math.Liquidus416.ct_abs]
  by_cases h : fieldVal a % 2 = 1
  · have sign : Solidus416Math.Liquidus416.isNeg (FieldProofs.toField a) = true := by
      simp only [Solidus416Math.Liquidus416.isNeg, beq_iff_eq, field_canonical _ va, h]
    rw [ite_eq_left sign, ite_eq_left h, Fin.val_neg', field_canonical _ va, field_prime_model]
  · have sign : ¬ Solidus416Math.Liquidus416.isNeg (FieldProofs.toField a) = true := by
      simp only [Solidus416Math.Liquidus416.isNeg, beq_iff_eq, field_canonical _ va, h, not_false_eq_true]
    rw [ite_eq_right sign, ite_eq_right h, field_canonical _ va]

theorem field_conditional_select (a b : FieldElement) (flag : Bool) :
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b
      (if flag then 1#u8 else 0#u8) = ok (if flag then b else a) :=
  FieldProofs.rust_conditional_select_bool a b flag

theorem shake256_keccak (s : Array U64 25#usize) :
    ∃ out, shake256.keccak_f1600 s = ok out ∧
      Shake256Proofs.toState out = Solidus416Math.Shake256.keccakF1600 (Shake256Proofs.toState s) :=
  Shake256Proofs.keccak_f1600_spec s

theorem shake256_new :
    shake256.Shake256.new = ok Shake256Proofs.empty ∧ Shake256Proofs.ValidSponge Shake256Proofs.empty [] :=
  Shake256Proofs.new_spec

theorem shake256_default :
    shake256.Shake256.Insts.CoreDefaultDefault.default = ok Shake256Proofs.empty ∧
      Shake256Proofs.ValidSponge Shake256Proofs.empty [] :=
  Shake256Proofs.default_spec

theorem shake256_update (st : shake256.Shake256) (absorbed : List U8) (data : Slice U8)
    (h : Shake256Proofs.ValidSponge st absorbed) :
    ∃ out, shake256.Shake256.update st data = ok out ∧
      Shake256Proofs.ValidSponge out (absorbed ++ data.val) :=
  Shake256Proofs.update_spec st absorbed data h

theorem shake256_finalize_into (st : shake256.Shake256) (absorbed : List U8)
    (len : Usize) (output : Array U8 len) (h : Shake256Proofs.ValidSponge st absorbed) :
    ∃ out, shake256.Shake256.finalize_into st output = ok (Shake256Proofs.empty, out) ∧
      out.val = (Solidus416Math.Shake256.shake256 (absorbed.map Shake256Proofs.toByte) len.val).map
        Shake256Proofs.fromByte :=
  Shake256Proofs.finalize_into_spec len st output absorbed h

theorem shake256_expand_message_xof (msg dst : Slice U8) {len : Usize} (output : Array U8 len)
    (h : len.val ≤ 65535) :
    ∃ out, shake256.expand_message_xof msg dst output = ok out ∧
      Solidus416Math.Shake256.expandMessageXof
        (msg.val.map Shake256Proofs.toByte) (dst.val.map Shake256Proofs.toByte) len.val =
        some (out.val.map Shake256Proofs.toByte) :=
  Shake256Proofs.expand_message_xof_spec msg dst output h

theorem shake256_expand_message_xof_length_error (msg dst : Slice U8)
    {len : Usize} (output : Array U8 len) (h : 65535 < len.val) :
    shake256.expand_message_xof msg dst output = fail .assertionFailure ∧
      Solidus416Math.Shake256.expandMessageXof (msg.val.map Shake256Proofs.toByte)
        (dst.val.map Shake256Proofs.toByte) len.val = none :=
  Shake256Proofs.expand_message_xof_length_error msg dst output h

open EdwardsProofs (toModelPoint toModelAffine)
open Solidus416Math.Liquidus416 (ProjEq Coords affine add add_affine double neg identity scalarAction)

private theorem on_curve_model (P : edwards.ExtendedPoint) :
    EdwardsProofs.OnCurveRust P ↔ onTwistedEdwards P := by
  constructor
  · intro ⟨h, curve⟩
    exact ⟨(field_valid_model _).mp h.1, (field_valid_model _).mp h.2.1,
      (field_valid_model _).mp h.2.2.1, (field_valid_model _).mp h.2.2.2, by
        simpa only [field_model, field_prime_model] using (ContractBridge.rust_curve_arithmetic P h).mp curve⟩
  · intro ⟨x, y, z, t, curve⟩
    have h : EdwardsProofs.ValidPoint P := ⟨(field_valid_model _).mpr x, (field_valid_model _).mpr y,
      (field_valid_model _).mpr z, (field_valid_model _).mpr t⟩
    exact ⟨h, (ContractBridge.rust_curve_arithmetic P h).mpr (by simpa only [field_model, field_prime_model] using curve)⟩

private theorem edwards_eq_model (P Q : edwards.ExtendedPoint)
    (hp : EdwardsProofs.ValidPoint P) (hq : EdwardsProofs.ValidPoint Q) :
    ProjEq (toModelPoint P) (toModelPoint Q) ↔ edwardsEq P Q := by
  simpa only [field_model, field_prime_model, edwardsEq] using ContractBridge.rust_projective_eq_arithmetic P Q hp hq

private theorem coordinates_model (P : edwards.ExtendedPoint) (h : EdwardsProofs.ValidPoint P) :
    ContractBridge.modelValues (toModelPoint P) = coordinates P := by
  simpa only [field_model, coordinates] using ContractBridge.rust_point_values P h

private theorem multiple_model (P : Coords) (k : Nat) :
    ContractBridge.modelValues (scalarAction k P) =
      multiple (ContractBridge.modelValues P) k := by
  induction k with
  | zero => exact ContractBridge.identity_values
  | succ k ih =>
    rw [scalarAction, multiple, ContractBridge.model_add_arithmetic, ih]
    rfl

private theorem subgroup_period_model (P : edwards.ExtendedPoint) (h : EdwardsProofs.ValidPoint P)
    (k : Nat) : ProjEq (scalarAction k (toModelPoint P)) identity ↔
      identityCoordinates (multiple (coordinates P) k) := by
  have coords : ContractBridge.modelValues (scalarAction k (toModelPoint P)) =
      multiple (coordinates P) k :=
    (multiple_model (toModelPoint P) k).trans (congrArg (fun C => multiple C k) (coordinates_model P h))
  have eq := ContractBridge.eq_identity_arithmetic (scalarAction k (toModelPoint P))
  exact eq.trans (Iff.of_eq (congrArg identityCoordinates coords))

attribute [local irreducible] multiple

private theorem subgroup_model_at (P : edwards.ExtendedPoint) (k : Nat) :
    (EdwardsProofs.OnCurveRust P ∧ ProjEq (scalarAction k (toModelPoint P)) identity) ↔
      (onTwistedEdwards P ∧ identityCoordinates (multiple (coordinates P) k)) := by
  constructor
  · intro ⟨hp, period⟩
    exact ⟨(on_curve_model P).mp hp, (subgroup_period_model P hp.1 k).mp period⟩
  · intro ⟨hp, period⟩
    have h := (on_curve_model P).mpr hp
    exact ⟨h, (subgroup_period_model P h.1 k).mpr period⟩

private theorem subgroup_model (P : edwards.ExtendedPoint) :
    EdwardsProofs.InSubgroup P ↔ inPrimeSubgroup P :=
  (subgroup_model_at P Solidus416Math.nL).trans
    (Iff.of_eq (congrArg (fun k => onTwistedEdwards P ∧
      identityCoordinates (multiple (coordinates P) k)) scalar_order_model))

private theorem batch_values (input output : Nat → FieldElement) (count : Nat)
    (hi : ∀ i < count, FieldProofs.ValidRust (input i))
    (ho : ∀ i < count, FieldProofs.ValidRust (output i))
    (eq : ∀ i < count, FieldProofs.toField (output i) = (FieldProofs.toField (input i))⁻¹) :
    ∀ i < count, if fieldVal (input i) = 0 then fieldVal (output i) = 0
      else (fieldVal (output i) * fieldVal (input i)) % pL = 1 := by
  intro i h
  simpa only [field_model, field_prime_model] using
    ContractBridge.inverse_to_arithmetic (input i) (output i) (hi i h) (ho i h) (eq i h)

theorem field_batch_invert (xs : Slice FieldElement)
    (h : ∀ i < xs.val.length, validField xs.val[i]!) :
    ∃ ys, FieldElement.batch_invert xs = ok ys ∧ ys.val.length = xs.val.length ∧
      (∀ i < ys.val.length, validField ys.val[i]!) ∧
      ∀ i < xs.val.length,
        if fieldVal xs.val[i]! = 0 then fieldVal ys.val[i]! = 0
        else (fieldVal ys.val[i]! * fieldVal xs.val[i]!) % pL = 1 := by
  have valid : ∀ i < xs.val.length, FieldProofs.ValidRust xs.val[i]! :=
    fun i hi => (field_valid_model (xs.val[i]!)).mpr (h i hi)
  obtain ⟨ys, e, len, vy, inv⟩ := FieldProofs.rust_batch_invert_spec xs valid
  have outValid : ∀ i < xs.val.length, FieldProofs.ValidRust ys.val[i]! :=
    fun i hi => vy i (len.symm ▸ hi)
  have values := batch_values (fun i => xs.val[i]!) (fun i => ys.val[i]!)
    xs.val.length valid outValid inv
  exact ⟨ys, e, len, fun i hi => (field_valid_model (ys.val[i]!)).mp (vy i hi), values⟩

private abbrev Point := edwards.ExtendedPoint
private abbrev Affine := edwards.AffinePoint
private abbrev Compressed := edwards.CompressedPoint
private abbrev Subgroup := edwards.SubgroupPoint

theorem edwards_add (P Q : Point) (hp : onTwistedEdwards P) (hq : onTwistedEdwards Q) :
    ∃ R, edwards.ExtendedPoint.add P Q = ok R ∧ onTwistedEdwards R ∧
      coordinates R = sumCoords (coordinates P) (coordinates Q) := by
  have vp := (on_curve_model P).mpr hp
  have vq := (on_curve_model Q).mpr hq
  obtain ⟨R, e, vr, model⟩ := EdwardsProofs.rust_edwards_add_onCurve P Q vp vq
  refine ⟨R, e, (on_curve_model R).mp vr, ?_⟩
  rw [← coordinates_model R vr.1, model, ContractBridge.model_add_arithmetic,
    coordinates_model P vp.1, coordinates_model Q vq.1]
  rfl

theorem edwards_is_torsion_free (P : Point) (hp : onTwistedEdwards P) :
    ∃ c, edwards.ExtendedPoint.is_torsion_free P = ok c ∧ (c = 1#u8 ↔ inPrimeSubgroup P) ∧
      (c = 0#u8 ∨ c = 1#u8) := by
  have hp' := (on_curve_model _).mpr hp
  obtain ⟨c, e, test, bit⟩ := EdwardsProofs.rust_edwards_is_torsion_free_spec P hp'
  exact ⟨c, e, test.trans ⟨fun h => (subgroup_model P).mp ⟨hp', h⟩,
    fun h => ((subgroup_model P).mpr h).2⟩, bit⟩

theorem edwards_conditional_select (P Q : Point) (flag : Bool) :
    edwards.ExtendedPoint.Insts.SubtleConditionallySelectable.conditional_select
      P Q (if flag then 1#u8 else 0#u8) = ok (if flag then Q else P) :=
  EdwardsProofs.rust_edwards_select_spec P Q flag

theorem compressed_ct_eq (a b : Compressed) :
    edwards.CompressedPoint.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) :=
  EdwardsProofs.rust_compressed_ct_eq_spec a b

theorem compressed_conditional_select (a b : Compressed) (flag : Bool) :
    edwards.CompressedPoint.Insts.SubtleConditionallySelectable.conditional_select
      a b (if flag then 1#u8 else 0#u8) = ok (if flag then b else a) :=
  EdwardsProofs.rust_compressed_select_spec a b flag

theorem compressed_to_bytes (bs : Compressed) : edwards.CompressedPoint.to_bytes bs = ok bs :=
  EdwardsProofs.rust_compressed_to_bytes bs

theorem edwards_identity :
    ∃ R, edwards.ExtendedPoint.IDENTITY = ok R ∧ onTwistedEdwards R ∧
      toModelPoint R = identity := by
  obtain ⟨R, e, h, eq⟩ := EdwardsProofs.rust_edwards_identity_spec
  exact ⟨R, e, (on_curve_model R).mp h, eq⟩

theorem edwards_mul_by_cofactor (P : Point) (hp : onTwistedEdwards P) :
    ∃ R, edwards.ExtendedPoint.mul_by_cofactor P = ok R ∧ inPrimeSubgroup R ∧
      ProjEq (toModelPoint R) (scalarAction 4 (toModelPoint P)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_cofactor_subgroup P ((on_curve_model P).mpr hp)
  exact ⟨R, e, (subgroup_model R).mp hR, eq⟩

theorem edwards_sub (P Q : edwards.ExtendedPoint) (hp : onTwistedEdwards P) (hq : onTwistedEdwards Q) :
    ∃ R, edwards.ExtendedPoint.sub P Q = ok R ∧ onTwistedEdwards R ∧
      toModelPoint R = add (toModelPoint P) (neg (toModelPoint Q)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_sub_onCurve P Q
    ((on_curve_model P).mpr hp) ((on_curve_model Q).mpr hq)
  exact ⟨R, e, (on_curve_model R).mp hR, eq⟩

theorem edwards_double (P : edwards.ExtendedPoint) (hp : onTwistedEdwards P) :
    ∃ R, edwards.ExtendedPoint.double P = ok R ∧ onTwistedEdwards R ∧
      toModelPoint R = double (toModelPoint P) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_double_onCurve P
    ((on_curve_model P).mpr hp)
  exact ⟨R, e, (on_curve_model R).mp hR, eq⟩

theorem edwards_neg (P : edwards.ExtendedPoint) (hp : onTwistedEdwards P) :
    ∃ R, edwards.ExtendedPoint.neg P = ok R ∧ onTwistedEdwards R ∧
      toModelPoint R = neg (toModelPoint P) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_neg_onCurve P
    ((on_curve_model P).mpr hp)
  exact ⟨R, e, (on_curve_model R).mp hR, eq⟩

theorem edwards_mul_base (s : scalar.Scalar) (hs : validScalar s) :
    ∃ R, edwards.ExtendedPoint.mul_base s = ok R ∧ onTwistedEdwards R ∧
      ProjEq (toModelPoint R) (scalarAction (scalarVal s) Solidus416Math.Liquidus416.G_E_L) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_mul_base_spec s
    ((scalar_valid_model s).mpr hs)
  exact ⟨R, e, (on_curve_model R).mp hR, by simpa only [scalar_model] using eq⟩

theorem edwards_mul_scalar (P : edwards.ExtendedPoint) (s : scalar.Scalar)
    (hp : onTwistedEdwards P) (hs : validScalar s) :
    ∃ R, edwards.ExtendedPoint.mul_scalar P s = ok R ∧ onTwistedEdwards R ∧
      ProjEq (toModelPoint R) (scalarAction (scalarVal s) (toModelPoint P)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_mul_scalar_spec P s
    ((on_curve_model P).mpr hp) ((scalar_valid_model s).mpr hs)
  exact ⟨R, e, (on_curve_model R).mp hR, by simpa only [scalar_model] using eq⟩

theorem edwards_vartime_mul_scalar (P : edwards.ExtendedPoint) (s : scalar.Scalar)
    (hp : onTwistedEdwards P) (hs : validScalar s) :
    ∃ R, edwards.ExtendedPoint.vartime_mul_scalar P s = ok R ∧ onTwistedEdwards R ∧
      ProjEq (toModelPoint R) (scalarAction (scalarVal s) (toModelPoint P)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_vartime_mul_scalar_spec P s
    ((on_curve_model P).mpr hp) ((scalar_valid_model s).mpr hs)
  exact ⟨R, e, (on_curve_model R).mp hR, by simpa only [scalar_model] using eq⟩

theorem edwards_vartime_double_scalar_mul_basepoint (a : scalar.Scalar) (P : edwards.ExtendedPoint) (b : scalar.Scalar)
    (hp : onTwistedEdwards P) (ha : validScalar a) (hb : validScalar b) :
    ∃ R, edwards.ExtendedPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ onTwistedEdwards R ∧
      ProjEq (toModelPoint R) (add (scalarAction (scalarVal a) (toModelPoint P))
        (scalarAction (scalarVal b) Solidus416Math.Liquidus416.G_E_L)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_edwards_vartime_double_scalar_mul_basepoint_spec a P b
    ((on_curve_model P).mpr hp) ((scalar_valid_model a).mpr ha) ((scalar_valid_model b).mpr hb)
  exact ⟨R, e, (on_curve_model R).mp hR, by simpa only [scalar_model] using eq⟩

theorem subgroup_add (P Q : edwards.SubgroupPoint) (hp : inPrimeSubgroup P) (hq : inPrimeSubgroup Q) :
    ∃ R, edwards.SubgroupPoint.add P Q = ok R ∧ inPrimeSubgroup R ∧
      toModelPoint R = add (toModelPoint P) (toModelPoint Q) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_subgroup_add_spec P Q
    ((subgroup_model P).mpr hp) ((subgroup_model Q).mpr hq)
  exact ⟨R, e, (subgroup_model R).mp hR, eq⟩

theorem subgroup_sub (P Q : edwards.SubgroupPoint) (hp : inPrimeSubgroup P) (hq : inPrimeSubgroup Q) :
    ∃ R, edwards.SubgroupPoint.sub P Q = ok R ∧ inPrimeSubgroup R ∧
      toModelPoint R = add (toModelPoint P) (neg (toModelPoint Q)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_subgroup_sub_spec P Q
    ((subgroup_model P).mpr hp) ((subgroup_model Q).mpr hq)
  exact ⟨R, e, (subgroup_model R).mp hR, eq⟩

theorem subgroup_double (P : edwards.SubgroupPoint) (hp : inPrimeSubgroup P) :
    ∃ R, edwards.SubgroupPoint.double P = ok R ∧ inPrimeSubgroup R ∧
      toModelPoint R = double (toModelPoint P) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_subgroup_double_spec P
    ((subgroup_model P).mpr hp)
  exact ⟨R, e, (subgroup_model R).mp hR, eq⟩

theorem subgroup_neg (P : edwards.SubgroupPoint) (hp : inPrimeSubgroup P) :
    ∃ R, edwards.SubgroupPoint.neg P = ok R ∧ inPrimeSubgroup R ∧
      toModelPoint R = neg (toModelPoint P) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_subgroup_neg_spec P
    ((subgroup_model P).mpr hp)
  exact ⟨R, e, (subgroup_model R).mp hR, eq⟩

theorem subgroup_mul_base (s : scalar.Scalar) (hs : validScalar s) :
    ∃ R, edwards.SubgroupPoint.mul_base s = ok R ∧ inPrimeSubgroup R ∧
      ProjEq (toModelPoint R) (scalarAction (scalarVal s) Solidus416Math.Liquidus416.G_E_L) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_subgroup_mul_base_spec s
    ((scalar_valid_model s).mpr hs)
  exact ⟨R, e, (subgroup_model R).mp hR, by simpa only [scalar_model] using eq⟩

theorem subgroup_mul_scalar (P : edwards.SubgroupPoint) (s : scalar.Scalar)
    (hp : inPrimeSubgroup P) (hs : validScalar s) :
    ∃ R, edwards.SubgroupPoint.mul_scalar P s = ok R ∧ inPrimeSubgroup R ∧
      ProjEq (toModelPoint R) (scalarAction (scalarVal s) (toModelPoint P)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_subgroup_mul_scalar_spec P s
    ((subgroup_model P).mpr hp) ((scalar_valid_model s).mpr hs)
  exact ⟨R, e, (subgroup_model R).mp hR, by simpa only [scalar_model] using eq⟩

theorem subgroup_vartime_double_scalar_mul_basepoint (a : scalar.Scalar) (P : edwards.SubgroupPoint) (b : scalar.Scalar)
    (hp : inPrimeSubgroup P) (ha : validScalar a) (hb : validScalar b) :
    ∃ R, edwards.SubgroupPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ inPrimeSubgroup R ∧
      ProjEq (toModelPoint R) (add (scalarAction (scalarVal a) (toModelPoint P))
        (scalarAction (scalarVal b) Solidus416Math.Liquidus416.G_E_L)) := by
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_subgroup_vartime_double_scalar_mul_basepoint_spec a P b
    ((subgroup_model P).mpr hp) ((scalar_valid_model a).mpr ha) ((scalar_valid_model b).mpr hb)
  exact ⟨R, e, (subgroup_model R).mp hR, by simpa only [scalar_model] using eq⟩

open Solidus416Math.Liquidus416 (compress decompress encodedY encodedSign)

theorem edwards_compress (P : Point) (h : onTwistedEdwards P) :
    ∃ bs, edwards.ExtendedPoint.compress P = ok bs ∧
      FieldProofs.toByteVector bs = compress (toModelPoint P) :=
  EdwardsProofs.rust_edwards_compress_spec P ((on_curve_model P).mpr h)

theorem affine_compress (P : Affine) (hx : validField P.x) (hy : validField P.y) :
    ∃ bs, edwards.AffinePoint.compress P = ok bs ∧
      FieldProofs.toByteVector bs = compress (toModelAffine P) :=
  EdwardsProofs.rust_affine_compress_spec P ⟨(field_valid_model _).mpr hx, (field_valid_model _).mpr hy⟩

theorem compressed_decompress (bs : Compressed) :
    ∃ opt, edwards.CompressedPoint.decompress bs = ok opt ∧ onTwistedEdwards opt.value ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
        decompress (FieldProofs.toByteVector bs) := by
  obtain ⟨opt, e, h, flag, eq⟩ := EdwardsProofs.rust_decompress_spec bs
  exact ⟨opt, e, (on_curve_model _).mp h, flag, eq⟩

private theorem decompression_rejects (bs : Compressed)
    (reject : decompress (FieldProofs.toByteVector bs) = none) :
    ∃ opt, edwards.CompressedPoint.decompress bs = ok opt ∧ opt.flag = 0#u8 := by
  obtain ⟨opt, e, _, bits, eq⟩ := compressed_decompress bs
  refine ⟨opt, e, bits.resolve_right ?_⟩
  intro trueFlag
  rw [trueFlag, ite_eq_left rfl, reject] at eq
  cases eq

theorem decompress_reject_y (bs : Compressed) (h : pL ≤ leBytes bs % 2^415) :
    ∃ opt, edwards.CompressedPoint.decompress bs = ok opt ∧ opt.flag = 0#u8 := by
  apply decompression_rejects bs
  apply Solidus416Math.Liquidus416.decompress_reject_y
  simpa only [EdwardsProofs.encodedY_value, byte_model, field_prime_model] using h

theorem decompress_reject_bit414 (bs : Compressed) (h : (leBytes bs).testBit 414 = true) :
    ∃ opt, edwards.CompressedPoint.decompress bs = ok opt ∧ opt.flag = 0#u8 := by
  apply decompression_rejects bs
  apply Solidus416Math.Liquidus416.decompress_reject_bit414
  simpa only [EdwardsProofs.encodedY_value, byte_model, Nat.testBit_mod_two_pow,
    show decide (414 < 415) = true from rfl, Bool.true_and] using h

theorem decompress_reject_negative_zero (bs : Compressed)
    (h : 2^415 ≤ leBytes bs)
    (hy : (leBytes bs % 2^415)^2 % pL = 1) :
    ∃ opt, edwards.CompressedPoint.decompress bs = ok opt ∧ opt.flag = 0#u8 := by
  apply decompression_rejects bs
  apply Solidus416Math.Liquidus416.decompress_reject_negative_zero
  · rw [EdwardsProofs.encodedSign_value, byte_model, decide_eq_true_eq.mpr h]
  · apply Fin.ext
    rw [Fin.val_pow, EdwardsProofs.encodedY_value, byte_model]
    change ((leBytes bs % 2^415) % pL)^2 % pL = 1
    rwa [← Nat.pow_mod]

theorem decompress_reject_nonsquare (bs : Compressed)
    (h : let y := (leBytes bs % 2^415) % pL
      let d := (1 + pL - (12918 * y^2) % pL) % pL
      ¬ ∃ x : Nat, (d * x^2) % pL = (y^2 % pL + pL - 1) % pL) :
    ∃ opt, edwards.CompressedPoint.decompress bs = ok opt ∧ opt.flag = 0#u8 := by
  apply decompression_rejects bs
  apply ContractBridge.decompress_nonsquare_arithmetic
  simpa only [byte_model, field_prime_model] using h

theorem subgroup_from_bytes (bs : Compressed) :
    ∃ opt, edwards.SubgroupPoint.from_bytes bs = ok opt ∧
      (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
        EdwardsProofs.decompressSubgroup (FieldProofs.toByteVector bs) ∧
      (opt.flag = 1#u8 → inPrimeSubgroup opt.value) := by
  obtain ⟨opt, e, _, _, eq, subgroup⟩ := EdwardsProofs.rust_subgroup_from_bytes_spec bs
  exact ⟨opt, e, eq, fun h => (subgroup_model opt.value).mp (subgroup h)⟩

theorem subgroup_to_extended (P : Subgroup) : edwards.SubgroupPoint.to_extended P = ok P :=
  EdwardsProofs.rust_subgroup_to_extended P

theorem subgroup_compress (P : Subgroup) (h : inPrimeSubgroup P) :
    ∃ bs, edwards.SubgroupPoint.compress P = ok bs ∧
      FieldProofs.toByteVector bs = compress (toModelPoint P) :=
  EdwardsProofs.rust_subgroup_compress_spec P ((subgroup_model P).mpr h)

theorem subgroup_to_bytes (P : Subgroup) (h : inPrimeSubgroup P) :
    ∃ bs, edwards.SubgroupPoint.to_bytes P = ok bs ∧
      FieldProofs.toByteVector bs = compress (toModelPoint P) :=
  EdwardsProofs.rust_subgroup_to_bytes_spec P ((subgroup_model P).mpr h)

theorem affine_to_extended (P : Affine) (hx : validField P.x) (hy : validField P.y) :
    ∃ R, edwards.AffinePoint.to_extended P = ok R ∧ coordinates R =
      (fieldVal P.x, fieldVal P.y, 1, (fieldVal P.x * fieldVal P.y) % pL) := by
  have vx := (field_valid_model P.x).mpr hx
  have vy := (field_valid_model P.y).mpr hy
  obtain ⟨R, e, hR, eq⟩ := EdwardsProofs.rust_affine_to_extended_spec P ⟨vx, vy⟩
  refine ⟨R, e, ?_⟩
  obtain ⟨rx, ry, rz, rt⟩ := hR
  simpa only [ContractBridge.modelValues, coordinates, toModelPoint, toModelAffine, affine,
    field_canonical _ rx, field_canonical _ ry, field_canonical _ rz, field_canonical _ rt,
    Fin.val_mul, field_canonical _ vx, field_canonical _ vy, field_prime_model,
    show (1 : Solidus416Math.Liquidus416.F).val = 1 from rfl]
    using congrArg ContractBridge.modelValues eq

theorem affine_identity :
    ∃ I, edwards.AffinePoint.IDENTITY = ok I ∧ validField I.x ∧ validField I.y ∧
      toModelAffine I = identity := by
  obtain ⟨I, e, h, eq⟩ := EdwardsProofs.rust_affine_identity_spec
  exact ⟨I, e, (field_valid_model _).mp h.1, (field_valid_model _).mp h.2, eq⟩

theorem affine_conditional_select (P Q : Affine) (flag : Bool) :
    edwards.AffinePoint.Insts.SubtleConditionallySelectable.conditional_select P Q
      (if flag then 1#u8 else 0#u8) = ok (if flag then Q else P) :=
  EdwardsProofs.rust_affine_conditional_select_spec P Q flag

theorem edwards_add_affine (P : Point) (Q : Affine) (hp : onTwistedEdwards P)
    (hx : validField Q.x) (hy : validField Q.y) :
    ∃ R, edwards.ExtendedPoint.add_affine P Q = ok R ∧
      toModelPoint R = add_affine (toModelPoint P) (FieldProofs.toField Q.x) (FieldProofs.toField Q.y) := by
  obtain ⟨R, e, _, eq⟩ := EdwardsProofs.rust_edwards_add_affine_spec P Q
    ((on_curve_model P).mpr hp).1 ⟨(field_valid_model Q.x).mpr hx, (field_valid_model Q.y).mpr hy⟩
  exact ⟨R, e, eq⟩

private def affineCoordinates (P : Point) (Q : Affine) : Prop :=
  validField Q.x ∧ validField Q.y ∧
    (fieldVal Q.x * fieldVal P.z) % pL = fieldVal P.x ∧
    (fieldVal Q.y * fieldVal P.z) % pL = fieldVal P.y

private theorem affine_coordinates (P : Point) (Q : Affine) (hp : EdwardsProofs.OnCurveRust P)
    (hq : EdwardsProofs.ValidAffine Q)
    (hx : FieldProofs.toField Q.x = (toModelPoint P).x / (toModelPoint P).z)
    (hy : FieldProofs.toField Q.y = (toModelPoint P).y / (toModelPoint P).z) :
    affineCoordinates P Q := by
  have ⟨x, y⟩ := ContractBridge.affine_division_arithmetic Q P hp hq hx hy
  exact ⟨(field_valid_model Q.x).mp hq.1, (field_valid_model Q.y).mp hq.2,
    by simpa only [field_model, field_prime_model] using x,
    by simpa only [field_model, field_prime_model] using y⟩

theorem edwards_to_affine (P : Point) (h : onTwistedEdwards P) :
    ∃ Q, edwards.ExtendedPoint.to_affine P = ok Q ∧ affineCoordinates P Q := by
  have hp := (on_curve_model P).mpr h
  obtain ⟨Q, e, hq, x, y⟩ := EdwardsProofs.rust_edwards_to_affine_spec P hp
  exact ⟨Q, e, affine_coordinates P Q hp hq x y⟩

theorem subgroup_to_affine (P : Subgroup) (h : inPrimeSubgroup P) :
    ∃ Q, edwards.SubgroupPoint.to_affine P = ok Q ∧ affineCoordinates P Q := by
  have hp := (subgroup_model P).mpr h
  obtain ⟨Q, e, hq, x, y⟩ := EdwardsProofs.rust_subgroup_to_affine_spec P hp
  exact ⟨Q, e, affine_coordinates P Q hp.1 hq x y⟩

instance (P Q : Point) : Decidable (edwardsEq P Q) := by
  unfold edwardsEq
  infer_instance

theorem edwards_ct_eq (P Q : Point) (hp : onTwistedEdwards P) (hq : onTwistedEdwards Q) :
    edwards.ExtendedPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if edwardsEq P Q then 1#u8 else 0#u8) := by
  have p := (on_curve_model P).mpr hp
  have q := (on_curve_model Q).mpr hq
  simpa only [edwards_eq_model P Q p.1 q.1] using EdwardsProofs.rust_edwards_ct_eq_spec P Q p q

theorem subgroup_ct_eq (P Q : Subgroup) (hp : inPrimeSubgroup P) (hq : inPrimeSubgroup Q) :
    edwards.SubgroupPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if edwardsEq P Q then 1#u8 else 0#u8) := by
  have p := (subgroup_model P).mpr hp
  have q := (subgroup_model Q).mpr hq
  simpa only [edwards_eq_model P Q p.1.1 q.1.1] using EdwardsProofs.rust_subgroup_ct_eq_spec P Q p q

theorem subgroup_conditional_select (P Q : Subgroup) (flag : Bool)
    (hp : inPrimeSubgroup P) (hq : inPrimeSubgroup Q) :
    edwards.SubgroupPoint.Insts.SubtleConditionallySelectable.conditional_select
      P Q (if flag then 1#u8 else 0#u8) = ok (if flag then Q else P) ∧
      inPrimeSubgroup (if flag then Q else P) := by
  obtain ⟨e, h⟩ := EdwardsProofs.rust_subgroup_select_spec P Q flag
    ((subgroup_model P).mpr hp) ((subgroup_model Q).mpr hq)
  exact ⟨e, (subgroup_model _).mp h⟩

theorem elligator2 (r : FieldElement) (hr : validField r) :
    ∃ R, edwards.ExtendedPoint.map_to_curve_elligator2 r = ok R ∧ onTwistedEdwards R ∧
      (1 + 2 * fieldVal r^2) % pL ≠ 0 ∧
      toModelPoint R = Solidus416Math.Liquidus416.scale
        (Solidus416Math.Liquidus416.elligatorDenominator (FieldProofs.toField r)^2)
        (Solidus416Math.Liquidus416.map_to_curve_elligator2 (FieldProofs.toField r)) := by
  have h := (field_valid_model r).mpr hr
  obtain ⟨R, e, curve, eq⟩ := EdwardsProofs.rust_elligator_spec r h
  refine ⟨R, e, (on_curve_model R).mp curve, ?_, eq⟩
  simpa only [field_model, field_prime_model] using ContractBridge.elligator_denominator_arithmetic r h

theorem elligator2_projective (r : FieldElement) (hr : validField r) :
    ∃ R, edwards.ExtendedPoint.map_to_curve_elligator2 r = ok R ∧ onTwistedEdwards R ∧
      ProjEq (toModelPoint R) (Solidus416Math.Liquidus416.map_to_curve_elligator2 (FieldProofs.toField r)) := by
  obtain ⟨R, e, curve, _, eq⟩ := elligator2 r hr
  have hc := Solidus416Math.Liquidus416.map_to_curve_elligator2_onCurve (FieldProofs.toField r)
  have scaleNonzero : Solidus416Math.Liquidus416.elligatorDenominator (FieldProofs.toField r)^2 ≠ 0 :=
    fun h => Solidus416Math.Liquidus416.elligator_denominator_ne_zero _
      (Lean.Grind.Field.of_pow_eq_zero _ 2 h)
  refine ⟨R, e, curve, (Solidus416Math.Liquidus416.projEq_iff_scale
    ((on_curve_model R).mpr curve).2 hc).mpr ⟨_, scaleNonzero, eq⟩⟩

theorem elligator2_chart (r : Fin Solidus416Math.n) :
    (Solidus416Math.Liquidus416.elligatorMontgomery r).1 + 1 ≠ 0 ∧
      ((Solidus416Math.Liquidus416.elligatorMontgomery r).2 = 0 ↔ r = 0) :=
  ⟨Solidus416Math.Liquidus416.elligator_u_add_one_ne_zero r, Solidus416Math.Liquidus416.elligator_v_zero_iff r⟩

private def clearedMap (u v : Nat) : Coords :=
  Solidus416Math.Liquidus416.mul_by_cofactor (add
    (Solidus416Math.Liquidus416.map_to_curve_elligator2 (Solidus416Math.residueN u))
    (Solidus416Math.Liquidus416.map_to_curve_elligator2 (Solidus416Math.residueN v)))

private def clearedMapScale (u v : Nat) : Solidus416Math.Liquidus416.F :=
  EdwardsProofs.uniformScale (Solidus416Math.residueN u) (Solidus416Math.residueN v)

theorem subgroup_from_uniform_bytes (bs : Array U8 104#usize) :
    ∃ (R : Subgroup) (first second : Compressed), edwards.SubgroupPoint.from_uniform_bytes bs = ok R ∧
      inPrimeSubgroup R ∧ (∀ j < 52, first[j]! = bs[j]! ∧ second[j]! = bs[j+52]!) ∧
      clearedMapScale (leBytes first) (leBytes second) ≠ 0 ∧
      toModelPoint R = Solidus416Math.Liquidus416.scale
        (clearedMapScale (leBytes first) (leBytes second)) (clearedMap (leBytes first) (leBytes second)) := by
  obtain ⟨R, first, second, e, h, splitBytes, eq⟩ := EdwardsProofs.rust_from_uniform_bytes_spec bs
  exact ⟨R, first, second, e, (subgroup_model R).mp h, splitBytes,
    EdwardsProofs.uniformScale_ne_zero (Solidus416Math.residueN (leBytes first))
      (Solidus416Math.residueN (leBytes second)), by
      simpa only [EdwardsProofs.uniformModel, clearedMap, clearedMapScale, byte_model] using eq⟩

theorem subgroup_hash_to_curve (msg dst : Slice U8) :
    ∃ (R : Subgroup) (bs : Array U8 104#usize) (first second : Compressed),
      edwards.SubgroupPoint.hash_to_curve msg dst = ok R ∧ inPrimeSubgroup R ∧
      Solidus416Math.Shake256.expandMessageXof
        (msg.val.map Shake256Proofs.toByte) (dst.val.map Shake256Proofs.toByte) 104 =
        some (bs.val.map Shake256Proofs.toByte) ∧
      (∀ j < 52, first[j]! = bs[j]! ∧ second[j]! = bs[j+52]!) ∧
      clearedMapScale (leBytes first) (leBytes second) ≠ 0 ∧
      toModelPoint R = Solidus416Math.Liquidus416.scale
        (clearedMapScale (leBytes first) (leBytes second)) (clearedMap (leBytes first) (leBytes second)) := by
  obtain ⟨R, bs, first, second, e, h, xof, splitBytes, eq⟩ := EdwardsProofs.rust_hash_to_curve_spec msg dst
  exact ⟨R, bs, first, second, e, (subgroup_model R).mp h, xof, splitBytes,
    EdwardsProofs.uniformScale_ne_zero (Solidus416Math.residueN (leBytes first))
      (Solidus416Math.residueN (leBytes second)), by
      simpa only [EdwardsProofs.uniformModel, clearedMap, clearedMapScale, byte_model] using eq⟩

theorem edwards_vartime_multiscalar_mul (ss : Slice scalar.Scalar) (ps : Slice Point)
    (hs : ∀ i < ss.val.length, validScalar ss.val[i]!)
    (hp : ∀ i < ps.val.length, onTwistedEdwards ps.val[i]!) :
    (edwards.ExtendedPoint.vartime_multiscalar_mul ss ps = ok none ↔ ss.val.length ≠ ps.val.length) ∧
    (ss.val.length = ps.val.length →
      ∃ R, edwards.ExtendedPoint.vartime_multiscalar_mul ss ps = ok (some R) ∧
        onTwistedEdwards R ∧ ProjEq (toModelPoint R) (EdwardsProofs.multiScalarSum ss ps)) := by
  obtain ⟨failure, success⟩ := EdwardsProofs.rust_edwards_vartime_multiscalar_mul_spec ss ps
    (fun i hi => (scalar_valid_model _).mpr (hs i hi)) (fun i hi => (on_curve_model _).mpr (hp i hi))
  refine ⟨failure, fun len => ?_⟩
  obtain ⟨R, e, curve, model⟩ := success len
  exact ⟨R, e, (on_curve_model R).mp curve, model⟩

theorem subgroup_vartime_multiscalar_mul (ss : Slice scalar.Scalar) (ps : Slice Subgroup)
    (hs : ∀ i < ss.val.length, validScalar ss.val[i]!)
    (hp : ∀ i < ps.val.length, inPrimeSubgroup ps.val[i]!) :
    (edwards.SubgroupPoint.vartime_multiscalar_mul ss ps = ok none ↔ ss.val.length ≠ ps.val.length) ∧
    (ss.val.length = ps.val.length →
      ∃ R, edwards.SubgroupPoint.vartime_multiscalar_mul ss ps = ok (some R) ∧
        inPrimeSubgroup R ∧ ProjEq (toModelPoint R) (EdwardsProofs.multiScalarSum ss ps)) := by
  obtain ⟨failure, success⟩ := EdwardsProofs.rust_subgroup_vartime_multiscalar_mul_spec ss ps
    (fun i hi => (scalar_valid_model _).mpr (hs i hi)) (fun i hi => (subgroup_model _).mpr (hp i hi))
  refine ⟨failure, fun len => ?_⟩
  obtain ⟨R, e, subgroup, model⟩ := success len
  exact ⟨R, e, (subgroup_model R).mp subgroup, model⟩

end Liquidus416Core.SoundnessContract
