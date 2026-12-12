import Liquidus416Core.EdwardsProofs

/-! Conversion lemmas between the MIR array views and the arithmetic contract. -/

open Aeneas Aeneas.Std Result liquidus416
open scoped BigOperators

namespace Liquidus416Core.ContractBridge

set_option Elab.async false
set_option exponentiation.threshold 1024

open Solidus416Math (n d_L)
open Solidus416Math.Liquidus416

theorem leDigits_sum (base count : Nat) (digit : Nat → Nat) :
    FieldProofs.leDigits base count digit =
      ∑ i ∈ Finset.range count, digit i * base ^ i := by
  induction count with
  | zero => simp [FieldProofs.leDigits]
  | succ count ih =>
    rw [Finset.sum_range_succ, ← ih, FieldProofs.leDigits_append base count 1 digit]
    simp only [FieldProofs.leDigits, Nat.add_zero, Nat.mul_zero, Nat.mul_comm (base ^ count)]

theorem field_sum (a : field.FieldElement) :
    FieldProofs.toNatRust a = ∑ i ∈ Finset.range 7, a[i]!.val * 2 ^ (64 * i) := by
  change FieldProofs.leDigits (2^64) 7 (fun i => a[i]!.val) = _
  simp only [leDigits_sum, pow_mul]

theorem scalar_sum (s : scalar.Scalar) :
    ScalarProofs.toNatRust s = ∑ i ∈ Finset.range 7, s[i]!.val * 2 ^ (64 * i) := by
  change FieldProofs.leDigits (2^64) 7 (fun i => s[i]!.val) = _
  simp only [leDigits_sum, pow_mul]

theorem bytes_sum {n : Usize} (bs : Array U8 n) :
    FieldProofs.bytesToNat bs = ∑ i ∈ Finset.range n.val, bs[i]!.val * 256 ^ i :=
  leDigits_sum 256 n.val fun i => bs[i]!.val

theorem field_model_val (a : field.FieldElement) :
    (FieldProofs.toField a).val = FieldProofs.toNatRust a % Solidus416Math.n := rfl


theorem field_canonical_val (a : field.FieldElement) (ha : FieldProofs.ValidRust a) :
    (FieldProofs.toField a).val = FieldProofs.toNatRust a := by
  rw [field_model_val, Nat.mod_eq_of_lt ha]

private theorem inverse_value (x y : F) (eq : y = x⁻¹) :
    if x.val = 0 then y.val = 0 else (y.val * x.val) % n = 1 := by
  by_cases zero : x.val = 0
  · have hz : x = 0 := Fin.ext zero
    rw [ite_eq_left zero, eq, hz, Lean.Grind.Field.inv_zero]
    rfl
  · have nz : x ≠ 0 := fun h => zero (congrArg Fin.val h)
    rw [ite_eq_right zero]
    have inv : y * x = 1 := by rw [eq, Lean.Grind.Field.inv_mul_cancel nz]
    exact congrArg Fin.val inv

theorem inverse_to_arithmetic (a r : field.FieldElement) (ha : FieldProofs.ValidRust a)
    (hr : FieldProofs.ValidRust r) (eq : FieldProofs.toField r = (FieldProofs.toField a)⁻¹) :
    if FieldProofs.toNatRust a = 0 then FieldProofs.toNatRust r = 0
    else (FieldProofs.toNatRust r * FieldProofs.toNatRust a) % n = 1 := by
  simpa only [field_canonical_val a ha, field_canonical_val r hr] using
    inverse_value (FieldProofs.toField a) (FieldProofs.toField r) eq

theorem point_curve_arithmetic (P : Coords) :
    OnCurve P ↔
      P.z.val ≠ 0 ∧ (P.x.val * P.y.val) % n = (P.z.val * P.t.val) % n ∧
      (P.y.val^2 + 12918 * P.t.val^2) % n = (P.x.val^2 + P.z.val^2) % n := by
  have eq : Curve P ↔ P.y^2 + (12918 : F) * P.t^2 = P.x^2 + P.z^2 := by
    unfold Curve
    rw [show d_L = -(12918 : F) from rfl]
    constructor <;> intro h <;> grobner
  rw [OnCurve, eq]
  have z : P.z ≠ 0 ↔ P.z.val ≠ 0 := ⟨fun h e => h (Fin.ext e), fun h e => h (congrArg Fin.val e)⟩
  simp only [Fin.ext_iff, Fin.val_add, Fin.val_mul, Fin.val_pow,
    show (12918 : F).val = 12918 from rfl, z, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]

theorem projective_eq_arithmetic (P Q : Coords) :
    ProjEq P Q ↔
      (P.x.val * Q.z.val) % n = (Q.x.val * P.z.val) % n ∧
      (P.y.val * Q.z.val) % n = (Q.y.val * P.z.val) % n := by
  simp only [ProjEq, Fin.ext_iff, Fin.val_mul]

theorem rust_curve_arithmetic (P : edwards.ExtendedPoint) (h : EdwardsProofs.ValidPoint P) :
    OnCurve (EdwardsProofs.toModelPoint P) ↔
      let x := FieldProofs.toNatRust P.x
      let y := FieldProofs.toNatRust P.y
      let z := FieldProofs.toNatRust P.z
      let t := FieldProofs.toNatRust P.t
      z ≠ 0 ∧ (x * y) % n = (z * t) % n ∧
        (y^2 + 12918 * t^2) % n = (x^2 + z^2) % n := by
  rcases h with ⟨hx, hy, hz, ht⟩
  simpa only [EdwardsProofs.toModelPoint, field_canonical_val _ hx, field_canonical_val _ hy,
    field_canonical_val _ hz, field_canonical_val _ ht] using point_curve_arithmetic (EdwardsProofs.toModelPoint P)

theorem rust_projective_eq_arithmetic (P Q : edwards.ExtendedPoint)
    (hp : EdwardsProofs.ValidPoint P) (hq : EdwardsProofs.ValidPoint Q) :
    ProjEq (EdwardsProofs.toModelPoint P) (EdwardsProofs.toModelPoint Q) ↔
      (FieldProofs.toNatRust P.x * FieldProofs.toNatRust Q.z) % n =
        (FieldProofs.toNatRust Q.x * FieldProofs.toNatRust P.z) % n ∧
      (FieldProofs.toNatRust P.y * FieldProofs.toNatRust Q.z) % n =
        (FieldProofs.toNatRust Q.y * FieldProofs.toNatRust P.z) % n := by
  simpa only [EdwardsProofs.toModelPoint, field_canonical_val _ hp.1, field_canonical_val _ hp.2.1,
    field_canonical_val _ hp.2.2.1, field_canonical_val _ hq.1, field_canonical_val _ hq.2.1,
    field_canonical_val _ hq.2.2.1] using
    projective_eq_arithmetic (EdwardsProofs.toModelPoint P) (EdwardsProofs.toModelPoint Q)

theorem affine_division_arithmetic (Q : edwards.AffinePoint) (P : edwards.ExtendedPoint)
    (hp : EdwardsProofs.OnCurveRust P) (hq : EdwardsProofs.ValidAffine Q)
    (hx : FieldProofs.toField Q.x = (EdwardsProofs.toModelPoint P).x / (EdwardsProofs.toModelPoint P).z)
    (hy : FieldProofs.toField Q.y = (EdwardsProofs.toModelPoint P).y / (EdwardsProofs.toModelPoint P).z) :
    (FieldProofs.toNatRust Q.x * FieldProofs.toNatRust P.z) % n = FieldProofs.toNatRust P.x ∧
    (FieldProofs.toNatRust Q.y * FieldProofs.toNatRust P.z) % n = FieldProofs.toNatRust P.y := by
  have valid (a b z : field.FieldElement) (ha : FieldProofs.ValidRust a)
      (hb : FieldProofs.ValidRust b) (hz : FieldProofs.ValidRust z)
      (nz : FieldProofs.toField z ≠ 0) (e : FieldProofs.toField a = FieldProofs.toField b / FieldProofs.toField z) :
      (FieldProofs.toNatRust a * FieldProofs.toNatRust z) % n = FieldProofs.toNatRust b := by
    have eq : FieldProofs.toField a * FieldProofs.toField z = FieldProofs.toField b := by
      rw [e, Lean.Grind.Field.div_mul_cancel nz]
    simpa only [Fin.val_mul, field_canonical_val a ha, field_canonical_val b hb,
      field_canonical_val z hz] using congrArg Fin.val eq
  exact ⟨valid _ _ _ hq.1 hp.1.1 hp.1.2.2.1 hp.2.1 hx,
    valid _ _ _ hq.2 hp.1.2.1 hp.1.2.2.1 hp.2.1 hy⟩

theorem elligator_denominator_arithmetic (r : field.FieldElement) (h : FieldProofs.ValidRust r) :
    (1 + 2 * FieldProofs.toNatRust r^2) % n ≠ 0 := by
  intro e
  apply elligator_denominator_ne_zero (FieldProofs.toField r)
  apply Fin.ext
  simpa only [elligatorDenominator, Fin.val_add, Fin.val_mul, Fin.val_pow,
    field_canonical_val r h, show (0 : F).val = 0 from rfl, show (1 : F).val = 1 from rfl,
    show (2 : F).val = 2 from rfl, Nat.mul_mod_mod, Nat.add_mod_mod] using e


open FieldProofs (ValidRust toField toNatRust toField_val_of_valid choiceOfBool)

private theorem product_residue (v w : F) :
    (v * w^2).val = (v.val * w.val^2) % n := by
  simp only [Fin.val_mul, Fin.val_pow, Nat.mul_mod_mod]

theorem sqrt_ratio_arithmetic (u v : field.FieldElement)
    (hu : ValidRust u) (hv : ValidRust v) :
    ∃ c r, field.FieldElement.sqrt_ratio_i u v = ok (c, r) ∧ ValidRust r ∧
      (c = 0#u8 ∨ c = 1#u8) ∧ toNatRust r % 2 = 0 ∧
      (toNatRust v = 0 → c = 0#u8 ∧ toNatRust r = 0) ∧
      (toNatRust v ≠ 0 →
        (c = 1#u8 ↔ ∃ w : Nat, (toNatRust v * w^2) % n = toNatRust u) ∧
        (toNatRust v * toNatRust r^2) % n =
          (if c = 1#u8 then toNatRust u
           else (Solidus416Math.SQRT_M1.val * toNatRust u) % n)) := by
  obtain ⟨c, r, e, hr, flag, root⟩ := FieldProofs.rust_sqrt_ratio_i_spec u v hu hv
  let m := sqrt_ratio_i (toField u) (toField v)
  have cr (b : Bool) : choiceOfBool b = 1#u8 ↔ b = true := by cases b <;> decide
  have hflag : c = 1#u8 ↔ m.1 = true := by rw [flag]; exact cr _
  have hbit : c = 0#u8 ∨ c = 1#u8 := by rw [flag]; cases m.1 <;> decide
  have hf := toField_val_of_valid r hr
  have even : toNatRust r % 2 = 0 := by
    rw [← hf, root]
    exact sqrt_ratio_i_even _ _
  refine ⟨c, r, e, hr, hbit, even, ?_, ?_⟩
  · intro h
    have zv : toField v = 0 := Fin.ext ((toField_val_of_valid v hv).trans h)
    have zeroPair : m = (false, 0) := by
      dsimp only [m]; rw [zv, sqrt_ratio_i_zero_denom]
    exact ⟨by rw [flag, show sqrt_ratio_i (toField u) (toField v) = m from rfl, zeroPair]; rfl,
      by rw [← hf, root, show sqrt_ratio_i (toField u) (toField v) = m from rfl, zeroPair]; rfl⟩
  · intro h
    have nz : toField v ≠ 0 := fun e =>
      h ((toField_val_of_valid v hv).symm.trans (congrArg Fin.val e))
    have spec := sqrt_ratio_i_spec (u := toField u) nz
    have inv := Lean.Grind.Field.mul_inv_cancel nz
    refine ⟨hflag.trans (spec.1.trans ?_), ?_⟩
    · constructor
      · rintro ⟨x, hx⟩
        have e : toField v * x^2 = toField u := by
          change x^2 = toField u * (toField v)⁻¹ at hx
          rw [hx]
          grobner
        exact ⟨x.val, by
          simpa only [product_residue, toField_val_of_valid v hv, toField_val_of_valid u hu]
            using congrArg Fin.val e⟩
      · rintro ⟨w, hw⟩
        let x := Solidus416Math.residueN w
        have e : toField v * x^2 = toField u := by
          apply Fin.ext
          rw [product_residue, toField_val_of_valid v hv, toField_val_of_valid u hu]
          change (toNatRust v * (w % n)^2) % n = _
          rw [← Nat.mul_mod_mod (toNatRust v) ((w % n)^2) n, ← Nat.pow_mod, Nat.mul_mod_mod]
          exact hw
        refine ⟨x, ?_⟩
        change x^2 = toField u * (toField v)⁻¹
        grobner
    · rw [← toField_val_of_valid v hv, ← hf, ← product_residue, root]
      have e := congrArg Fin.val spec.2.1
      cases hm : m.1
      · have hc := mt hflag.mp (fun e => Bool.false_ne_true (hm.symm.trans e))
        rw [ite_eq_right hc, ← toField_val_of_valid u hu, ← Fin.val_mul]
        simpa only [show (sqrt_ratio_i (toField u) (toField v)).1 = false from hm,
          Bool.false_eq_true, ite_false] using e
      · have hc := hflag.mpr hm
        rw [ite_eq_left hc, ← toField_val_of_valid u hu]
        simpa only [show (sqrt_ratio_i (toField u) (toField v)).1 = true from hm, ite_true]
          using e


private theorem sub_val (x y : F) :
    (x - y).val = (x.val + n - y.val) % n := by
  rw [Fin.val_sub]
  congr 1
  have h := y.isLt
  omega

theorem decompress_nonsquare_arithmetic (bs : edwards.CompressedPoint)
    (h : let y := (FieldProofs.bytesToNat bs % 2^415) % n
      let d := (1 + n - (12918 * y^2) % n) % n
      ¬ ∃ x : Nat, (d * x^2) % n = (y^2 % n + n - 1) % n) :
    decompress (FieldProofs.toByteVector bs) = none := by
  apply decompress_reject_nonsquare
  rintro ⟨x, hx⟩
  let y := Solidus416Math.residueN (encodedY (FieldProofs.toByteVector bs))
  let d := 1 + d_L * y^2
  have nonzero : d ≠ 0 := affine_denominator y
  have hy : y.val = (FieldProofs.bytesToNat bs % 2^415) % n := by
    change encodedY (FieldProofs.toByteVector bs) % n = _
    rw [EdwardsProofs.encodedY_value]
  have e : d * x^2 = y^2 - 1 := by
    change x^2 = (y^2 - 1) / d at hx
    rw [Lean.Grind.CommSemiring.mul_comm, hx, Lean.Grind.Field.div_mul_cancel nonzero]
  have dVal : d.val = (1 + n - (12918 * y.val^2) % n) % n := by
    have eq : d = 1 - (12918 : F)*y^2 := by
      unfold d
      rw [show d_L = -(12918 : F) from rfl]
      grobner
    rw [eq, sub_val]
    simp only [Fin.val_mul, Fin.val_pow, Nat.mul_mod_mod,
      show (1 : F).val = 1 from rfl, show (12918 : F).val = 12918 from rfl]
  apply h
  exact ⟨x.val, by
    simpa only [Fin.val_mul, Fin.val_pow, dVal, sub_val, Nat.mul_mod_mod,
      show (1 : F).val = 1 from rfl, hy] using congrArg Fin.val e⟩

/-- The four canonical integer representatives of a model point. -/
def modelValues (P : Coords) : Nat × Nat × Nat × Nat :=
  (P.x.val, P.y.val, P.z.val, P.t.val)

theorem rust_point_values (P : edwards.ExtendedPoint) (h : EdwardsProofs.ValidPoint P) :
    modelValues (EdwardsProofs.toModelPoint P) =
      (FieldProofs.toNatRust P.x, FieldProofs.toNatRust P.y, FieldProofs.toNatRust P.z,
        FieldProofs.toNatRust P.t) := by
  rcases h with ⟨hx, hy, hz, ht⟩
  simp only [modelValues, EdwardsProofs.toModelPoint, field_canonical_val _ hx, field_canonical_val _ hy,
    field_canonical_val _ hz, field_canonical_val _ ht]

theorem model_add_arithmetic (P Q : Coords) :
    modelValues (add P Q) =
      let (x, y, z, t) := modelValues P
      let (u, v, w, s) := modelValues Q
      let a := (y + n - x) * (v + n - u) % n
      let b := (y + x) * (v + u) % n
      let c := (n - 25836 * t * s % n) % n
      let d := 2 * z * w % n
      let e := (b + n - a) % n
      let f := (d + n - c) % n
      let g := (d + c) % n
      let h := (b + a) % n
      (e * f % n, g * h % n, f * g % n, e * h % n) := by
  let a := (P.y - P.x) * (Q.y - Q.x)
  let b := (P.y + P.x) * (Q.y + Q.x)
  let c := 2 * d_L * P.t * Q.t
  let d := 2 * P.z * Q.z
  have la : a.val = (P.y.val + n - P.x.val) * (Q.y.val + n - Q.x.val) % n := by
    simp only [a, Fin.val_mul, sub_val, Nat.mod_mul_mod, Nat.mul_mod_mod]
  have lb : b.val = (P.y.val + P.x.val) * (Q.y.val + Q.x.val) % n := by
    simp only [b, Fin.val_mul, Fin.val_add, Nat.mod_mul_mod, Nat.mul_mod_mod]
  have lc : c.val = (n - 25836 * P.t.val * Q.t.val % n) % n := by
    have eq : c = -((25836 : F) * P.t * Q.t) := by
      unfold c
      rw [show d_L = -(12918 : F) from rfl]
      grobner
    simp only [eq, Fin.val_neg', Fin.val_mul, Nat.mod_mul_mod, show (25836 : F).val = 25836 from rfl]
  have ld : d.val = 2 * P.z.val * Q.z.val % n := by
    simp only [d, Fin.val_mul, Nat.mod_mul_mod, show (2 : F).val = 2 from rfl]
  change (((b - a) * (d - c)).val, ((d + c) * (b + a)).val, ((d - c) * (d + c)).val,
    ((b - a) * (b + a)).val) = _
  simp only [modelValues, Fin.val_mul, sub_val, Fin.val_add, la, lb, lc, ld]

theorem identity_values : modelValues identity = (0, 1, 1, 0) := by decide

theorem eq_identity_arithmetic (P : Coords) :
    ProjEq P identity ↔ P.x.val = 0 ∧ P.y.val = P.z.val := by
  change (P.x * 1 = 0 * P.z ∧ P.y * 1 = 1 * P.z) ↔ _
  simp only [Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.one_mul,
    Fin.ext_iff, show (0 : F).val = 0 from rfl]

end Liquidus416Core.ContractBridge
