import Solidus416Core.EdwardsBaseProofs
import Solidus416IfmaCore.FieldCodecProofs
import Solidus416IfmaCore.FieldProductProofs

/-! Scalar refinements for the four independent products used by the point formulas. -/

open Aeneas Aeneas.Std Result ControlFlow
open solidus416_ifma solidus416_ifma.portable
open Solidus416Core.FieldProofs (ValidRust toField read_make)
open Solidus416IfmaCore.FieldProofs (Limbs)
open Solidus416IfmaCore.FieldCodecProofs (fe4_pack_limbs_field fe4_unpack_field)

namespace Solidus416IfmaCore.FieldLaneProofs

abbrev Quad := Array Limbs 4#usize

def quad (a b c d : Limbs) : Quad := Array.make 4#usize [a,b,c,d]

theorem quad_valid (a b c d : Limbs) (ha : ValidRust a) (hb : ValidRust b)
    (hc : ValidRust c) (hd : ValidRust d) : ∀ l < 4, ValidRust (quad a b c d)[l]! := by
  intro l hl
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem zero_valid : ValidRust field.ZERO := by
  simpa only [field.ZERO.eq_def, solidus416.field.FieldElement.ZERO.eq_def] using
    Solidus416Core.FieldProofs.rust_zero_valid

theorem mul_quads (a b : Quad) (ha : ∀ l < 4, ValidRust a[l]!)
    (hb : ∀ l < 4, ValidRust b[l]!) :
    ∃ r pa pb pr, field.Fe4.pack_limbs a = ok pa ∧ field.Fe4.pack_limbs b = ok pb ∧
      field.Fe4.mul pa pb = ok pr ∧ field.Fe4.unpack pr = ok r ∧
      (∀ l < 4, ValidRust r[l]!) ∧
      ∀ l < 4, toField r[l]! = toField a[l]! * toField b[l]! := by
  obtain ⟨pa, ea, va, la⟩ := fe4_pack_limbs_field a ha
  obtain ⟨pb, eb, vb, lb⟩ := fe4_pack_limbs_field b hb
  obtain ⟨pr, ep, vp, lp⟩ := FieldProductProofs.fe4_mul pa pb va vb
  obtain ⟨r, er, vr, lr⟩ := fe4_unpack_field pr vp
  exact ⟨r,pa,pb,pr,ea,eb,ep,er,vr,fun l hl => by rw [lr l hl, lp l hl, la l hl, lb l hl]⟩

theorem square_quad (a : Quad) (ha : ∀ l < 4, ValidRust a[l]!) :
    ∃ r pa pr, field.Fe4.pack_limbs a = ok pa ∧ field.Fe4.square pa = ok pr ∧
      field.Fe4.unpack pr = ok r ∧ (∀ l < 4, ValidRust r[l]!) ∧
      ∀ l < 4, toField r[l]! = toField a[l]!^2 := by
  obtain ⟨pa, ea, va, la⟩ := fe4_pack_limbs_field a ha
  obtain ⟨pr, ep, vp, lp⟩ := FieldProductProofs.fe4_square pa va
  obtain ⟨r, er, vr, lr⟩ := fe4_unpack_field pr vp
  exact ⟨r,pa,pr,ea,ep,er,vr,fun l hl => by
    rw [lr l hl, lp l hl, la l hl, Lean.Grind.Semiring.pow_two]⟩


theorem scalar_one : Solidus416Core.FieldProofs.ValidRust field.ONE ∧
    Solidus416Core.FieldProofs.toField field.ONE = 1 := by
  obtain ⟨r, er, vr, lr⟩ := Solidus416Core.FieldCompleteProofs.rust_one_spec
  have e : solidus416.field.FieldElement.ONE = ok field.ONE := by
    rw [field.ONE.eq_def]
    exact Solidus416Core.EdwardsBaseProofs.one_array
  exact (Result.ok_injective (er.symm.trans e)) ▸ ⟨vr, lr⟩

theorem fe8_one : ∃ r, field.Fe8.ONE = ok r ∧ FieldProofs.Valid r ∧
      ∀ l < 8, FieldProofs.laneField r l = 1 := by
  obtain ⟨r, er, vr, lr⟩ := FieldCodecProofs.fe8_splat field.ONE scalar_one.1
  exact ⟨r, by rw [field.Fe8.ONE.eq_def]; exact er, vr, fun l hl => (lr l hl).trans scalar_one.2⟩

end Solidus416IfmaCore.FieldLaneProofs
