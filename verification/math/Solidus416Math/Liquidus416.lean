import Solidus416Math.PrimeN

/-!
# Liquidus416

The base field is the Solidus416 subgroup order. This module proves the
square-ratio formula, the complete extended Edwards operations, the
Montgomery correspondence and Elligator map, and the 52-byte point codec.
-/

namespace Solidus416Math.Liquidus416

open Lean.Grind

/-- The low bit of the canonical field representative. -/
def isNeg (x : Fin n) : Bool := x.val % 2 == 1

theorem isNeg_false {x : Fin n} : isNeg x = false ↔ x.val % 2 = 0 := by
  simp only [isNeg, beq_eq_false_iff_ne]
  omega

/-- Choose the even representative from the two signs of a field element. -/
def ct_abs (x : Fin n) : Fin n := if isNeg x then -x else x

theorem ct_abs_sq (x : Fin n) : (ct_abs x)^2 = x^2 := by
  unfold ct_abs
  split <;> grobner

theorem ct_abs_even (x : Fin n) : (ct_abs x).val % 2 = 0 := by
  unfold ct_abs
  split
  · rename_i h
    have ho : x.val % 2 = 1 := beq_iff_eq.mp h
    have hx : x ≠ 0 := by
      rintro rfl
      exact (by decide : (0 : Fin n).val % 2 ≠ 1) ho
    have := opposite_parityN hx
    omega
  · rename_i h
    exact isNeg_false.mp (Bool.eq_false_iff.mpr h)

private theorem liquidus_fourth_roots {x : Fin n} (h : x^4 = 1) :
    x = 1 ∨ x = -1 ∨ x = SQRT_M1 ∨ x = -SQRT_M1 := by
  have hp : (x^2-1)*(x^2+1) = 0 := by grobner
  rcases Field.of_mul_eq_zero hp with hp | hp
  · have e : x^2 = (1 : Fin n)^2 := by
      rw [Semiring.one_pow]
      exact (AddCommGroup.sub_eq_zero_iff).mp hp
    rcases ECPP.square_eq e with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have e : x^2 = SQRT_M1^2 := by rw [SQRT_M1_sq]; grobner
    exact Or.inr (Or.inr (ECPP.square_eq e))

private def ratioCandidate (u v : Fin n) : Fin n :=
  (u * v^3) * (u * v^7)^((n-5)/8)

/-- Single-exponentiation square ratio for the Liquidus416 field. -/
def sqrt_ratio_i (u v : Fin n) : Bool × Fin n :=
  if v = 0 then (false, 0) else
    let r := ratioCandidate u v
    let check := v * r^2
    let corrected := if check = -u ∨ check = -u * SQRT_M1 then r * SQRT_M1 else r
    (decide (check = u ∨ check = -u), ct_abs corrected)

theorem sqrt_ratio_i_zero_denom (u : Fin n) : sqrt_ratio_i u 0 = (false, 0) := by
  simp [sqrt_ratio_i]

theorem sqrt_ratio_i_zero_num {v : Fin n} (hv : v ≠ 0) :
    sqrt_ratio_i 0 v = (true, 0) := by
  simp only [sqrt_ratio_i, ite_eq_right hv, ratioCandidate, Semiring.zero_mul,
    AddCommGroup.neg_zero, show (0 : Fin n)^2 = 0 by decide, Semiring.mul_zero,
    true_or, decide_true, ite_true]
  rfl

theorem sqrt_ratio_i_even (u v : Fin n) : (sqrt_ratio_i u v).2.val % 2 = 0 := by
  unfold sqrt_ratio_i
  split
  · rfl
  · apply ct_abs_even

private theorem ratio_check_cases {u v : Fin n} (hu : u ≠ 0) (hv : v ≠ 0) :
    let c := v * (ratioCandidate u v)^2
    c = u ∨ c = -u ∨ c = u * SQRT_M1 ∨ c = -u * SQRT_M1 := by
  let w := u * v^7
  let k := (n-5)/8
  have hw : w ≠ 0 := fun h => (Field.of_mul_eq_zero h).elim hu
    (fun h => hv (Field.of_pow_eq_zero v 7 h))
  have ht : (w^(2*k+1))^4 = 1 := by
    rw [← ECPP.pow_times, show (2*k+1)*4 = n-1 by decide, fermatN hw]
  have hc : v * (ratioCandidate u v)^2 = u * w^(2*k+1) := by
    change v * ((u*v^3)*w^k)^2 = u * w^(2*k+1)
    rw [Semiring.pow_succ w (2*k), Nat.mul_comm 2 k, ECPP.pow_times w k 2]
    dsimp only [w]
    grobner
  dsimp only
  rw [hc]
  rcases liquidus_fourth_roots ht with e | e | e | e
  · exact Or.inl (by rw [e]; grobner)
  · exact Or.inr (Or.inl (by rw [e]; grobner))
  · exact Or.inr (Or.inr (Or.inl (by rw [e])))
  · exact Or.inr (Or.inr (Or.inr (by rw [e]; grobner)))

private theorem ratio_check_nonoverlap {u : Fin n} (hu : u ≠ 0) :
    u ≠ -u ∧ u * SQRT_M1 ≠ u ∧ u * SQRT_M1 ≠ -u ∧
      -u * SQRT_M1 ≠ u ∧ -u * SQRT_M1 ≠ -u ∧ u * SQRT_M1 ≠ -u * SQRT_M1 := by
  have h := Field.mul_inv_cancel hu
  have h₂ : (2 : Fin n) ≠ 0 := by decide
  have h₁ : (1 : Fin n) ≠ -1 := by decide
  have hi := SQRT_M1_sq
  have hin : SQRT_M1 ≠ 0 := by
    intro he
    have hz : (-1 : Fin n) = 0 := by grobner
    exact (by decide : (-1 : Fin n) ≠ 0) hz
  have hii := Field.mul_inv_cancel hin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e
  · apply h₂; grobner
  · apply h₁; grobner
  · apply h₁; grobner
  · apply h₁; grobner
  · apply h₁; grobner
  · apply h₂; grobner

theorem sqrt_ratio_i_relation {u v : Fin n} (hv : v ≠ 0) :
    v * (sqrt_ratio_i u v).2^2 =
      if (sqrt_ratio_i u v).1 then u else SQRT_M1 * u := by
  by_cases hu : u = 0
  · subst u
    rw [sqrt_ratio_i_zero_num hv]
    change v * (0 : Fin n)^2 = 0
    grobner
  let r := ratioCandidate u v
  have hs := SQRT_M1_sq
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ratio_check_nonoverlap hu
  simp only [sqrt_ratio_i, ite_eq_right hv]
  change v * (ct_abs (if v*r^2 = -u ∨ v*r^2 = -u * SQRT_M1 then r*SQRT_M1 else r))^2 =
    if decide (v*r^2 = u ∨ v*r^2 = -u) then u else SQRT_M1*u
  obtain e | e | e | e := ratio_check_cases hu hv
  · change v * r^2 = u at e
    have h : u ≠ -u * SQRT_M1 := Ne.symm h₄
    simp only [e, h₁, h, or_self, ite_false, true_or, decide_true, ite_true, ct_abs_sq]
  · change v * r^2 = -u at e
    simp only [e, true_or, or_true, decide_true, ite_true, ct_abs_sq]
    grobner
  · change v * r^2 = u * SQRT_M1 at e
    simp only [e, h₂, h₃, h₆, or_self, decide_false, ite_false, ct_abs_sq]
    grobner
  · change v * r^2 = -u * SQRT_M1 at e
    simp only [e, h₄, h₅, or_true, or_self, decide_false, ite_true, ct_abs_sq]
    grobner

theorem sqrt_ratio_i_spec {u v : Fin n} (hv : v ≠ 0) :
    ((sqrt_ratio_i u v).1 = true ↔ ∃ x : Fin n, x^2 = u / v) ∧
      v * (sqrt_ratio_i u v).2^2 = (if (sqrt_ratio_i u v).1 then u else SQRT_M1 * u) ∧
      (sqrt_ratio_i u v).2.val % 2 = 0 := by
  have hr := sqrt_ratio_i_relation (u := u) hv
  refine ⟨?_, hr, sqrt_ratio_i_even u v⟩
  have hi := Field.mul_inv_cancel hv
  constructor
  · intro h
    refine ⟨(sqrt_ratio_i u v).2, ?_⟩
    simp only [h, ite_true] at hr
    change _ = u * v⁻¹
    grobner
  · rintro ⟨x, hx⟩
    cases h : (sqrt_ratio_i u v).1
    · have hu : u ≠ 0 := by
        intro hz
        rw [hz, sqrt_ratio_i_zero_num hv] at h
        contradiction
      change x^2 = u * v⁻¹ at hx
      have hux : x ≠ 0 := by
        intro hz
        rw [hz, show (0 : Fin n)^2 = 0 by decide] at hx
        exact (Field.of_mul_eq_zero hx.symm).elim hu (fun h => hv (Field.inv_eq_zero_iff.mp h))
      have hix := Field.mul_inv_cancel hux
      simp only [h, Bool.false_eq_true, ite_false] at hr
      exact False.elim (SQRT_M1_nonsquare ((sqrt_ratio_i u v).2 * x⁻¹) (by grobner))
    · rfl

/-! ## Extended Edwards coordinates -/

abbrev F := Fin n

/-- Extended projective coordinates for Liquidus416. The validity predicate
records the curve equation, consistency of the extra coordinate, and (Z ≠ 0). -/
structure Coords where
  x : F
  y : F
  z : F
  t : F

def Curve (P : Coords) : Prop :=
  -P.x^2 + P.y^2 = P.z^2 + d_L * P.t^2

def OnCurve (P : Coords) : Prop :=
  P.z ≠ 0 ∧ P.x * P.y = P.z * P.t ∧ Curve P

def ProjEq (P Q : Coords) : Prop :=
  P.x * Q.z = Q.x * P.z ∧ P.y * Q.z = Q.y * P.z

def affine (x y : F) : Coords := ⟨x, y, 1, x*y⟩

def AffineCurve (x y : F) : Prop :=
  -x^2 + y^2 = 1 + d_L*x^2*y^2

def identity : Coords := affine 0 1

def neg (P : Coords) : Coords := ⟨-P.x, P.y, P.z, -P.t⟩

def scale (s : F) (P : Coords) : Coords := ⟨s*P.x, s*P.y, s*P.z, s*P.t⟩

private theorem product_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun h => (Field.of_mul_eq_zero h).elim ha hb

private theorem cancel_factor {s x y : F} (hs : s ≠ 0) : s*x = s*y ↔ x = y := by
  constructor
  · intro h
    have hi := Field.mul_inv_cancel hs
    have hl := congrArg (s⁻¹ * ·) h
    grobner
  · rintro rfl
    rfl

theorem affine_onCurve {x y : F} (h : AffineCurve x y) : OnCurve (affine x y) := by
  refine ⟨Ne.symm Field.zero_ne_one, ?_, ?_⟩
  · change x*y = 1*(x*y)
    grobner
  · unfold AffineCurve at h
    change -x^2 + y^2 = 1^2 + d_L*(x*y)^2
    grobner

theorem identity_onCurve : OnCurve identity := by
  unfold OnCurve Curve identity affine
  decide +kernel

theorem neg_onCurve {P : Coords} (hp : OnCurve P) : OnCurve (neg P) := by
  obtain ⟨hz, ht, hc⟩ := hp
  unfold Curve at hc
  refine ⟨hz, ?_, ?_⟩
  · change (-P.x)*P.y = P.z*(-P.t)
    grobner
  · unfold Curve neg
    grobner

theorem scale_onCurve {s : F} {P : Coords} (hs : s ≠ 0) (hp : OnCurve P) :
    OnCurve (scale s P) := by
  obtain ⟨hz, ht, hc⟩ := hp
  unfold Curve at hc
  refine ⟨product_ne_zero hs hz, ?_, ?_⟩
  · change (s*P.x)*(s*P.y) = (s*P.z)*(s*P.t)
    grobner
  · unfold Curve scale
    grobner

theorem chart {P : Coords} (h : OnCurve P) :
    ∃ x y, AffineCurve x y ∧ P = scale P.z (affine x y) := by
  obtain ⟨hz, ht, hc⟩ := h
  let i := P.z⁻¹
  have hi : P.z*i = 1 := Field.mul_inv_cancel hz
  have hi' : i ≠ 0 := by
    dsimp [i]
    exact fun h => hz (Field.inv_eq_zero_iff.mp h)
  have hscaled := scale_onCurve hi' (show OnCurve P from ⟨hz, ht, hc⟩)
  have ht' := hscaled.2.1
  have hc' := hscaled.2.2
  change (i*P.x)*(i*P.y) = (i*P.z)*(i*P.t) at ht'
  change -(i*P.x)^2 + (i*P.y)^2 = (i*P.z)^2 + d_L*(i*P.t)^2 at hc'
  rw [CommSemiring.mul_comm i P.z, hi] at ht' hc'
  rw [Semiring.one_mul] at ht'
  refine ⟨i*P.x, i*P.y, ?_, ?_⟩
  · unfold AffineCurve
    grobner
  · change P = ⟨P.z*(i*P.x), P.z*(i*P.y), P.z*1, P.z*((i*P.x)*(i*P.y))⟩
    rw [ht', ← Semiring.mul_assoc, hi, Semiring.one_mul,
      ← Semiring.mul_assoc, hi, Semiring.one_mul,
      ← Semiring.mul_assoc, hi, Semiring.one_mul, Semiring.mul_one]

theorem projEq_refl (P : Coords) : ProjEq P P := ⟨rfl, rfl⟩

theorem projEq_symm {P Q : Coords} (h : ProjEq P Q) : ProjEq Q P :=
  ⟨h.1.symm, h.2.symm⟩

theorem projEq_trans {P Q R : Coords} (hq : OnCurve Q)
    (hpq : ProjEq P Q) (hqr : ProjEq Q R) : ProjEq P R := by
  obtain ⟨hx, hy⟩ := hpq
  obtain ⟨jx, jy⟩ := hqr
  unfold ProjEq
  constructor <;> apply (cancel_factor hq.1).mp <;> grobner

private theorem cross_scaled {P Q : Coords} (h : ProjEq P Q) (s t : F) :
    ProjEq (scale s P) (scale t Q) := by
  obtain ⟨hx, hy⟩ := h
  simp only [ProjEq, scale]
  constructor <;> grobner

theorem projEq_scale_iff {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) (P Q : Coords) :
    ProjEq (scale s P) (scale t Q) ↔ ProjEq P Q := by
  constructor
  · rintro ⟨hx, hy⟩
    change (s*P.x)*(t*Q.z) = (t*Q.x)*(s*P.z) at hx
    change (s*P.y)*(t*Q.z) = (t*Q.y)*(s*P.z) at hy
    exact ⟨(cancel_factor (product_ne_zero hs ht)).mp (by grobner),
      (cancel_factor (product_ne_zero hs ht)).mp (by grobner)⟩
  · intro h
    exact cross_scaled h _ _

/-- On valid coordinates the projective relation gives a common nonzero
scale factor for all four coordinates. -/
theorem projEq_iff_scale {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    ProjEq P Q ↔ ∃ s : F, s ≠ 0 ∧ P = scale s Q := by
  obtain ⟨x, y, _, hP⟩ := chart hp
  obtain ⟨u, v, _, hQ⟩ := chart hq
  constructor
  · intro h
    have he : ProjEq (affine x y) (affine u v) :=
      (projEq_scale_iff hp.1 hq.1 _ _).mp (hP ▸ hQ ▸ h)
    simp only [ProjEq, affine, Semiring.mul_one] at he
    rcases he with ⟨rfl, rfl⟩
    let s := P.z*Q.z⁻¹
    have hs : s ≠ 0 := product_ne_zero hp.1 (fun h => hq.1 (Field.inv_eq_zero_iff.mp h))
    refine ⟨s, hs, ?_⟩
    have hz : s*Q.z = P.z := by
      dsimp [s]
      rw [Semiring.mul_assoc, Field.inv_mul_cancel hq.1, Semiring.mul_one]
    calc
      P = scale P.z (affine x y) := hP
      _ = scale s (scale Q.z (affine x y)) := by
        simp only [scale, affine, Coords.mk.injEq]
        exact ⟨by grobner, by grobner, by grobner, by grobner⟩
      _ = scale s Q := congrArg (scale s) hQ.symm
  · rintro ⟨s, _, rfl⟩
    simp only [ProjEq, scale]
    constructor <;> grobner

theorem neg_projEq_compat {P Q : Coords} (h : ProjEq P Q) : ProjEq (neg P) (neg Q) := by
  obtain ⟨hx, hy⟩ := h
  simp only [ProjEq, neg]
  exact ⟨by grobner, hy⟩

private theorem one_sub_d_square_ne_zero (y : F) : 1 - d_L*y^2 ≠ 0 := by
  intro h
  exact dL_nonsquare (d_L*y) (by grobner)

theorem affine_denominator (y : F) : 1 + d_L*y^2 ≠ 0 := by
  intro h
  have hi := SQRT_M1_sq
  exact dL_nonsquare (SQRT_M1*d_L*y) (by grobner)

private def xNumerator (x y u v : F) : F := x*v + y*u

private def yNumerator (x y u v : F) : F := y*v + x*u

private def sumCoords (x y u v : F) : Coords :=
  let k := d_L*x*y*u*v
  let e := xNumerator x y u v
  let h := yNumerator x y u v
  ⟨(1-k)*e, (1+k)*h, (1-k)*(1+k), e*h⟩

/-- For (c=d_L x^2 y^2), a vanishing denominator would imply that
(-x^2,y^2) and (-cu^2,cv^2) have the same sum and product. Equality
of one of the latter roots with (-x^2) forces a square root of (d_L). -/
private theorem denominator {x y u v : F} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    (d_L*x*y*u*v)^2 ≠ 1 := by
  intro bad
  unfold AffineCurve at hp hq
  let c := d_L*x^2*y^2
  have hc : c*(-u^2+v^2) = -x^2+y^2 := by
    rw [hq, hp]
    dsimp [c]
    grobner
  have hprod : c^2*u^2*v^2 = x^2*y^2 := by
    dsimp [c]
    grobner
  have factor : (-x^2 + c*u^2)*(-x^2-c*v^2) = 0 := by
    clear hp hq bad
    grobner
  have hx : x ≠ 0 := by
    intro hz
    subst x
    have hn : (0 : F) ≠ 1 := Field.zero_ne_one
    apply hn
    simpa only [Semiring.mul_zero, Semiring.zero_mul, Semiring.pow_two] using bad
  have hxx := product_ne_zero hx hx
  rcases Field.of_mul_eq_zero factor with hu | hv
  · exact product_ne_zero hxx (one_sub_d_square_ne_zero (y*u)) (by dsimp [c] at hu; grobner)
  · exact product_ne_zero hxx (affine_denominator (y*v)) (by dsimp [c] at hv; grobner)

private theorem sum_onCurve {x y u v : F} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    OnCurve (sumCoords x y u v) := by
  let k := d_L*x*y*u*v
  let e := xNumerator x y u v
  let h := yNumerator x y u v
  let f := 1-k
  let g := 1+k
  have hf : f*g ≠ 0 := by
    intro hz
    apply denominator hp hq
    change k^2 = 1
    dsimp [f, g] at hz
    grobner
  refine ⟨hf, ?_, ?_⟩
  · change (f*e)*(g*h) = (f*g)*(e*h)
    grobner
  · change -(f*e)^2 + (g*h)^2 = (f*g)^2 + d_L*(e*h)^2
    have factor :
        -f^2*e^2 + g^2*h^2 - d_L*e^2*h^2 =
        ((-x^2+y^2)-d_L*x^2*y^2*(-u^2+v^2)) *
        ((-u^2+v^2)-d_L*u^2*v^2*(-x^2+y^2)) := by
      dsimp [f, g, k, e, h, xNumerator, yNumerator]
      grobner
    unfold AffineCurve at hp hq
    rw [hp, hq] at factor
    have residual : -f^2*e^2 + g^2*h^2 - d_L*e^2*h^2 = (f*g)^2 := factor.trans (by
      clear hp hq hf factor
      dsimp [f, g, k]
      grobner)
    clear hp hq hf factor
    generalize f = f' at residual ⊢
    generalize g = g' at residual ⊢
    grobner

private def finishAdd (a b c d : F) : Coords :=
  let e := b-a
  let f := d-c
  let g := d+c
  let h := b+a
  ⟨e*f, g*h, f*g, e*h⟩

/-- Complete HWCD extended addition for (a=-1). -/
def add (P Q : Coords) : Coords :=
  finishAdd ((P.y-P.x)*(Q.y-Q.x)) ((P.y+P.x)*(Q.y+Q.x))
    (2*d_L*P.t*Q.t) (2*P.z*Q.z)

/-- Mixed HWCD addition specializes the second input to the affine chart. -/
def add_affine (P : Coords) (x y : F) : Coords :=
  finishAdd ((P.y-P.x)*(y-x)) ((P.y+P.x)*(y+x)) (2*d_L*P.t*(x*y)) (2*P.z)

theorem add_affine_eq_add (P : Coords) (x y : F) :
    add_affine P x y = add P (affine x y) := by
  simp only [add_affine, add, affine, Semiring.mul_one]

/-- HWCD extended doubling. -/
def double (P : Coords) : Coords :=
  let a := P.x^2
  let b := P.y^2
  let c := 2*P.z^2
  let d := -a
  let e := (P.x+P.y)^2-a-b
  let g := d+b
  let f := g-c
  let h := d-b
  ⟨e*f, g*h, f*g, e*h⟩

private theorem add_homogeneous (s t : F) (P Q : Coords) :
    add (scale s P) (scale t Q) = scale ((s*t)^2) (add P Q) := by
  simp only [add, finishAdd, scale, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner, by grobner⟩

private theorem add_scaled {P Q : Coords} {s t x y u v : F}
    (hP : P = scale s (affine x y)) (hQ : Q = scale t (affine u v)) :
    add P Q = scale ((s*t)^2*4) (sumCoords x y u v) := by
  rw [hP, hQ, add_homogeneous]
  simp only [add, finishAdd, scale, affine, sumCoords, xNumerator, yNumerator, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner, by grobner⟩

private theorem double_scaled {P : Coords} {s x y : F} (h : AffineCurve x y)
    (hP : P = scale s (affine x y)) :
    double P = scale (-(s^4)) (sumCoords x y x y) := by
  rw [hP]
  unfold AffineCurve at h
  simp only [double, scale, affine, sumCoords, xNumerator, yNumerator, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner, by grobner⟩

private theorem square_ne_zero {z : F} (hz : z ≠ 0) : z^2 ≠ 0 :=
  fun h => hz (Field.of_pow_eq_zero z 2 h)

theorem add_complete {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    OnCurve (add P Q) := by
  obtain ⟨x, y, hc, hP⟩ := chart hp
  obtain ⟨u, v, hc', hQ⟩ := chart hq
  rw [add_scaled hP hQ]
  exact scale_onCurve (product_ne_zero (square_ne_zero (product_ne_zero hp.1 hq.1)) (by decide))
    (sum_onCurve hc hc')

theorem add_affine_complete {P : Coords} {x y : F} (hp : OnCurve P) (hq : AffineCurve x y) :
    OnCurve (add_affine P x y) := by
  rw [add_affine_eq_add]
  exact add_complete hp (affine_onCurve hq)

theorem double_complete {P : Coords} (hp : OnCurve P) : OnCurve (double P) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  rw [double_scaled hc hs]
  apply scale_onCurve ?_ (sum_onCurve hc hc)
  intro h
  exact hp.1 (Field.of_pow_eq_zero P.z 4 (by grobner))

theorem double_eq_add_self {P : Coords} (hp : OnCurve P) : ProjEq (double P) (add P P) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  rw [double_scaled hc hs, add_scaled hs hs]
  exact cross_scaled (projEq_refl _) _ _

theorem add_projEq_compat {P₁ P₂ Q₁ Q₂ : Coords}
    (hp₁ : OnCurve P₁) (hp₂ : OnCurve P₂) (hq₁ : OnCurve Q₁) (hq₂ : OnCurve Q₂)
    (hP : ProjEq P₁ P₂) (hQ : ProjEq Q₁ Q₂) : ProjEq (add P₁ Q₁) (add P₂ Q₂) := by
  obtain ⟨s, _, hPs⟩ := (projEq_iff_scale hp₁ hp₂).mp hP
  obtain ⟨t, _, hQs⟩ := (projEq_iff_scale hq₁ hq₂).mp hQ
  rw [hPs, hQs, add_homogeneous]
  simp only [ProjEq, scale]
  constructor <;> grobner

theorem add_affine_projEq_compat {P Q : Coords} {x y : F}
    (hp : OnCurve P) (hq : OnCurve Q) (h : ProjEq P Q) (hxy : AffineCurve x y) :
    ProjEq (add_affine P x y) (add_affine Q x y) := by
  rw [add_affine_eq_add, add_affine_eq_add]
  exact add_projEq_compat hp hq (affine_onCurve hxy) (affine_onCurve hxy) h (projEq_refl _)

theorem double_projEq_compat {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : ProjEq P Q) : ProjEq (double P) (double Q) :=
  projEq_trans (add_complete hp hp) (double_eq_add_self hp)
    (projEq_trans (add_complete hq hq) (add_projEq_compat hp hq hp hq h h)
      (projEq_symm (double_eq_add_self hq)))

private theorem add_comm_coords (P Q : Coords) : add P Q = add Q P := by
  unfold add
  congr 1 <;> grobner

theorem add_comm (P Q : Coords) : ProjEq (add P Q) (add Q P) := by
  rw [add_comm_coords P Q]
  exact projEq_refl _

private theorem identity_chart : identity = scale 1 (affine 0 1) := by
  simp only [identity, scale, Semiring.one_mul]

theorem add_identity_left {P : Coords} (hp : OnCurve P) : ProjEq (add identity P) P := by
  obtain ⟨x, y, _, hs⟩ := chart hp
  rw [add_scaled identity_chart hs]
  conv => rhs; rw [hs]
  simp only [ProjEq, scale, sumCoords, xNumerator, yNumerator, affine]
  constructor <;> grobner

theorem add_identity_right {P : Coords} (hp : OnCurve P) : ProjEq (add P identity) P := by
  rw [add_comm_coords P identity]
  exact add_identity_left hp

theorem add_neg_right {P : Coords} (hp : OnCurve P) : ProjEq (add P (neg P)) identity := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  have hn : neg P = scale P.z (affine (-x) y) := by
    conv => lhs; rw [hs]
    simp only [neg, scale, affine, Coords.mk.injEq]
    exact ⟨by grobner, trivial, trivial, by grobner⟩
  rw [add_scaled hs hn]
  unfold AffineCurve at hc
  simp only [ProjEq, scale, sumCoords, xNumerator, yNumerator, identity, affine]
  constructor <;> grobner

theorem add_neg_left {P : Coords} (hp : OnCurve P) : ProjEq (add (neg P) P) identity := by
  rw [add_comm_coords (neg P) P]
  exact add_neg_right hp

/-- The extended-coordinate product of an affine-chart sum with a third
affine-chart point, with the common factor four removed. -/
private def leftSum (x y u v r s : F) : Coords :=
  let A := sumCoords x y u v
  let c := d_L * xNumerator x y u v * yNumerator x y u v * r * s
  let e := A.x*s + A.y*r
  let h := A.y*s + A.x*r
  let f := A.z-c
  let g := A.z+c
  ⟨e*f, g*h, f*g, e*h⟩

private theorem add_sum_affine (x y u v r s : F) :
    add (sumCoords x y u v) (affine r s) = scale 4 (leftSum x y u v r s) := by
  simp only [add, finishAdd, leftSum, sumCoords, scale, affine, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner, by grobner⟩

private def dUntwisted : F := 12918

private def xNumUntwisted (x y u v : F) : F := x*v + y*u

private def yNumUntwisted (x y u v : F) : F := y*v - x*u

private theorem untwisted_assoc_hx (x y u v r s : F)
    (hp : x^2 + y^2 = 1 + dUntwisted*x^2*y^2)
    (hq : u^2 + v^2 = 1 + dUntwisted*u^2*v^2)
    (hr : r^2 + s^2 = 1 + dUntwisted*r^2*s^2) :
    let k1 := dUntwisted*x*y*u*v
    let ax := (1-k1)*xNumUntwisted x y u v
    let ay := (1+k1)*yNumUntwisted x y u v
    let az := (1-k1)*(1+k1)
    let a := dUntwisted*xNumUntwisted x y u v*yNumUntwisted x y u v*r*s
    let k2 := dUntwisted*u*v*r*s
    let bx := (1-k2)*xNumUntwisted u v r s
    let by_ := (1+k2)*yNumUntwisted u v r s
    let bz := (1-k2)*(1+k2)
    let b := dUntwisted*xNumUntwisted u v r s*yNumUntwisted u v r s*x*y
    (ax*s + ay*r)*(bz + b) = (bx*y + by_*x)*(az + a) := by
  simp only [xNumUntwisted, yNumUntwisted, dUntwisted] at *
  grobner

private theorem untwisted_assoc_hy (x y u v r s : F)
    (hp : x^2 + y^2 = 1 + dUntwisted*x^2*y^2)
    (hq : u^2 + v^2 = 1 + dUntwisted*u^2*v^2)
    (hr : r^2 + s^2 = 1 + dUntwisted*r^2*s^2) :
    let k1 := dUntwisted*x*y*u*v
    let ax := (1-k1)*xNumUntwisted x y u v
    let ay := (1+k1)*yNumUntwisted x y u v
    let az := (1-k1)*(1+k1)
    let a := dUntwisted*xNumUntwisted x y u v*yNumUntwisted x y u v*r*s
    let k2 := dUntwisted*u*v*r*s
    let bx := (1-k2)*xNumUntwisted u v r s
    let by_ := (1+k2)*yNumUntwisted u v r s
    let bz := (1-k2)*(1+k2)
    let b := dUntwisted*xNumUntwisted u v r s*yNumUntwisted u v r s*x*y
    (ay*s - ax*r)*(bz - b) = (by_*y - bx*x)*(az - a) := by
  simp only [xNumUntwisted, yNumUntwisted, dUntwisted] at *
  grobner

private theorem twist_to_untwisted {x y : F} (h : AffineCurve x y) :
    (SQRT_M1*x)^2 + y^2 = 1 + dUntwisted*(SQRT_M1*x)^2*y^2 := by
  have hi := SQRT_M1_sq
  unfold AffineCurve d_L at h
  unfold dUntwisted
  grobner

private theorem affine_assoc (x y u v r s : F)
    (hp : AffineCurve x y) (hq : AffineCurve u v) (hr : AffineCurve r s) :
    ProjEq (leftSum x y u v r s) (leftSum u v r s x y) := by
  have hi := SQRT_M1_sq
  have hin : SQRT_M1 ≠ 0 := by
    intro h
    have hz : (-1 : F) = 0 := by grobner
    exact (by decide : (-1 : F) ≠ 0) hz
  have hux := untwisted_assoc_hx (SQRT_M1*x) y (SQRT_M1*u) v (SQRT_M1*r) s
    (twist_to_untwisted hp) (twist_to_untwisted hq) (twist_to_untwisted hr)
  have huy := untwisted_assoc_hy (SQRT_M1*x) y (SQRT_M1*u) v (SQRT_M1*r) s
    (twist_to_untwisted hp) (twist_to_untwisted hq) (twist_to_untwisted hr)
  clear hp hq hr
  have hk (a₁ b₁ a₂ b₂ : F) : dUntwisted*(SQRT_M1*a₁)*b₁*(SQRT_M1*a₂)*b₂ = d_L*a₁*b₁*a₂*b₂ := by
    clear hux huy; unfold dUntwisted d_L; grobner
  have hxN (a₁ b₁ a₂ b₂ : F) :
      xNumUntwisted (SQRT_M1*a₁) b₁ (SQRT_M1*a₂) b₂ = SQRT_M1 * xNumerator a₁ b₁ a₂ b₂ := by
    clear hux huy; unfold xNumUntwisted xNumerator; grobner
  have hyN (a₁ b₁ a₂ b₂ : F) :
      yNumUntwisted (SQRT_M1*a₁) b₁ (SQRT_M1*a₂) b₂ = yNumerator a₁ b₁ a₂ b₂ := by
    clear hux huy; unfold yNumUntwisted yNumerator; grobner
  simp only [hk, hxN, hyN] at hux huy
  let A := sumCoords x y u v
  let B := sumCoords u v r s
  let a := d_L * xNumerator x y u v * yNumerator x y u v * r * s
  let b := d_L * xNumerator u v r s * yNumerator u v r s * x * y
  have hx : (A.x*s + A.y*r)*(B.z + b) = (B.x*y + B.y*x)*(A.z + a) := by
    apply (cancel_factor hin).mp
    have e1 : ((1 - d_L*x*y*u*v)*(SQRT_M1*xNumerator x y u v)*s +
        (1 + d_L*x*y*u*v)*yNumerator x y u v*(SQRT_M1*r)) *
        ((1 - d_L*u*v*r*s)*(1 + d_L*u*v*r*s) + b) =
        SQRT_M1 * ((A.x*s + A.y*r)*(B.z + b)) := by
      clear hux huy; simp only [A, B, sumCoords]; grobner
    have e2 : ((1 - d_L*u*v*r*s)*(SQRT_M1*xNumerator u v r s)*y +
        (1 + d_L*u*v*r*s)*yNumerator u v r s*(SQRT_M1*x)) *
        ((1 - d_L*x*y*u*v)*(1 + d_L*x*y*u*v) + a) =
        SQRT_M1 * ((B.x*y + B.y*x)*(A.z + a)) := by
      clear hux huy e1; simp only [A, B, sumCoords]; grobner
    exact e1.symm.trans (hux.trans e2)
  have hy : (A.y*s + A.x*r)*(B.z - b) = (B.y*y + B.x*x)*(A.z - a) := by
    have e1 : ((1 + d_L*x*y*u*v)*yNumerator x y u v*s -
        (1 - d_L*x*y*u*v)*(SQRT_M1*xNumerator x y u v)*(SQRT_M1*r)) *
        ((1 - d_L*u*v*r*s)*(1 + d_L*u*v*r*s) - b) =
        (A.y*s + A.x*r)*(B.z - b) := by
      clear hux huy hx; simp only [A, B, sumCoords]; grobner
    have e2 : ((1 + d_L*u*v*r*s)*yNumerator u v r s*y -
        (1 - d_L*u*v*r*s)*(SQRT_M1*xNumerator u v r s)*(SQRT_M1*x)) *
        ((1 - d_L*x*y*u*v)*(1 + d_L*x*y*u*v) - a) =
        (B.y*y + B.x*x)*(A.z - a) := by
      clear hux huy hx e1; simp only [A, B, sumCoords]; grobner
    exact e1.symm.trans (huy.trans e2)
  change ProjEq
    ⟨(A.x*s+A.y*r)*(A.z-a), (A.z+a)*(A.y*s+A.x*r), (A.z-a)*(A.z+a), _⟩
    ⟨(B.x*y+B.y*x)*(B.z-b), (B.z+b)*(B.y*y+B.x*x), (B.z-b)*(B.z+b), _⟩
  clear hux huy hi hin hk hxN hyN
  unfold ProjEq
  constructor <;> grobner

theorem add_assoc {P Q R : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (hr : OnCurve R) : ProjEq (add (add P Q) R) (add P (add Q R)) := by
  obtain ⟨x, y, hxy, hP⟩ := chart hp
  obtain ⟨u, v, huv, hQ⟩ := chart hq
  obtain ⟨r, s, hrs, hR⟩ := chart hr
  rw [add_comm_coords P (add Q R), add_scaled hP hQ, add_scaled hQ hR]
  conv in add _ R => rw [hR]
  conv in add _ P => rw [hP]
  rw [add_homogeneous, add_homogeneous, add_sum_affine, add_sum_affine]
  exact cross_scaled (cross_scaled (affine_assoc x y u v r s hxy huv hrs) _ _) _ _

/-- Repeated addition of a point, starting at the identity. -/
def scalarAction : Nat → Coords → Coords
  | 0, _ => identity
  | n + 1, P => add (scalarAction n P) P

theorem scalarAction_onCurve (n : Nat) {P : Coords} (hp : OnCurve P) :
    OnCurve (scalarAction n P) := by
  induction n with
  | zero => exact identity_onCurve
  | succ n ih => exact add_complete ih hp

theorem scalarAction_add (m n : Nat) {P : Coords} (hp : OnCurve P) :
    ProjEq (scalarAction (m + n) P) (add (scalarAction m P) (scalarAction n P)) := by
  induction n with
  | zero => exact projEq_symm (add_identity_right (scalarAction_onCurve m hp))
  | succ n ih =>
    have hM := scalarAction_onCurve m hp
    have hN := scalarAction_onCurve n hp
    have h := add_projEq_compat (scalarAction_onCurve (m+n) hp) (add_complete hM hN)
      hp hp ih (projEq_refl P)
    exact projEq_trans (add_complete (add_complete hM hN) hp) h (add_assoc hM hN hp)

theorem scalarAction_mul (m n : Nat) {P : Coords} (hp : OnCurve P) :
    ProjEq (scalarAction (m * n) P) (scalarAction m (scalarAction n P)) := by
  induction m with
  | zero => simpa only [Nat.zero_mul, scalarAction] using projEq_refl identity
  | succ m ih =>
    rw [Nat.succ_mul]
    have h₁ := scalarAction_onCurve (m*n) hp
    have h₂ := scalarAction_onCurve n hp
    have h₃ := scalarAction_onCurve m h₂
    exact projEq_trans (add_complete h₁ h₂) (scalarAction_add (m*n) n hp)
      (add_projEq_compat h₁ h₃ h₂ h₂ ih (projEq_refl _))

theorem scalarAction_compat (n : Nat) {P Q : Coords}
    (hp : OnCurve P) (hq : OnCurve Q) (h : ProjEq P Q) :
    ProjEq (scalarAction n P) (scalarAction n Q) := by
  induction n with
  | zero => exact projEq_refl identity
  | succ n ih =>
    exact add_projEq_compat (scalarAction_onCurve n hp) (scalarAction_onCurve n hq) hp hq ih h
theorem scalarAction_identity (n : Nat) : ProjEq (scalarAction n identity) identity := by
  induction n with
  | zero => exact projEq_refl identity
  | succ n ih =>
    have hn := scalarAction_onCurve n identity_onCurve
    exact projEq_trans hn (add_identity_right hn) ih


/-- Evaluate the order certificate by binary doubling and addition. -/
private def binaryMultiple (P : Coords) (n : Nat) : Coords :=
  if n = 0 then identity
  else
    let A := double (binaryMultiple P (n/2))
    if n % 2 = 0 then A else add A P
termination_by n

private theorem binaryMultiple_spec {P : Coords} (hp : OnCurve P) (n : Nat) :
    OnCurve (binaryMultiple P n) ∧ ProjEq (binaryMultiple P n) (scalarAction n P) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [binaryMultiple]
    split
    · rename_i e
      subst n
      exact ⟨identity_onCurve, projEq_refl _⟩
    · obtain ⟨ha, he⟩ := ih (n/2) (by omega)
      let k := n/2
      have hk := scalarAction_onCurve k hp
      have h₂ := double_complete ha
      have he₂ : ProjEq (double (binaryMultiple P k)) (scalarAction (k+k) P) :=
        projEq_trans (double_complete hk) (double_projEq_compat ha hk he)
          (projEq_trans (add_complete hk hk) (double_eq_add_self hk)
            (projEq_symm (scalarAction_add k k hp)))
      split
      · refine ⟨h₂, ?_⟩
        conv in scalarAction n P => rw [show n = k+k by dsimp [k]; omega]
        exact he₂
      · have hn : n = k+k+1 := by dsimp [k]; omega
        refine ⟨add_complete h₂ hp, ?_⟩
        conv in scalarAction n P => rw [hn]
        exact add_projEq_compat h₂ (scalarAction_onCurve (k+k) hp) hp hp he₂ (projEq_refl _)

/-- The specified generator of the prime order subgroup. -/
def G_E_L : Coords :=
  affine
    33209701310497554283417789321658714362782912759583074411470177075740996974709896244727828991389850493725329724092368728612544
    23076862910495951090685043480416734481282490750753089836845921478335370648888434390774850082298899078423248544408839563895013

theorem G_E_L_onCurve : OnCurve G_E_L := by
  unfold OnCurve Curve G_E_L affine
  decide +kernel

theorem G_E_L_ne_identity : ¬ ProjEq G_E_L identity := by
  unfold ProjEq G_E_L identity affine
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem generator_order_certificate : ProjEq (binaryMultiple G_E_L nL) identity := by
  unfold ProjEq
  decide +kernel

theorem G_E_L_period : ProjEq (scalarAction nL G_E_L) identity := by
  obtain ⟨hp, h⟩ := binaryMultiple_spec G_E_L_onCurve nL
  exact @projEq_trans (scalarAction nL G_E_L) (binaryMultiple G_E_L nL) identity
    hp (projEq_symm h) generator_order_certificate

/-- Multiplication by the cofactor of Liquidus416. -/
def mul_by_cofactor (P : Coords) : Coords := double (double P)

theorem mul_by_cofactor_complete {P : Coords} (hp : OnCurve P) :
    OnCurve (mul_by_cofactor P) :=
  double_complete (double_complete hp)

private theorem double_spec {P : Coords} (hp : OnCurve P) :
    ProjEq (double P) (scalarAction 2 P) := by
  change ProjEq (double P) (add (add identity P) P)
  exact projEq_trans (add_complete hp hp) (double_eq_add_self hp)
    (add_projEq_compat hp (add_complete identity_onCurve hp) hp hp
      (projEq_symm (add_identity_left hp)) (projEq_refl _))

theorem mul_by_cofactor_spec {P : Coords} (hp : OnCurve P) :
    ProjEq (mul_by_cofactor P) (scalarAction 4 P) := by
  have h₁ := double_spec (double_complete hp)
  have h₂ := scalarAction_compat 2 (double_complete hp) (scalarAction_onCurve 2 hp) (double_spec hp)
  exact projEq_trans (scalarAction_onCurve 2 (double_complete hp)) h₁
    (projEq_trans (scalarAction_onCurve 2 (scalarAction_onCurve 2 hp)) h₂
      (projEq_symm (scalarAction_mul 2 2 hp)))


section Montgomery

set_option maxRecDepth 2048

open Lean.Grind
open ECPP (mul_ne₀ mul_cancel₀ square_eq)

/-- The coefficients of the Montgomery model of Liquidus416. -/
def A_L : F :=
  25783485757085822260646167648012256099238902726242052529640035517173962158764255254909238707729171750391292327390909079982410

def B_L : F :=
  16524096245490088072276412066085090449778996983471945504577487193107550697531207794844653109818809893384663337358630120491777

private theorem AL_ne_zero : A_L ≠ 0 := by decide +kernel
private theorem BL_ne_zero : B_L ≠ 0 := by decide +kernel
private theorem AL_add_two : A_L + 2 = -B_L := by decide +kernel
private theorem AL_sub_two : A_L - 2 = d_L * B_L := by decide +kernel
private theorem two_ne_zero : (2 : F) ≠ 0 := by decide +kernel
private theorem four_ne_zero : (4 : F) ≠ 0 := by decide +kernel
private theorem dL_add_one : d_L + 1 ≠ 0 := by decide +kernel

private theorem mont_eq_div {a b c : F} (hb : b ≠ 0) (h : c * b = a) : c = a / b := by
  apply mul_cancel₀ hb
  rw [CommSemiring.mul_comm b c, h, CommSemiring.mul_comm b (a / b), Field.div_mul_cancel hb]

private theorem montgomery_fraction_relation (u y : F) :
    u * (1 - y) = 1 + y ↔ y * (u + 1) = u - 1 := by
  constructor <;> intro h <;> grobner

private theorem montgomery_fraction_u_add_one {u y : F} (h : u * (1 - y) = 1 + y) :
    u + 1 ≠ 0 := by
  intro he
  have hu : u = -1 := (AddCommGroup.sub_eq_zero_iff).mp (by
    rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_neg]
    exact he)
  have hy := (montgomery_fraction_relation u y).mp h
  rw [he, Semiring.mul_zero, hu, show (-1 : F) - 1 = -2 by decide] at hy
  exact two_ne_zero ((AddCommGroup.neg_eq_zero 2).mp hy.symm)

private theorem montgomery_fraction_one_sub_y {u y : F} (h : y * (u + 1) = u - 1) :
    1 - y ≠ 0 := by
  intro he
  have hy := (AddCommGroup.sub_eq_zero_iff).mp he
  have hu := (montgomery_fraction_relation u y).mpr h
  rw [he, Semiring.mul_zero, ← hy, show (1 : F) + 1 = 2 by decide] at hu
  exact two_ne_zero hu.symm

theorem montgomery_negative_ratio : -A_L / B_L = (12919 : F) / 2 := by
  symm
  apply mont_eq_div BL_ne_zero
  apply mul_cancel₀ two_ne_zero
  have hdiv := Field.div_mul_cancel (x := (12919 : F)) two_ne_zero
  have h : 12919 * B_L = 2 * -A_L := by decide +kernel
  grobner

/-- The right-hand side of the Montgomery equation, in factored form. -/
def montgomeryRhs (u : F) : F := u * (u ^ 2 + A_L * u + 1)

def OnMontgomery (u v : F) : Prop := B_L * v ^ 2 = montgomeryRhs u

theorem onMontgomery_iff (u v : F) :
    OnMontgomery u v ↔ B_L * v ^ 2 = u ^ 3 + A_L * u ^ 2 + u := by
  unfold OnMontgomery montgomeryRhs
  have h : u * (u ^ 2 + A_L * u + 1) = u ^ 3 + A_L * u ^ 2 + u := by grobner
  rw [h]

private theorem montgomery_origin : OnMontgomery 0 0 := by
  unfold OnMontgomery montgomeryRhs
  grobner

private theorem montgomery_quadratic_ne_zero (u : F) : u ^ 2 + A_L * u + 1 ≠ 0 := by
  intro h
  let w := SQRT_M1 * (2 * u + A_L) / B_L
  have hw : w * B_L = SQRT_M1 * (2 * u + A_L) := Field.div_mul_cancel BL_ne_zero
  apply dL_nonsquare w
  have hB : B_L ^ 2 ≠ 0 := fun hz => BL_ne_zero (Field.of_pow_eq_zero _ _ hz)
  apply mul_cancel₀ hB
  have hm : SQRT_M1 ^ 2 = -1 := SQRT_M1_sq
  have hadd := AL_add_two
  have hsub := AL_sub_two
  calc
    B_L ^ 2 * w ^ 2 = (w * B_L) ^ 2 := by grobner
    _ = -(A_L + 2) * (A_L - 2) := by rw [hw]; grobner
    _ = B_L ^ 2 * d_L := by rw [hadd, hsub]; grobner

theorem montgomery_u_add_one_ne_zero {u v : F} (h : OnMontgomery u v) : u + 1 ≠ 0 := by
  intro hz
  have hu : u = -1 := by grobner
  rw [hu] at h
  have hv : B_L * v ^ 2 = d_L * B_L := calc
    _ = A_L - 2 := by unfold OnMontgomery montgomeryRhs at h; grobner
    _ = _ := AL_sub_two
  apply dL_nonsquare v
  apply mul_cancel₀ BL_ne_zero
  grobner

theorem montgomery_v_zero_iff {u v : F} (h : OnMontgomery u v) : v = 0 ↔ u = 0 := by
  unfold OnMontgomery montgomeryRhs at h
  constructor
  · intro hv
    have he : u * (u ^ 2 + A_L * u + 1) = 0 := by rw [hv] at h; grobner
    exact (Field.of_mul_eq_zero he).resolve_right (montgomery_quadratic_ne_zero u)
  · intro hu
    have he : B_L * v ^ 2 = 0 := by simpa only [hu, Semiring.zero_mul] using h
    exact Field.of_pow_eq_zero _ _ ((Field.of_mul_eq_zero he).resolve_left BL_ne_zero)

/-- The homogeneous Edwards coordinates of the Montgomery affine chart. -/
def montgomeryChart (u v : F) : Coords :=
  ⟨u * (u + 1), v * (u - 1), v * (u + 1), u * (u - 1)⟩

private theorem montgomery_chart_identity (u v : F) :
    let P := montgomeryChart u v
    B_L * (-P.x ^ 2 + P.y ^ 2 - P.z ^ 2 - d_L * P.t ^ 2) =
      4 * u * (montgomeryRhs u - B_L * v ^ 2) := by
  dsimp [montgomeryChart]
  have coeff : B_L * ((u + 1) ^ 2 + d_L * (u - 1) ^ 2) =
      -4 * (u ^ 2 + A_L * u + 1) := by
    have hadd := AL_add_two
    have hsub := AL_sub_two
    grobner
  have factor :
      B_L * (-(u * (u + 1)) ^ 2 + (v * (u - 1)) ^ 2 - (v * (u + 1)) ^ 2 -
        d_L * (u * (u - 1)) ^ 2) =
      -u ^ 2 * (B_L * ((u + 1) ^ 2 + d_L * (u - 1) ^ 2)) - 4 * u * (B_L * v ^ 2) := by
    grobner
  rw [factor, coeff, montgomeryRhs]
  grobner

private theorem montgomery_chart_iff {u v : F} (hu : u ≠ 0)
    (hz : (montgomeryChart u v).z ≠ 0) : OnCurve (montgomeryChart u v) ↔ OnMontgomery u v := by
  let P := montgomeryChart u v
  have h := montgomery_chart_identity u v
  change B_L * (-P.x ^ 2 + P.y ^ 2 - P.z ^ 2 - d_L * P.t ^ 2) =
    4 * u * (montgomeryRhs u - B_L * v ^ 2) at h
  change OnCurve P ↔ OnMontgomery u v
  unfold OnCurve Curve OnMontgomery
  constructor
  · intro ⟨_, _, he⟩
    have hz' : 4 * u * (montgomeryRhs u - B_L * v ^ 2) = 0 := by grobner
    have hr := (Field.of_mul_eq_zero hz').resolve_left (mul_ne₀ four_ne_zero hu)
    grobner
  · intro he
    refine ⟨hz, ?_, ?_⟩
    · dsimp [P, montgomeryChart]
      grobner
    · have hz' : B_L * (-P.x ^ 2 + P.y ^ 2 - P.z ^ 2 - d_L * P.t ^ 2) = 0 := by grobner
      have hr := (Field.of_mul_eq_zero hz').resolve_left BL_ne_zero
      grobner

private theorem montgomery_chart_affine_iff {u v x y : F} (hz : (montgomeryChart u v).z ≠ 0)
    (hx : x * v = u) (hy : y * (u + 1) = u - 1) :
    OnCurve (montgomeryChart u v) ↔ AffineCurve x y := by
  let P := montgomeryChart u v
  have hx' : P.x = x * P.z := by dsimp [P, montgomeryChart]; grobner
  have hy' : P.y = y * P.z := by dsimp [P, montgomeryChart]; grobner
  have ht' : P.t = x * y * P.z := by
    dsimp [P, montgomeryChart]
    rw [← hy, ← hx]
    grobner
  change OnCurve P ↔ AffineCurve x y
  unfold OnCurve Curve AffineCurve
  rw [hx', hy', ht']
  constructor
  · intro ⟨_, _, he⟩
    have hz' : P.z ^ 2 ≠ 0 := fun he => hz (Field.of_pow_eq_zero _ _ he)
    have h : P.z ^ 2 * (-x ^ 2 + y ^ 2 - (1 + d_L * x ^ 2 * y ^ 2)) = 0 := by grobner
    have hr := (Field.of_mul_eq_zero h).resolve_left hz'
    grobner
  · intro h
    exact ⟨hz, by grobner, by grobner⟩

/-- Montgomery affine points and the point at infinity. -/
inductive MontgomeryPoint
  | infinity
  | affine (u v : F)
  deriving DecidableEq

def MontgomeryPoint.OnCurve : MontgomeryPoint → Prop
  | .infinity => True
  | .affine u v => OnMontgomery u v

/-- The Montgomery-to-Edwards map, including infinity and the affine origin. -/
def montgomeryToEdwards : MontgomeryPoint → F × F
  | .infinity => (0, 1)
  | .affine u v => if u = 0 then (0, -1) else (u / v, (u - 1) / (u + 1))

/-- The Edwards-to-Montgomery map, including the two points with zero abscissa. -/
def edwardsToMontgomery (x y : F) : MontgomeryPoint :=
  if x = 0 then
    if y = 1 then .infinity else .affine 0 0
  else
    let u := (1 + y) / (1 - y)
    .affine u (u / x)

private theorem edwards_zero_x {y : F} (h : AffineCurve 0 y) : y = 1 ∨ y = -1 := by
  unfold AffineCurve at h
  have hs : y ^ 2 = 1 := by
    simpa only [show (0 : F) ^ 2 = 0 by decide, AddCommGroup.neg_zero,
      AddCommMonoid.zero_add, Semiring.mul_zero, Semiring.zero_mul, AddCommMonoid.add_zero] using h
  exact square_eq (y := (1 : F)) (hs.trans (by decide))

private theorem edwards_y_ne_pm_one {x y : F} (h : AffineCurve x y) (hx : x ≠ 0) :
    y ≠ 1 ∧ y ≠ -1 := by
  have hn : y ^ 2 ≠ 1 := by
    intro hs
    unfold AffineCurve at h
    have he : x ^ 2 * (d_L + 1) = 0 := by grobner
    exact hx (Field.of_pow_eq_zero _ _ ((Field.of_mul_eq_zero he).resolve_right dL_add_one))
  exact ⟨fun he => hn (he ▸ (by decide : (1 : F) ^ 2 = 1)),
    fun he => hn (he ▸ (by decide : (-1 : F) ^ 2 = 1))⟩

private theorem edwards_one_sub_ne_zero {x y : F} (h : AffineCurve x y) (hx : x ≠ 0) :
    1 - y ≠ 0 :=
  fun he => (edwards_y_ne_pm_one h hx).1 (by grobner)

private theorem edwards_u_ne_zero {x y : F} (h : AffineCurve x y) (hx : x ≠ 0) :
    (1 + y) / (1 - y) ≠ 0 := by
  have hu := Field.div_mul_cancel (x := 1 + y) (edwards_one_sub_ne_zero h hx)
  intro hz
  rw [hz] at hu
  exact (edwards_y_ne_pm_one h hx).2 (by grobner)

theorem montgomeryToEdwards_onCurve {P : MontgomeryPoint} (h : P.OnCurve) :
    AffineCurve (montgomeryToEdwards P).1 (montgomeryToEdwards P).2 := by
  cases P with
  | infinity => unfold montgomeryToEdwards AffineCurve; grobner
  | affine u v =>
    change OnMontgomery u v at h
    simp only [montgomeryToEdwards]
    by_cases hu : u = 0
    · rw [ite_eq_left hu]
      unfold AffineCurve
      grobner
    · have hv : v ≠ 0 := fun he => hu ((montgomery_v_zero_iff h).mp he)
      have hu' := montgomery_u_add_one_ne_zero h
      have hz : (montgomeryChart u v).z ≠ 0 := mul_ne₀ hv hu'
      rw [ite_eq_right hu]
      exact (montgomery_chart_affine_iff hz (Field.div_mul_cancel hv) (Field.div_mul_cancel hu')).mp
        ((montgomery_chart_iff hu hz).mpr h)

theorem edwardsToMontgomery_onCurve {x y : F} (h : AffineCurve x y) :
    (edwardsToMontgomery x y).OnCurve := by
  unfold edwardsToMontgomery
  by_cases hx : x = 0
  · rw [ite_eq_left hx]
    split
    · trivial
    · exact montgomery_origin
  · rw [ite_eq_right hx]
    let u := (1 + y) / (1 - y)
    let v := u / x
    change OnMontgomery u v
    have hu := edwards_u_ne_zero h hx
    have hy : u * (1 - y) = 1 + y := Field.div_mul_cancel (edwards_one_sub_ne_zero h hx)
    have hv : v * x = u := Field.div_mul_cancel hx
    have hv' : v ≠ 0 := fun he => hu (by simpa only [he, Semiring.zero_mul] using hv.symm)
    have hu' := montgomery_fraction_u_add_one hy
    have hz : (montgomeryChart u v).z ≠ 0 := mul_ne₀ hv' hu'
    have hx' : x * v = u := (CommSemiring.mul_comm x v).trans hv
    have hy' := (montgomery_fraction_relation u y).mp hy
    exact (montgomery_chart_iff hu hz).mp ((montgomery_chart_affine_iff hz hx' hy').mpr h)

theorem edwardsToMontgomery_montgomeryToEdwards {P : MontgomeryPoint} (h : P.OnCurve) :
    edwardsToMontgomery (montgomeryToEdwards P).1 (montgomeryToEdwards P).2 = P := by
  cases P with
  | infinity => rfl
  | affine u v =>
    change OnMontgomery u v at h
    by_cases hu : u = 0
    · have hv := (montgomery_v_zero_iff h).mpr hu
      subst u
      subst v
      rfl
    · have hv : v ≠ 0 := fun he => hu ((montgomery_v_zero_iff h).mp he)
      have hu' := montgomery_u_add_one_ne_zero h
      let x := u / v
      let y := (u - 1) / (u + 1)
      have hx : x * v = u := Field.div_mul_cancel hv
      have hy : y * (u + 1) = u - 1 := Field.div_mul_cancel hu'
      have hx' : x ≠ 0 := fun he => hu (by simpa only [he, Semiring.zero_mul] using hx.symm)
      have hy' := montgomery_fraction_one_sub_y hy
      have hrecU : u = (1 + y) / (1 - y) := mont_eq_div hy'
        ((montgomery_fraction_relation u y).mpr hy)
      have hrecV : v = u / x := mont_eq_div hx' ((CommSemiring.mul_comm v x).trans hx)
      change edwardsToMontgomery (if u = 0 then (0, -1) else (x, y)).1
        (if u = 0 then (0, -1) else (x, y)).2 = .affine u v
      rw [ite_eq_right hu]
      change edwardsToMontgomery x y = _
      unfold edwardsToMontgomery
      rw [ite_eq_right hx']
      dsimp only
      rw [← hrecU, ← hrecV]

theorem montgomeryToEdwards_edwardsToMontgomery {x y : F} (h : AffineCurve x y) :
    montgomeryToEdwards (edwardsToMontgomery x y) = (x, y) := by
  by_cases hx : x = 0
  · subst x
    rcases edwards_zero_x h with rfl | rfl
    · rfl
    · rfl
  · let u := (1 + y) / (1 - y)
    let v := u / x
    have hu := edwards_u_ne_zero h hx
    have hm := edwardsToMontgomery_onCurve h
    unfold edwardsToMontgomery at hm ⊢
    rw [ite_eq_right hx] at hm ⊢
    change OnMontgomery u v at hm
    change montgomeryToEdwards (.affine u v) = (x, y)
    simp only [montgomeryToEdwards]
    rw [ite_eq_right hu]
    have hv : v ≠ 0 := fun he => hu ((montgomery_v_zero_iff hm).mp he)
    have hy : u * (1 - y) = 1 + y :=
      Field.div_mul_cancel (edwards_one_sub_ne_zero h hx)
    have hdiv : v * x = u := Field.div_mul_cancel hx
    have hrecX : x = u / v := mont_eq_div hv ((CommSemiring.mul_comm x v).trans hdiv)
    have hrecY : y = (u - 1) / (u + 1) :=
      mont_eq_div (montgomery_u_add_one_ne_zero hm) ((montgomery_fraction_relation u y).mp hy)
    exact Prod.ext hrecX.symm hrecY.symm

end Montgomery


section Elligator

set_option maxRecDepth 2048

open Lean.Grind
open ECPP (mul_ne₀)

def elligatorDenominator (r : F) : F := 1 + 2 * r ^ 2

theorem elligator_denominator_ne_zero (r : F) : elligatorDenominator r ≠ 0 := by
  intro hz
  unfold elligatorDenominator at hz
  exact neg_half_nonsquare r (mont_eq_div two_ne_zero (by grobner))

private def elligatorU1 (r : F) : F := -A_L / elligatorDenominator r

private theorem elligator_u1_mul (r : F) :
    elligatorU1 r * elligatorDenominator r = -A_L :=
  Field.div_mul_cancel (elligator_denominator_ne_zero r)

private theorem elligator_u1_ne_zero (r : F) : elligatorU1 r ≠ 0 := by
  intro h
  have hm : (0 : F) = -A_L := by
    simpa only [h, Semiring.zero_mul] using elligator_u1_mul r
  exact AL_ne_zero (by rw [← AddCommGroup.neg_neg A_L, ← hm, AddCommGroup.neg_zero])

private theorem elligator_u2_eq (r : F) :
    -elligatorU1 r - A_L = 2 * r ^ 2 * elligatorU1 r := by
  have factor (a u q : F) (h : u * (1 + q) = -a) : -u - a = q * u := by grobner
  exact factor A_L (elligatorU1 r) (2 * r ^ 2) (elligator_u1_mul r)

private theorem montgomery_quadratic_symm (u : F) :
    (-u - A_L) ^ 2 + A_L * (-u - A_L) + 1 = u ^ 2 + A_L * u + 1 := by
  grobner

private theorem elligator_rhs_u2 (r : F) :
    montgomeryRhs (-elligatorU1 r - A_L) =
      2 * r ^ 2 * montgomeryRhs (elligatorU1 r) := by
  unfold montgomeryRhs
  rw [montgomery_quadratic_symm, elligator_u2_eq, Semiring.mul_assoc]

/-- The paired Elligator-2 candidates with their prescribed ordinate signs. -/
def elligatorMontgomery (r : F) : F × F :=
  let u := elligatorU1 r
  let root := sqrt_ratio_i (montgomeryRhs u) B_L
  if root.1 then (u, root.2)
  else (-u - A_L, -ct_abs (root.2 * r * SQRT_2_DIV_I))

theorem elligator_montgomery_onCurve (r : F) :
    OnMontgomery (elligatorMontgomery r).1 (elligatorMontgomery r).2 := by
  let u := elligatorU1 r
  let root := sqrt_ratio_i (montgomeryRhs u) B_L
  have hs := (sqrt_ratio_i_spec (u := montgomeryRhs u) BL_ne_zero).2.1
  change B_L * root.2 ^ 2 = (if root.1 then montgomeryRhs u else SQRT_M1 * montgomeryRhs u) at hs
  change OnMontgomery
    (if root.1 then (u, root.2) else (-u - A_L, -ct_abs (root.2 * r * SQRT_2_DIV_I))).1
    (if root.1 then (u, root.2) else (-u - A_L, -ct_abs (root.2 * r * SQRT_2_DIV_I))).2
  by_cases hb : root.1 = true
  · rw [ite_eq_left hb] at hs ⊢
    simpa only [OnMontgomery] using hs
  · rw [ite_eq_right hb] at hs ⊢
    change B_L * (-ct_abs (root.2 * r * SQRT_2_DIV_I)) ^ 2 = montgomeryRhs (-elligatorU1 r - A_L)
    have hneg (w : F) : (-w) ^ 2 = w ^ 2 := by
      clear hs hb
      grobner
    have hsquare (b x r c : F) :
        b * (x * r * c) ^ 2 = (r ^ 2 * c ^ 2) * (b * x ^ 2) := by
      clear hs hb
      grobner
    rw [hneg, ct_abs_sq, elligator_rhs_u2]
    calc
      _ = (r ^ 2 * SQRT_2_DIV_I ^ 2) * (B_L * root.2 ^ 2) := hsquare B_L root.2 r SQRT_2_DIV_I
      _ = (r ^ 2 * SQRT_2_DIV_I ^ 2) * (SQRT_M1 * montgomeryRhs u) := by rw [hs]
      _ = (r ^ 2 * (SQRT_2_DIV_I ^ 2 * SQRT_M1)) * montgomeryRhs u := by
        simp only [Semiring.mul_assoc]
      _ = _ := by rw [SQRT_2_DIV_I_sq, CommSemiring.mul_comm (r ^ 2) 2]

private theorem elligator_zero_second_candidate :
    (sqrt_ratio_i (montgomeryRhs (elligatorU1 0)) B_L).1 ≠ true := by
  intro h
  obtain ⟨w, hw⟩ := (sqrt_ratio_i_spec (u := montgomeryRhs (elligatorU1 0)) BL_ne_zero).1.mp h
  have hu : elligatorU1 0 = -A_L := by
    simpa only [show elligatorDenominator 0 = 1 by decide, Semiring.mul_one] using elligator_u1_mul 0
  have hg : montgomeryRhs (elligatorU1 0) = -A_L := calc
    _ = montgomeryRhs (-(0 : F) - A_L) := by
      rw [hu, AddCommGroup.neg_zero, AddCommGroup.sub_eq_add_neg, AddCommMonoid.zero_add]
    _ = -A_L := by
      unfold montgomeryRhs
      rw [montgomery_quadratic_symm]
      simp only [AddCommGroup.neg_zero, AddCommGroup.sub_eq_add_neg, show (0 : F) ^ 2 = 0 by decide,
        Semiring.mul_zero, AddCommMonoid.zero_add, Semiring.mul_one]
  rw [hg, montgomery_negative_ratio] at hw
  exact montgomery_ratio_nonsquare w hw

private theorem elligator_candidate_u_zero_iff (r v w : F) (first : Bool)
    (hfirst : first = true → r ≠ 0) :
    (if first then (elligatorU1 r, v) else (-elligatorU1 r - A_L, w)).1 = 0 ↔ r = 0 := by
  cases first
  · change -elligatorU1 r - A_L = 0 ↔ r = 0
    rw [elligator_u2_eq]
    constructor
    · intro h
      have hr := (Field.of_mul_eq_zero h).resolve_right (elligator_u1_ne_zero r)
      exact Field.of_pow_eq_zero _ _ ((Field.of_mul_eq_zero hr).resolve_left two_ne_zero)
    · intro hr
      have hs : r ^ 2 = 0 := (congrArg (· ^ 2) hr).trans (by decide)
      rw [hs, Semiring.mul_zero, Semiring.zero_mul]
  · exact ⟨fun hu => False.elim (elligator_u1_ne_zero r hu),
      fun hr => False.elim (hfirst rfl hr)⟩

theorem elligator_u_zero_iff (r : F) : (elligatorMontgomery r).1 = 0 ↔ r = 0 := by
  let root := sqrt_ratio_i (montgomeryRhs (elligatorU1 r)) B_L
  let isSquare (t : F) := (sqrt_ratio_i (montgomeryRhs (elligatorU1 t)) B_L).1
  have hfirst (hb : isSquare r = true) (hr : r = 0) : False :=
    elligator_zero_second_candidate ((congrArg isSquare hr).symm.trans hb)
  exact elligator_candidate_u_zero_iff r root.2 (-ct_abs (root.2 * r * SQRT_2_DIV_I)) root.1 hfirst

theorem elligator_v_zero_iff (r : F) : (elligatorMontgomery r).2 = 0 ↔ r = 0 :=
  (montgomery_v_zero_iff (elligator_montgomery_onCurve r)).trans (elligator_u_zero_iff r)

theorem elligator_u_add_one_ne_zero (r : F) : (elligatorMontgomery r).1 + 1 ≠ 0 :=
  montgomery_u_add_one_ne_zero (elligator_montgomery_onCurve r)

/-- Elligator-2 with the order-two point for the zero representative. -/
def map_to_curve_elligator2 (r : F) : Coords :=
  if r = 0 then affine 0 (-1)
  else montgomeryChart (elligatorMontgomery r).1 (elligatorMontgomery r).2

theorem map_to_curve_elligator2_zero : map_to_curve_elligator2 0 = affine 0 (-1) := rfl

theorem map_to_curve_elligator2_onCurve (r : F) : OnCurve (map_to_curve_elligator2 r) := by
  unfold map_to_curve_elligator2
  split
  · apply affine_onCurve
    unfold AffineCurve
    decide +kernel
  · rename_i hr
    have hu := fun hz => hr ((elligator_u_zero_iff r).mp hz)
    have hv := fun hz => hr ((elligator_v_zero_iff r).mp hz)
    exact (montgomery_chart_iff hu (mul_ne₀ hv (elligator_u_add_one_ne_zero r))).mpr
      (elligator_montgomery_onCurve r)

end Elligator

section Codec

set_option exponentiation.threshold 512

/-! ## Canonical point encoding -/

/-- Interpret bytes in little-endian order. -/
private def leBytesList : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesList bs

private def leBytes {n : Nat} (b : Vector UInt8 n) : Nat := leBytesList b.toList

private def writeBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: writeBytes n (x / 256)

private theorem writeBytes_length (n x : Nat) : (writeBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [writeBytes, ih]

private def toLEBytes (n x : Nat) : Vector UInt8 n :=
  ⟨(writeBytes n x).toArray, by simp [writeBytes_length]⟩

private theorem leBytes_toLEBytes {n x : Nat} (hx : x < 256 ^ n) :
    leBytes (toLEBytes n x) = x := by
  simp only [leBytes, toLEBytes, Vector.toList_mk]
  induction n generalizing x with
  | zero => exact (Nat.lt_one_iff.mp hx).symm
  | succ n ih =>
    have hdiv : x / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [Nat.pow_succ] using hx)
    simp only [writeBytes, leBytesList, UInt8.toNat_ofNat', ih hdiv, Nat.mod_add_div]

private theorem toLEBytes_leBytes {n : Nat} (b : Vector UInt8 n) : toLEBytes n (leBytes b) = b := by
  have h (bs : List UInt8) : writeBytes bs.length (leBytesList bs) = bs := by
    induction bs with
    | nil => rfl
    | cons x xs ih =>
      have hd : x.toNat < 256 := x.toNat_lt_size
      simp only [List.length_cons, writeBytes, leBytesList,
        Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hd,
        Nat.zero_add, ih]
      congr 1
      apply UInt8.toNat_inj.mp
      simp
  apply Vector.toList_inj.mp
  simp only [toLEBytes, leBytes, Vector.toList_mk]
  simpa only [Vector.length_toList] using h b.toList

private theorem leBytes_bound {k : Nat} (bs : Vector UInt8 k) : leBytes bs < 256^k := by
  have h (xs : List UInt8) : leBytesList xs < 256^xs.length := by
    induction xs with
    | nil => decide
    | cons a xs ih =>
      simp only [leBytesList, List.length_cons, Nat.pow_succ]
      have ha : a.toNat < 256 := a.toNat_lt_size
      rw [Nat.mul_comm _ 256]
      omega
  simpa only [leBytes, Vector.length_toList] using h bs.toList

private theorem n_lt_y_limit : n < 2^414 := by decide

/-- The low 415 bits contain the encoded field representative. -/
def encodedY (bs : Vector UInt8 52) : Nat := leBytes bs % 2^415

/-- The high bit is the sign of the affine x coordinate. -/
def encodedSign (bs : Vector UInt8 52) : Bool := decide (2^415 ≤ leBytes bs)

private def pack (y : Nat) (sign : Bool) : Vector UInt8 52 :=
  toLEBytes 52 (y + if sign then 2^415 else 0)

private theorem pack_parts {y : Nat} (hy : y < 2^415) (sign : Bool) :
    encodedY (pack y sign) = y ∧ encodedSign (pack y sign) = sign := by
  have he : y + (if sign then 2^415 else 0) < 256^52 := by cases sign <;> simp <;> omega
  simp only [encodedY, encodedSign, pack, leBytes_toLEBytes he]
  cases sign <;> simp <;> omega

private theorem pack_encoded (bs : Vector UInt8 52) :
    pack (encodedY bs) (encodedSign bs) = bs := by
  unfold pack encodedY encodedSign
  have h := leBytes_bound bs
  have he : leBytes bs % 2^415 + (if decide (2^415 ≤ leBytes bs) then 2^415 else 0) =
      leBytes bs := by
    split
    · rename_i he
      have he := _root_.of_decide_eq_true he
      omega
    · rename_i he
      have he : ¬ 2^415 ≤ leBytes bs := fun h => he (decide_eq_true h)
      omega
  rw [he, toLEBytes_leBytes]

/-- The canonical 52-byte encoding of an extended point with nonzero z. -/
def compress (P : Coords) : Vector UInt8 52 :=
  pack (P.y / P.z).val (isNeg (P.x / P.z))

private theorem compress_chart {P : Coords} {z x y : F} (hz : z ≠ 0)
    (hc : P = scale z (affine x y)) :
    compress P = pack y.val (isNeg x) := by
  rw [hc]
  have hi := Field.mul_inv_cancel hz
  have h (a : F) : (z*a) / z = a := by
    change z*a*z⁻¹ = a
    grobner
  change pack ((z*y) / (z*1)).val (isNeg ((z*x) / (z*1))) = _
  rw [Semiring.mul_one, h, h]

theorem compress_projEq_congr {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : ProjEq P Q) : compress P = compress Q := by
  have hi := Field.mul_inv_cancel hp.1
  have hj := Field.mul_inv_cancel hq.1
  obtain ⟨hx, hy⟩ := h
  have ex : P.x / P.z = Q.x / Q.z := by
    change P.x * P.z⁻¹ = Q.x * Q.z⁻¹
    grobner
  have ey : P.y / P.z = Q.y / Q.z := by
    change P.y * P.z⁻¹ = Q.y * Q.z⁻¹
    grobner
  rw [compress, compress, ex, ey]

private def recoverX (y : F) := sqrt_ratio_i (y^2-1) (1+d_L*y^2)

private def withSign (x : F) (sign : Bool) : F := if sign then -x else x

/-- Decode a canonical field representative and the sign of the recovered x coordinate. -/
def decompress (bs : Vector UInt8 52) : Option Coords :=
  let raw := encodedY bs
  let y := residueN raw
  let root := recoverX y
  let sign := encodedSign bs
  if raw < n ∧ root.1 = true ∧ (sign = false ∨ root.2 ≠ 0) then
    some (affine (withSign root.2 sign) y)
  else none

theorem decompress_reject_y {bs : Vector UInt8 52} (h : n ≤ encodedY bs) :
    decompress bs = none := by
  simp [decompress, Nat.not_lt_of_ge h]

theorem decompress_reject_bit414 {bs : Vector UInt8 52} (h : (encodedY bs).testBit 414 = true) :
    decompress bs = none :=
  decompress_reject_y (Nat.le_trans (Nat.le_of_lt n_lt_y_limit) (Nat.ge_two_pow_of_testBit h))

theorem decompress_reject_nonsquare {bs : Vector UInt8 52}
    (h : ¬ ∃ x : F, x^2 = ((residueN (encodedY bs))^2-1) /
      (1+d_L*(residueN (encodedY bs))^2)) :
    decompress bs = none := by
  have hroot : ¬ (recoverX (residueN (encodedY bs))).1 = true :=
    fun e => h ((sqrt_ratio_i_spec (affine_denominator _)).1.mp e)
  simp [decompress, hroot]

theorem decompress_reject_negative_zero {bs : Vector UInt8 52}
    (hs : encodedSign bs = true) (hy : (residueN (encodedY bs))^2 = 1) :
    decompress bs = none := by
  have hr : recoverX (residueN (encodedY bs)) = (true, 0) := by
    unfold recoverX
    rw [hy, AddCommGroup.sub_self]
    exact sqrt_ratio_i_zero_num (by simpa only [hy] using affine_denominator (residueN (encodedY bs)))
  simp [decompress, hs, hr]

private theorem affine_square_relation (x y : F) :
    AffineCurve x y ↔ (1 + d_L * y ^ 2) * x ^ 2 = y ^ 2 - 1 := by
  unfold AffineCurve
  constructor <;> intro h <;> grobner

private theorem recover_curve {y : F} (h : (recoverX y).1 = true) :
    AffineCurve (recoverX y).2 y := by
  have e := sqrt_ratio_i_relation (u := y^2-1) (affine_denominator y)
  change (1+d_L*y^2)*(recoverX y).2^2 =
    (if (recoverX y).1 then y^2-1 else SQRT_M1*(y^2-1)) at e
  simp only [h, ite_true] at e
  exact (affine_square_relation _ _).mpr e

private theorem recover_accepts {x y : F} (h : AffineCurve x y) : (recoverX y).1 = true := by
  apply (sqrt_ratio_i_spec (affine_denominator y)).1.mpr
  refine ⟨x, mont_eq_div (affine_denominator y) ?_⟩
  rw [CommSemiring.mul_comm]
  exact (affine_square_relation x y).mp h

private theorem withSign_curve {x y : F} (h : AffineCurve x y) (sign : Bool) :
    AffineCurve (withSign x sign) y := by
  cases sign
  · exact h
  · change AffineCurve (-x) y
    unfold AffineCurve at *
    grobner

private theorem withSign_parity {x : F} (he : isNeg x = false) (sign : Bool)
    (hs : sign = false ∨ x ≠ 0) : isNeg (withSign x sign) = sign := by
  cases sign
  · exact he
  · have hx : x ≠ 0 := hs.resolve_left (by decide)
    have hn := opposite_parityN hx
    have h := isNeg_false.mp he
    change ((-x).val % 2 == 1) = true
    exact beq_iff_eq.mpr (by omega)

private theorem x_square_unique {x u y : F} (hx : AffineCurve x y) (hu : AffineCurve u y) :
    x^2 = u^2 :=
  (cancel_factor (affine_denominator y)).mp
    (((affine_square_relation x y).mp hx).trans ((affine_square_relation u y).mp hu).symm)

private theorem unique_x {x u y : F} (hx : AffineCurve x y) (hu : AffineCurve u y)
    (hs : isNeg x = isNeg u) : x = u := by
  rcases ECPP.square_eq (x_square_unique hx hu) with e | e
  · exact e
  by_cases hz : u = 0
  · rw [e, hz]
    decide
  · have hn := opposite_parityN hz
    unfold isNeg at hs
    rw [e] at hs
    cases h : u.val % 2 == 1
    · have h₁ := beq_eq_false_iff_ne.mp h
      have h₂ := beq_eq_false_iff_ne.mp (hs.trans h)
      omega
    · have h₁ := beq_iff_eq.mp h
      have h₂ := beq_iff_eq.mp (hs.trans h)
      omega

theorem decompress_onCurve {bs : Vector UInt8 52} {P : Coords}
    (h : decompress bs = some P) : OnCurve P := by
  simp only [decompress] at h
  split at h
  · rename_i valid
    cases h
    exact affine_onCurve (withSign_curve (recover_curve valid.2.1) _)
  · contradiction

private theorem residueN_val (y : F) : residueN y.val = y :=
  Fin.ext (Nat.mod_eq_of_lt y.isLt)

private theorem decompress_affine {x y : F} (h : AffineCurve x y) :
    decompress (pack y.val (isNeg x)) = some (affine x y) := by
  have hy : y.val < 2^415 := Nat.lt_trans y.isLt (by decide)
  obtain ⟨hybits, hsign⟩ := pack_parts hy (isNeg x)
  have hr := recover_accepts h
  have hx := recover_curve hr
  have he : isNeg (recoverX y).2 = false := isNeg_false.mpr
    (sqrt_ratio_i_even (y^2-1) (1+d_L*y^2))
  have hn : isNeg x = false ∨ (recoverX y).2 ≠ 0 := by
    by_cases hz : (recoverX y).2 = 0
    · left
      have eq := x_square_unique h hx
      rw [hz, show (0 : F)^2 = 0 by decide] at eq
      have := Field.of_pow_eq_zero x 2 eq
      subst x
      rfl
    · exact Or.inr hz
  have hroot := unique_x (withSign_curve hx (isNeg x)) h (withSign_parity he (isNeg x) hn)
  simp only [decompress, hybits, hsign, residueN_val, y.isLt, hr, hn, and_self, ite_true, hroot]

theorem decompress_compress_roundtrip {P : Coords} (hp : OnCurve P) :
    ∃ Q, decompress (compress P) = some Q ∧ ProjEq Q P := by
  obtain ⟨x,y,hxy,hc⟩ := chart hp
  refine ⟨affine x y, ?_, ?_⟩
  · rw [compress_chart hp.1 hc]
    exact decompress_affine hxy
  · conv => rhs; rw [hc]
    unfold ProjEq scale affine
    dsimp only
    constructor <;> grobner

theorem compress_decompress {bs : Vector UInt8 52} {P : Coords}
    (h : decompress bs = some P) : compress P = bs := by
  simp only [decompress] at h
  split at h
  · rename_i valid
    cases h
    let y := residueN (encodedY bs)
    let x := (recoverX y).2
    let sign := encodedSign bs
    have he : isNeg x = false := isNeg_false.mpr
      (sqrt_ratio_i_even (y^2-1) (1+d_L*y^2))
    have hchart : affine (withSign x sign) y = scale 1 (affine (withSign x sign) y) := by
      simp only [scale, affine, Semiring.one_mul]
    rw [compress_chart (by decide : (1 : F) ≠ 0) hchart, withSign_parity he sign valid.2.2]
    change pack (encodedY bs % n) sign = bs
    rw [Nat.mod_eq_of_lt valid.1, pack_encoded]
  · contradiction

theorem canonical_iff (bs : Vector UInt8 52) :
    (∃ P, decompress bs = some P) ↔ ∃ P, OnCurve P ∧ compress P = bs := by
  constructor
  · rintro ⟨P,h⟩
    exact ⟨P, decompress_onCurve h, compress_decompress h⟩
  · rintro ⟨P,hp,rfl⟩
    obtain ⟨Q,h,_⟩ := decompress_compress_roundtrip hp
    exact ⟨Q,h⟩

end Codec

end Solidus416Math.Liquidus416
