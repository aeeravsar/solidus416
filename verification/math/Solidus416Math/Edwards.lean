import Solidus416Math.PrimeP
import Lean.Elab.Tactic

namespace Solidus416Math.Edwards

open PrimeP Lean.Grind

set_option exponentiation.threshold 512

structure Coords where
  x : Fin p
  y : Fin p
  z : Fin p


def Curve (T : Coords) :=
  T.z^2 * (T.x^2 + T.y^2) = T.z^4 + d * T.x^2 * T.y^2

def OnCurve (P : Coords) : Prop := P.z ≠ 0 ∧ Curve P

def ProjEq (T U : Coords) := T.x*U.z = U.x*T.z ∧ T.y*U.z = U.y*T.z

def identity : Coords := ⟨0, 1, 1⟩

/-- The certified Solidus416 Edwards generator. -/
def basepoint : Coords :=
  ⟨61314754570423155789937889247955672266443433252959685418472100882523040681155824645141038178307110699797621976173209651024457,
   137754622708935416685578220148198658781890986272605774995697118220113844668173412502733496804441273190228615782550432669368366,
   1⟩

theorem identity_onCurve : OnCurve identity := by
  unfold OnCurve Curve
  decide

theorem basepoint_onCurve : OnCurve basepoint := by
  unfold OnCurve Curve
  decide +kernel

def neg (P : Coords) : Coords := ⟨-P.x, P.y, P.z⟩

theorem neg_onCurve {P : Coords} (hp : OnCurve P) : OnCurve (neg P) := by
  refine ⟨hp.1, ?_⟩
  have h := hp.2
  unfold Curve neg at *
  dsimp only
  grobner

def scale (s : Fin p) (T : Coords) : Coords := ⟨s*T.x, s*T.y, s*T.z⟩

theorem scale_curve {T : Coords} (h : Curve T) (s : Fin p) : Curve (scale s T) := by
  unfold Curve scale at *
  dsimp only
  have he := congrArg (s^4 * ·) h
  grobner

theorem cross_scale (s t : Fin p) (T : Coords) : ProjEq (scale s T) (scale t T) := by
  simp only [ProjEq, scale]
  constructor <;> grobner

def affine (x y : Fin p) : Coords := ⟨x, y, 1⟩
def AffineCurve (x y : Fin p) := x^2 + y^2 = 1 + d*x^2*y^2

theorem chart {P : Coords} (h : OnCurve P) :
    ∃ x y, AffineCurve x y ∧ P = scale (P.z) (affine x y) := by
  obtain ⟨hn, he⟩ := h
  let z := P.z
  let iz := z ^ (p-2)
  have hinv : z*iz = 1 := inv_mul hn
  refine ⟨P.x * iz, P.y * iz, ?_, ?_⟩
  · have he' := scale_curve he iz
    change (iz*z)^2 * ((iz*P.x)^2 + (iz*P.y)^2) =
      (iz*z)^4 + d*(iz*P.x)^2*(iz*P.y)^2 at he'
    rw [CommSemiring.mul_comm iz z, hinv] at he'
    unfold AffineCurve
    grobner
  · have recover (a : Fin p) : z*(a*iz) = a := by
      rw [CommSemiring.mul_comm a, ← Semiring.mul_assoc, hinv, Semiring.one_mul]
    change Coords.mk _ _ _ = ⟨z*(P.x*iz), z*(P.y*iz), z*1⟩
    rw [recover, recover, Semiring.mul_one]


theorem affine_onCurve {x y : F} (h : AffineCurve x y) : OnCurve (affine x y) := by
  refine ⟨by change (1 : F) ≠ 0; decide, ?_⟩
  unfold Curve affine
  unfold AffineCurve at h
  grobner

/-- In the affine chart the two denominators are 1 ± dxyuv. -/
def sumCoords (x y u v : Fin p) : Coords :=
  let k := d*x*y*u*v
  ⟨(1-k)*(x*v+y*u), (1+k)*(y*v-x*u), (1-k)*(1+k)⟩

/-- The addition identity factors into two copies of 1 − (dxyuv)²
after substitution of the two input curve equations. -/
private theorem sum_curve {x y u v : Fin p} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    Curve (sumCoords x y u v) := by
  let k := d*x*y*u*v
  let s := x*v+y*u
  let t := y*v-x*u
  let f := 1-k
  let g := 1+k
  have factor :
      f^2*s^2 + g^2*t^2 - d*s^2*t^2 =
      ((x^2+y^2)-d*x^2*y^2*(u^2+v^2))*((u^2+v^2)-d*u^2*v^2*(x^2+y^2)) := by
    dsimp [f, g, s, t, k]
    grobner
  have residual : f^2*s^2 + g^2*t^2 - d*s^2*t^2 = (f*g)^2 := by
    rw [factor, hp, hq]
    dsimp [f, g, k]
    grobner
  change (f*g)^2 * ((f*s)^2+(g*t)^2) = (f*g)^4 + d*(f*s)^2*(g*t)^2
  have eq := congrArg ((f*g)^2 * ·) residual
  grobner

theorem no_scaled_square (y u : Fin p) : 1 - d*y^2*u^2 ≠ 0 := by
  intro h
  apply nonsquare (d*y*u)
  have he := congrArg (d * ·) h
  grobner

/-- If either denominator vanished, cu² and cv² would have the same sum
and product as x² and y², with c = dx²y². Consequently one would equal
x², forcing d to be a square. -/
theorem denominator {x y u v : Fin p} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    (d*x*y*u*v)^2 ≠ 1 := by
  intro bad
  unfold AffineCurve at hp hq
  let c := d*x^2*y^2
  have hc : c*(u^2+v^2) = x^2+y^2 := by
    rw [hq, hp]
    dsimp [c]
    grobner
  have hprod : c^2*u^2*v^2 = x^2*y^2 := by
    have he := congrArg (x^2*y^2 * ·) bad
    dsimp [c]
    grobner
  have factor : (x^2 - c*u^2)*(x^2 - c*v^2) = 0 := by
    have he := congrArg (x^2 * ·) hc
    grobner
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, Semiring.mul_zero] at bad
    simp only [Semiring.zero_mul, Semiring.pow_two] at bad
    exact (by decide : (0 : Fin p) ≠ 1) bad
  have rule (w : Fin p) (he : x^2 - c*w^2 = 0) : False := by
    have neq := mul_ne (mul_ne hx hx) (no_scaled_square y w)
    apply neq
    dsimp [c] at he
    grobner
  rcases zero_product factor with hu | hv
  · exact rule _ hu
  · exact rule _ hv

theorem addition_denominators_ne_zero {x y u v : F}
    (hp : AffineCurve x y) (hq : AffineCurve u v) :
    1 + d*x*y*u*v ≠ 0 ∧ 1 - d*x*y*u*v ≠ 0 := by
  have h := denominator hp hq
  constructor <;> intro hz <;> apply h <;> grobner

private theorem sum_nonzero {x y u v : Fin p} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    (sumCoords x y u v).z ≠ 0 := by
  have h := denominator hp hq
  change (1 - d*x*y*u*v)*(1 + d*x*y*u*v) ≠ 0
  intro hz
  apply h
  grobner

private theorem sum_self {x y : Fin p} (hp : AffineCurve x y) :
    let e := x^2+y^2
    let j := e-2
    Coords.mk (((x+y)^2-e)*j) (e*(x^2-y^2)) (e*j) = scale (-1) (sumCoords x y x y) := by
  dsimp [sumCoords, scale]
  unfold AffineCurve at hp
  congr 1 <;> grobner

/-- The Edwards addition formulas evaluated on field residues. -/
def add (P Q : Coords) : Coords :=
  let a := Coords.z P * Coords.z Q
  let e := d * Coords.x P * Coords.y P * Coords.x Q * Coords.y Q
  let f := a^2 - e
  let g := a^2 + e
  Coords.mk (a*f*(Coords.x P*Coords.y Q + Coords.y P*Coords.x Q))
    (a*g*(Coords.y P*Coords.y Q - Coords.x P*Coords.x Q)) (f*g)

theorem add_scaled {P Q : Coords} {z w x y u v : F}
    (hP : P = scale z (affine x y)) (hQ : Q = scale w (affine u v)) :
    add P Q = scale ((z*w)^4) (sumCoords x y u v) := by
  rw [hP, hQ]
  simp only [add, scale, affine, sumCoords, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

def double (P : Coords) : Coords :=
  let b := (Coords.x P + Coords.y P)^2
  let c := (Coords.x P)^2
  let d := (Coords.y P)^2
  let e := c + d
  let j := e - (Coords.z P)^2 * 2
  Coords.mk ((b-e)*j) (e*(c-d)) (e*j)


theorem double_scaled {P : Coords} {z x y : F} (h : AffineCurve x y)
    (hP : P = scale z (affine x y)) :
    double P = scale (-(z^4)) (sumCoords x y x y) := by
  rw [hP]
  have hs := congrArg (scale (z^4)) (sum_self h)
  refine Eq.trans ?_ (hs.trans ?_)
  · simp only [double, scale, affine, Coords.mk.injEq]
    exact ⟨by grobner, by grobner, by grobner⟩
  · simp only [scale, Coords.mk.injEq]
    exact ⟨by grobner, by grobner, by grobner⟩

theorem pow4_ne {z : Fin p} (hz : z ≠ 0) : z^4 ≠ 0 := by
  have h := mul_ne (mul_ne hz hz) (mul_ne hz hz)
  intro eq
  apply h
  grobner


theorem add_complete {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    OnCurve (add P Q) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  obtain ⟨u, v, hc', hs'⟩ := chart hq
  rw [add_scaled hs hs']
  exact ⟨mul_ne (pow4_ne (mul_ne hp.1 hq.1)) (sum_nonzero hc hc'), scale_curve (sum_curve hc hc') _⟩

theorem double_complete {P : Coords} (hp : OnCurve P) : OnCurve (double P) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  rw [double_scaled hc hs]
  have hn : -(P.z^4) ≠ 0 := by
    intro h
    exact pow4_ne hp.1 (by grobner)
  exact ⟨mul_ne hn (sum_nonzero hc hc), scale_curve (sum_curve hc hc) _⟩

theorem double_eq_add_self {P : Coords} (hp : OnCurve P) : ProjEq (double P) (add P P) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  rw [double_scaled hc hs, add_scaled hs hs]
  exact cross_scale ..

theorem id_chart : identity = scale 1 (affine 0 1) := by
  simp only [identity, scale, affine, Semiring.one_mul]

theorem add_identity_left {P : Coords} (hp : OnCurve P) : ProjEq (add identity P) P := by
  obtain ⟨x, y, _, hs⟩ := chart hp
  rw [add_scaled id_chart hs]
  conv => rhs; rw [hs]
  simp only [ProjEq, scale, sumCoords, affine]
  constructor <;> grobner

theorem add_identity_right {P : Coords} (hp : OnCurve P) : ProjEq (add P identity) P := by
  obtain ⟨x, y, _, hs⟩ := chart hp
  rw [add_scaled hs id_chart]
  conv => rhs; rw [hs]
  simp only [ProjEq, scale, sumCoords, affine]
  constructor <;> grobner


theorem add_neg_right {P : Coords} (hp : OnCurve P) : ProjEq (add P (neg P)) identity := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  have hn : neg P = scale P.z (affine (-x) y) := by
    conv => lhs; rw [hs]
    simp only [neg, scale, affine, Coords.mk.injEq]
    exact ⟨by grobner, trivial, by grobner⟩
  rw [add_scaled hs hn, id_chart]
  unfold AffineCurve at hc
  simp only [ProjEq, scale, sumCoords, affine]
  constructor <;> grobner

theorem cross_scale_iff {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) (P Q : Coords) :
    ProjEq (scale s P) (scale t Q) ↔ ProjEq P Q := by
  simp only [ProjEq, scale]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(cancel (mul_ne hs ht)).mp (by grobner), (cancel (mul_ne hs ht)).mp (by grobner)⟩
  · rintro ⟨hx, hy⟩
    constructor <;> grobner

theorem projEq_refl (P : Coords) : ProjEq P P := ⟨rfl, rfl⟩

theorem projEq_symm {P Q : Coords} (h : ProjEq P Q) : ProjEq Q P :=
  ⟨h.1.symm, h.2.symm⟩

theorem projEq_trans {P Q R : Coords} (hq : OnCurve Q)
    (hpq : ProjEq P Q) (hqr : ProjEq Q R) : ProjEq P R := by
  unfold ProjEq at hpq hqr ⊢
  obtain ⟨hx, hy⟩ := hpq
  obtain ⟨jx, jy⟩ := hqr
  have hz : Q.z ≠ 0 := hq.1
  constructor <;> apply (cancel hz).mp <;> grobner

theorem add_projEq_compat {P₁ P₂ Q₁ Q₂ : Coords}
    (hp₁ : OnCurve P₁) (hp₂ : OnCurve P₂) (hq₁ : OnCurve Q₁) (hq₂ : OnCurve Q₂)
    (hP : ProjEq P₁ P₂) (hQ : ProjEq Q₁ Q₂) : ProjEq (add P₁ Q₁) (add P₂ Q₂) := by
  obtain ⟨x, y, _, cP₁⟩ := chart hp₁
  obtain ⟨a, b, _, cP₂⟩ := chart hp₂
  obtain ⟨u, v, _, cQ₁⟩ := chart hq₁
  obtain ⟨m, n, _, cQ₂⟩ := chart hq₂
  rw [cP₁, cP₂, cross_scale_iff (hp₁.1) (hp₂.1)] at hP
  rw [cQ₁, cQ₂, cross_scale_iff (hq₁.1) (hq₂.1)] at hQ
  simp only [ProjEq, affine, Semiring.mul_one] at hP hQ
  rcases hP with ⟨rfl, rfl⟩
  rcases hQ with ⟨rfl, rfl⟩
  rw [add_scaled cP₁ cQ₁, add_scaled cP₂ cQ₂]
  exact cross_scale ..

theorem double_projEq_compat {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : ProjEq P Q) : ProjEq (double P) (double Q) :=
  projEq_trans (add_complete hp hp) (double_eq_add_self hp)
    (projEq_trans (add_complete hq hq) (add_projEq_compat hp hq hp hq h h)
      (projEq_symm (double_eq_add_self hq)))

theorem neg_projEq_compat {P Q : Coords} (h : ProjEq P Q) : ProjEq (neg P) (neg Q) := by
  obtain ⟨hx, hy⟩ := h
  simp only [ProjEq, neg]
  exact ⟨by grobner, hy⟩

private theorem add_homogeneous (z w : Fin p) (P Q : Coords) :
    add (scale z P) (scale w Q) = scale ((z*w)^4) (add P Q) := by
  simp only [add, scale, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

private def xNumerator (x y u v : Fin p) := x*v + y*u
private def yNumerator (x y u v : Fin p) := y*v - x*u

/-- Projective coordinates for `((x,y) + (u,v)) + (r,s)` after removing
the common factor from the inner sum’s denominator. -/
private def leftSum (x y u v r s : Fin p) : Coords :=
  let A := sumCoords x y u v
  let e := d * xNumerator x y u v * yNumerator x y u v * r * s
  let f := Coords.z A - e
  let g := Coords.z A + e
  Coords.mk (f*(Coords.x A*s + Coords.y A*r)) (g*(Coords.y A*s - Coords.x A*r)) (f*g)

private theorem add_affine_right (x y u v r s : Fin p) :
    add (sumCoords x y u v) (affine r s) =
      scale (Coords.z (sumCoords x y u v)^2) (leftSum x y u v r s) := by
  simp only [add, sumCoords, affine, scale, leftSum, xNumerator, yNumerator,
    Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

private theorem add_comm_coords (P Q : Coords) : add P Q = add Q P := by
  simp only [add, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

private theorem affine_assoc (x y u v r s : Fin p)
    (hp : AffineCurve x y) (hq : AffineCurve u v) (hr : AffineCurve r s) :
    ProjEq (leftSum x y u v r s) (leftSum u v r s x y) := by
  let A := sumCoords x y u v
  let B := sumCoords u v r s
  let a := d * xNumerator x y u v * yNumerator x y u v * r * s
  let b := d * xNumerator u v r s * yNumerator u v r s * x * y
  have hx : (Coords.x A*s + Coords.y A*r)*(Coords.z B + b) =
      (Coords.x B*y + Coords.y B*x)*(Coords.z A + a) := by
    simp only [A, B, sumCoords, a, b, xNumerator, yNumerator, d]
    unfold AffineCurve d at hp hq hr
    grobner
  have hy : (Coords.y A*s - Coords.x A*r)*(Coords.z B - b) =
      (Coords.y B*y - Coords.x B*x)*(Coords.z A - a) := by
    clear hx
    simp only [A, B, sumCoords, a, b, xNumerator, yNumerator, d]
    unfold AffineCurve d at hp hq hr
    grobner
  change ProjEq
    (Coords.mk ((Coords.z A-a)*(Coords.x A*s + Coords.y A*r))
      ((Coords.z A+a)*(Coords.y A*s - Coords.x A*r)) ((Coords.z A-a)*(Coords.z A+a)))
    (Coords.mk ((Coords.z B-b)*(Coords.x B*y + Coords.y B*x))
      ((Coords.z B+b)*(Coords.y B*y - Coords.x B*x)) ((Coords.z B-b)*(Coords.z B+b)))
  clear hp hq hr
  simp only [ProjEq]
  constructor <;> grobner

private theorem cross_scaled {P Q : Coords} (h : ProjEq P Q) (z w : Fin p) :
    ProjEq (scale z P) (scale w Q) := by
  simp only [ProjEq, scale] at *
  obtain ⟨hx, hy⟩ := h
  constructor <;> grobner

theorem add_comm {P Q : Coords} : ProjEq (add P Q) (add Q P) := by
  rw [add_comm_coords P Q]
  exact projEq_refl _

theorem add_assoc {P Q R : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (hr : OnCurve R) : ProjEq (add (add P Q) R) (add P (add Q R)) := by
  obtain ⟨x, y, hxy, cP⟩ := chart hp
  obtain ⟨u, v, huv, cQ⟩ := chart hq
  obtain ⟨r, s, hrs, cR⟩ := chart hr
  rw [add_comm_coords P (add Q R), add_scaled cP cQ, add_scaled cQ cR]
  conv in add _ R => rw [cR]
  conv in add _ P => rw [cP]
  rw [add_homogeneous, add_homogeneous, add_affine_right, add_affine_right]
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem basepoint_order_certificate : ProjEq (binaryMultiple basepoint Solidus416Math.n) identity := by
  unfold ProjEq
  decide +kernel

theorem basepoint_period : ProjEq (scalarAction Solidus416Math.n basepoint) identity := by
  obtain ⟨hp, h⟩ := binaryMultiple_spec basepoint_onCurve Solidus416Math.n
  exact projEq_trans hp (projEq_symm h) basepoint_order_certificate

theorem scalarAction_reduce {P : Coords} (hp : OnCurve P) {t : Nat}
    (ht : ProjEq (scalarAction t P) identity) (n : Nat) :
    ProjEq (scalarAction (n % t) P) (scalarAction n P) := by
  have ht' := scalarAction_onCurve t hp
  have hmultiple : ProjEq (scalarAction ((n/t)*t) P) identity :=
    projEq_trans (scalarAction_onCurve (n/t) ht') (scalarAction_mul (n/t) t hp)
      (projEq_trans (scalarAction_onCurve (n/t) identity_onCurve)
        (scalarAction_compat (n/t) ht' identity_onCurve ht) (scalarAction_identity (n/t)))
  have hmod := scalarAction_onCurve (n % t) hp
  have hmul := scalarAction_onCurve (n/t*t) hp
  have he : n % t + n/t*t = n := by rw [Nat.mul_comm (n/t), Nat.mod_add_div]
  have h := scalarAction_add (n % t) (n/t*t) hp
  rw [he] at h
  exact projEq_symm (projEq_trans (add_complete hmod hmul) h
    (projEq_trans (add_complete hmod identity_onCurve)
      (add_projEq_compat hmod hmod hmul identity_onCurve (projEq_refl _) hmultiple)
      (add_identity_right hmod)))

theorem basepoint_reduce (n : Nat) :
    ProjEq (scalarAction (n % Solidus416Math.n) basepoint) (scalarAction n basepoint) :=
  scalarAction_reduce basepoint_onCurve basepoint_period n

theorem basepoint_ne_identity : ¬ ProjEq basepoint identity := by
  unfold ProjEq
  decide +kernel

abbrev G_E : Coords := basepoint

structure ExtendedCoords where
  x : F
  y : F
  z : F
  t : F

def ExtendedCoords.toCoords (P : ExtendedCoords) : Coords := ⟨P.x, P.y, P.z⟩

def ExtendedOnCurve (P : ExtendedCoords) : Prop :=
  OnCurve P.toCoords ∧ P.x * P.y = P.z * P.t

/-- Extend the homogeneous coordinates without a field inversion. -/
def toExtended (P : Coords) : ExtendedCoords :=
  ⟨P.x * P.z, P.y * P.z, P.z^2, P.x * P.y⟩

theorem toExtended_coords (P : Coords) : (toExtended P).toCoords = scale P.z P := by
  simp only [toExtended, ExtendedCoords.toCoords, scale, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

theorem toExtended_onCurve {P : Coords} (hp : OnCurve P) : ExtendedOnCurve (toExtended P) := by
  refine ⟨?_, ?_⟩
  · rw [toExtended_coords]
    exact ⟨mul_ne hp.1 hp.1, scale_curve hp.2 _⟩
  · simp only [toExtended]
    grobner

theorem toExtended_projEq (P : Coords) : ProjEq (toExtended P).toCoords P := by
  rw [toExtended_coords]
  unfold ProjEq scale
  constructor <;> grobner

def extendedAdd (P Q : ExtendedCoords) : ExtendedCoords :=
  toExtended (add P.toCoords Q.toCoords)

def extendedDouble (P : ExtendedCoords) : ExtendedCoords :=
  toExtended (double P.toCoords)

theorem extendedAdd_complete {P Q : ExtendedCoords}
    (hp : ExtendedOnCurve P) (hq : ExtendedOnCurve Q) : ExtendedOnCurve (extendedAdd P Q) :=
  toExtended_onCurve (add_complete hp.1 hq.1)

theorem extendedDouble_complete {P : ExtendedCoords}
    (hp : ExtendedOnCurve P) : ExtendedOnCurve (extendedDouble P) :=
  toExtended_onCurve (double_complete hp.1)

theorem extendedAdd_projEq (P Q : ExtendedCoords) :
    ProjEq (extendedAdd P Q).toCoords (add P.toCoords Q.toCoords) :=
  toExtended_projEq _

theorem extendedDouble_projEq (P : ExtendedCoords) :
    ProjEq (extendedDouble P).toCoords (double P.toCoords) :=
  toExtended_projEq _

theorem basepoint_is_double :
    ∃ Q, OnCurve Q ∧ ProjEq (double Q) basepoint := by
  let m := (Solidus416Math.n + 1) / 2
  let Q := scalarAction m basepoint
  have hQ : OnCurve Q := scalarAction_onCurve m basepoint_onCurve
  have h₁ : m + m = Solidus416Math.n + 1 := by decide +kernel
  have hp := basepoint_onCurve
  refine ⟨Q, hQ, ?_⟩
  refine projEq_trans (add_complete hQ hQ) (double_eq_add_self hQ) ?_
  have hm := projEq_symm (scalarAction_add m m hp)
  rw [h₁, scalarAction] at hm
  refine projEq_trans (add_complete (scalarAction_onCurve _ hp) hp) hm ?_
  refine projEq_trans (add_complete identity_onCurve hp) ?_ (add_identity_left hp)
  exact add_projEq_compat (scalarAction_onCurve _ hp) identity_onCurve hp hp
    basepoint_period (projEq_refl _)

end Solidus416Math.Edwards
