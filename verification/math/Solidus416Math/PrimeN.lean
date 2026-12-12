import Solidus416Math
import Std

/-!
# Primality of the Solidus416 and Liquidus416 subgroup orders

The ECPP bound used here is the elementary bound of two affine points per
abscissa, plus the point at infinity. The group law uses the chord-and-tangent
formulas and the associativity argument of Sander Zwegers (arXiv:2401.02346).
-/

namespace Solidus416Math

namespace ECPP

open Lean.Grind

def Prime (n : Nat) : Prop :=
  1 < n ∧ ∀ k, 1 < k → k < n → ¬ k ∣ n

private theorem primeFactor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, h, Nat.dvd_refl _⟩
    · have : ∃ k, 1 < k ∧ k < n ∧ k ∣ n := by
        apply Classical.byContradiction
        intro noFactor
        exact h ⟨hn, fun k hk hkn hd => noFactor ⟨k, hk, hkn, hd⟩⟩
      obtain ⟨k, hk, hkn, hd⟩ := this
      obtain ⟨p, hp, hpk⟩ := ih k hkn hk
      exact ⟨p, hp, Nat.dvd_trans hpk hd⟩

private theorem prime_of_large_factors {n : Nat} (hn : 1 < n)
    (large : ∀ p, Prime p → p ∣ n → n < p * p) : Prime n := by
  refine ⟨hn, fun k hk hkn hd => ?_⟩
  obtain ⟨m, hm⟩ := hd
  have hm' : 1 < m := by
    apply Classical.byContradiction
    intro h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  obtain ⟨p, hp, hpk⟩ := primeFactor hk
  obtain ⟨t, ht, htm⟩ := primeFactor hm'
  have dp : p ∣ n := Nat.dvd_trans hpk ⟨m, hm⟩
  have dt : t ∣ n := Nat.dvd_trans htm ⟨k, hm.trans (Nat.mul_comm ..)⟩
  have hp' := Nat.le_of_dvd (by omega : 0 < k) hpk
  have ht' := Nat.le_of_dvd (by omega : 0 < m) htm
  rcases Nat.le_total p t with h | h
  · exact (Nat.not_lt_of_ge (by rw [hm]; exact Nat.mul_le_mul hp' (Nat.le_trans h ht'))) (large p hp dp)
  · exact (Nat.not_lt_of_ge (by rw [hm]; exact Nat.mul_le_mul (Nat.le_trans h hp') ht')) (large t ht dt)

section Curve

variable {F : Type} [Field F]

theorem mul_cancel₀ {c x y : F} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have h₀ : c * (x - y) = 0 := by grobner
  rcases Field.of_mul_eq_zero h₀ with h₀ | h₀
  · exact False.elim (hc h₀)
  · grobner

theorem mul_ne₀ {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 :=
  fun h => (Field.of_mul_eq_zero h).elim hx hy

private theorem sub_ne₀ {x y : F} (h : x ≠ y) : x - y ≠ 0 :=
  fun hz => h (by grobner)

theorem square_eq {x y : F} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have hz : (x - y) * (x + y) = 0 := by grobner
  rcases Field.of_mul_eq_zero hz with hz | hz
  · exact Or.inl (by grobner)
  · exact Or.inr (by grobner)

private structure Affine (a b : F) where
  x : F
  y : F
  onCurve : y ^ 2 = x ^ 3 + a * x + b

private theorem Affine.ext {a b : F} {P Q : Affine a b}
    (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  cases P; cases Q; cases hx; cases hy; rfl

private def Affine.flip {a b : F} (P : Affine a b) : Affine a b :=
  ⟨P.x, -P.y, by have h := P.onCurve; grobner⟩

@[local simp] private theorem Affine.flip_x {a b : F} (P : Affine a b) : P.flip.x = P.x :=
  rfl

@[local simp] private theorem Affine.flip_y {a b : F} (P : Affine a b) : P.flip.y = -P.y :=
  rfl

@[local simp] private theorem Affine.flip_flip {a b : F} (P : Affine a b) :
    P.flip.flip = P := by
  apply Affine.ext <;> simp [AddCommGroup.neg_neg]

private theorem Affine.eq_or_flip {a b : F} {P Q : Affine a b} (h : P.x = Q.x) :
    P = Q ∨ P = Q.flip := by
  have hs : P.y ^ 2 = Q.y ^ 2 := by rw [P.onCurve, Q.onCurve, h]
  exact (square_eq hs).imp (Affine.ext h) (Affine.ext h)

/-- A nonvertical chord, with its tangent condition included when the points
coincide. The second equation is the divided difference of the curve equation. -/
private structure Chord {a b : F} (P Q : Affine a b) (m : F) : Prop where
  line : Q.y - P.y = m * (Q.x - P.x)
  coeff : P.x ^ 2 + P.x * Q.x + Q.x ^ 2 + a = m * (P.y + Q.y)

private theorem Chord.symm {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    Chord Q P m := ⟨by have := h.line; grobner, by have := h.coeff; grobner⟩

private theorem Chord.flip {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    Chord P.flip Q.flip (-m) := by
  have hl := h.line
  have hc := h.coeff
  constructor <;> simp only [Affine.flip_x, Affine.flip_y] <;> grobner

private theorem Chord.secant {a b : F} {P Q : Affine a b} {m : F}
    (hx : P.x ≠ Q.x) (hl : Q.y - P.y = m * (Q.x - P.x)) : Chord P Q m := by
  refine ⟨hl, mul_cancel₀ (sub_ne₀ (Ne.symm hx)) ?_⟩
  have hp := P.onCurve
  have hq := Q.onCurve
  calc
    _ = Q.y ^ 2 - P.y ^ 2 := by grobner
    _ = _ := by grobner

private theorem Chord.tangent {a b : F} {P : Affine a b} {m : F}
    (h : 3 * P.x ^ 2 + a = m * (2 * P.y)) : Chord P P m :=
  ⟨by grobner, by grobner⟩

open Classical in
private noncomputable def Affine.slope {a b : F} (P Q : Affine a b) : F :=
  if P.x = Q.x then (3 * P.x ^ 2 + a) / (2 * P.y)
  else (Q.y - P.y) / (Q.x - P.x)

private theorem Affine.chord {a b : F} (h₂ : (2 : F) ≠ 0)
    {P Q : Affine a b} (hn : Q ≠ P.flip) : Chord P Q (P.slope Q) := by
  unfold Affine.slope
  split
  · rename_i hx
    rcases Affine.eq_or_flip hx.symm with h | h
    · subst Q
      apply Chord.tangent
      have hy : P.y ≠ 0 := fun hy => hn (Affine.ext rfl (by simp [hy, AddCommGroup.neg_zero]))
      exact (Field.div_mul_cancel (mul_ne₀ h₂ hy)).symm
    · exact False.elim (hn h)
  · rename_i hx
    apply Chord.secant hx
    exact (Field.div_mul_cancel (sub_ne₀ (Ne.symm hx))).symm

private theorem Chord.slope_eq {a b : F} (h₂ : (2 : F) ≠ 0)
    {P Q : Affine a b} {m : F} (hn : Q ≠ P.flip) (h : Chord P Q m) : m = P.slope Q := by
  have hs := Affine.chord h₂ hn
  by_cases hx : P.x = Q.x
  · rcases Affine.eq_or_flip hx.symm with h' | h'
    · subst Q
      have hy : P.y + P.y ≠ 0 := by
        have he : P.y + P.y = 2 * P.y := by grobner
        rw [he]
        exact mul_ne₀ h₂ (fun hy => hn (Affine.ext rfl (by simp [hy, AddCommGroup.neg_zero])))
      apply mul_cancel₀ hy
      have h₁ := h.coeff
      have h₂ := hs.coeff
      grobner
    · exact False.elim (hn h')
  · apply mul_cancel₀ (sub_ne₀ (Ne.symm hx))
    have h₁ := h.line
    have h₂ := hs.line
    grobner

private def thirdX {a b : F} (P Q : Affine a b) (m : F) : F :=
  m ^ 2 - P.x - Q.x

private def lineAt {a b : F} (P : Affine a b) (m z : F) : F :=
  P.y + m * (z - P.x)

private theorem Chord.factorAt {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) (z : F) :
    z ^ 3 + a * z + b - lineAt P m z ^ 2 =
      (z - P.x) * (z - Q.x) * (z - thirdX P Q m) := by
  unfold thirdX lineAt
  have hp := P.onCurve
  have hl := h.line
  have hc := h.coeff
  have he : a = m * (2 * P.y + m * (Q.x - P.x)) - P.x ^ 2 - P.x * Q.x - Q.x ^ 2 := by
    grobner
  -- Eliminating the curve coefficients keeps the polynomial identity small.
  have hb : b = P.y ^ 2 - P.x ^ 3 - a * P.x := by grobner
  simp only [hb, he]
  clear hp hl hc he hb
  grobner

private def third {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) : Affine a b :=
  ⟨thirdX P Q m, -lineAt P m (thirdX P Q m), by
    have hf := h.factorAt (thirdX P Q m)
    grobner⟩

@[local simp] private theorem third_x {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : (third h).x = thirdX P Q m := rfl

@[local simp] private theorem third_y {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : (third h).y = -lineAt P m (thirdX P Q m) := rfl

private theorem third_symm {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : third h.symm = third h := by
  have hl := h.line
  apply Affine.ext <;> simp only [third_x, third_y, thirdX, lineAt] <;> grobner

private theorem Chord.reflect {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : Chord (third h) P.flip (-m) := by
  have hl := h.line
  have hc := h.coeff
  constructor <;> simp only [third_x, third_y, Affine.flip_x, Affine.flip_y, thirdX, lineAt]
  · grobner
  · have ha : a = m * (2 * P.y + m * (Q.x - P.x)) - P.x ^ 2 - P.x * Q.x - Q.x ^ 2 := by
      grobner
    simp only [ha]
    clear hl hc ha
    grobner

private theorem third_reflect {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    third h.reflect = Q := by
  have hl := h.line
  apply Affine.ext <;> simp only [third_x, third_y, thirdX, lineAt, Affine.flip_x] <;> grobner

private theorem third_flip {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    third h.flip = (third h).flip := by
  apply Affine.ext <;> simp only [third_x, third_y, thirdX, lineAt, Affine.flip_x, Affine.flip_y] <;>
    grobner

private theorem third_ne_left {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {P Q : Affine a b} {m : F} (h : Chord P Q m) : third h ≠ P := by
  intro he
  have hx := congrArg Affine.x he
  have hy := congrArg Affine.y he
  have hc := h.reflect.coeff
  simp only [third_x, third_y, thirdX, lineAt] at hx hy
  rw [he] at hc
  simp only [Affine.flip_x, Affine.flip_y] at hc
  have hz : 2 * P.y = 0 := by grobner
  have hy₀ := (Field.of_mul_eq_zero hz).resolve_left h₂
  have ha : a = -(3 * P.x ^ 2) := by grobner
  have hp := P.onCurve
  have hb : b = 2 * P.x ^ 3 := by grobner
  apply hd
  simp only [ha, hb]
  clear hx hy hc hz hy₀ ha hp hb
  grobner


private abbrev Point {F : Type} [Field F] (a b : F) := Option (Affine a b)

private def opp {a b : F} (P : Point a b) : Point a b := P.map Affine.flip

open Classical in
private noncomputable def add {a b : F} (h₂ : (2 : F) ≠ 0) :
    Point a b → Point a b → Point a b
  | none, Q => Q
  | some P, none => some P
  | some P, some Q =>
    if hn : Q = P.flip then none else some (third (Affine.chord h₂ hn))

@[local simp] private theorem add_none_left {a b : F} (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    add h₂ none P = P := rfl

@[local simp] private theorem add_none_right {a b : F} (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    add h₂ P none = P := by cases P <;> rfl

private theorem add_chord {a b : F} (h₂ : (2 : F) ≠ 0)
    {P Q : Affine a b} {m : F} (hn : Q ≠ P.flip) (h : Chord P Q m) :
    add h₂ (some P) (some Q) = some (third h) := by
  simp only [add, dite_eq_right hn]
  cases h.slope_eq h₂ hn
  rfl

@[local simp] private theorem opp_opp {a b : F} (P : Point a b) : opp (opp P) = P := by
  cases P <;> simp [opp]

@[local simp] private theorem add_opp {a b : F} (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    add h₂ P (opp P) = none := by
  cases P <;> simp [opp, add]

private theorem flip_ne {a b : F} {P Q : Affine a b} (h : Q ≠ P.flip) :
    P ≠ Q.flip := fun e => h (by simpa using (congrArg Affine.flip e).symm)

private theorem add_comm {a b : F} (h₂ : (2 : F) ≠ 0) (P Q : Point a b) :
    add h₂ P Q = add h₂ Q P := by
  cases P with
  | none => simp
  | some P =>
    cases Q with
    | none => simp
    | some Q =>
      by_cases h : Q = P.flip
      · subst Q; simp [add]
      · have ch := Affine.chord h₂ h
        rw [add_chord h₂ h ch, add_chord h₂ (flip_ne h) ch.symm, third_symm]

private theorem opp_add {a b : F} (h₂ : (2 : F) ≠ 0) (P Q : Point a b) :
    opp (add h₂ P Q) = add h₂ (opp P) (opp Q) := by
  cases P with
  | none => simp [opp]
  | some P =>
    cases Q with
    | none => simp [opp]
    | some Q =>
      by_cases h : Q = P.flip
      · subst Q; simp [opp, add]
      · have h' : Q.flip ≠ P.flip.flip := by simpa using Ne.symm (flip_ne h)
        have ch := Affine.chord h₂ h
        change opp (add h₂ (some P) (some Q)) = add h₂ (some P.flip) (some Q.flip)
        rw [add_chord h₂ h ch, add_chord h₂ h' ch.flip, third_flip]
        rfl

private theorem add_cancel {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P Q : Point a b) : add h₂ (add h₂ P Q) (opp P) = Q := by
  cases P with
  | none => simp [opp]
  | some P =>
    cases Q with
    | none => simp
    | some Q =>
      by_cases h : Q = P.flip
      · subst Q; simp [opp, add]
      · have ch := Affine.chord h₂ h
        have h' : P.flip ≠ (third ch).flip := by
          intro e
          exact third_ne_left h₂ hd ch (by simpa using (congrArg Affine.flip e).symm)
        change add h₂ (add h₂ (some P) (some Q)) (some P.flip) = some Q
        rw [add_chord h₂ h ch, add_chord h₂ h' ch.reflect, third_reflect]

private theorem add_to_opp {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {P Q R : Point a b} (h : add h₂ P Q = opp R) : add h₂ R Q = opp P := by
  have he : add h₂ (add h₂ Q P) (opp Q) = P := add_cancel h₂ hd Q P
  rw [add_comm h₂ Q P, h, ← opp_opp Q, ← opp_add] at he
  simpa using congrArg opp he

private theorem Chord.derivativeAt {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) (z : F) :
    3 * z ^ 2 + a - 2 * m * lineAt P m z =
      (z - Q.x) * (z - (third h).x) + (z - P.x) * (z - (third h).x) +
        (z - P.x) * (z - Q.x) := by
  have hl := h.line
  have hc := h.coeff
  have ha : a = m * (2 * P.y + m * (Q.x - P.x)) - P.x ^ 2 - P.x * Q.x - Q.x ^ 2 := by
    grobner
  simp only [lineAt, third_x, thirdX, ha]
  clear hl hc ha
  grobner

/-- The relation between the three slopes used to compare the two orders of
addition. When an abscissa is repeated, the corresponding factor is supplied
by the derivative of the chord polynomial. -/
private theorem slope_relation {a b : F} (h₂ : (2 : F) ≠ 0)
    (hd : 4*a^3 + 27*b^2 ≠ 0) {P Q R : Affine a b} {m l k : F}
    (h : Chord P Q m) (hqr : Chord Q R l) (hsr : Chord (third h) R k) :
    (l - m) * (m + k) = R.x - P.x := by
  let S := third h
  let L := lineAt P m R.x
  have h₁ := h.line
  have h₂' := hqr.line
  have h₃ := hsr.line
  change R.y - S.y = k * (R.x - S.x) at h₃
  have hS : S.y = -lineAt P m S.x := rfl
  have hminus : R.y - L = (l - m) * (R.x - Q.x) := by
    dsimp only [L, lineAt]
    grobner
  have hplus : R.y + L = (m + k) * (R.x - S.x) := by
    dsimp only [L, lineAt] at hS ⊢
    grobner
  clear h₁ h₂' h₃ hS
  by_cases hq : R.x = Q.x
  · have hy : R.y = Q.y := by
      have he := hqr.line
      rw [hq] at he
      grobner
    have hs : R.x ≠ S.x := by
      intro eq
      have hy' : R.y = S.y := by
        have he := hsr.line
        change R.y - S.y = k * (R.x - S.x) at he
        rw [eq] at he
        grobner
      have bad : S = Q := Affine.ext (eq.symm.trans hq) (hy'.symm.trans hy)
      exact third_ne_left h₂ hd h.symm ((third_symm h).trans bad)
    have hder := h.derivativeAt R.x
    change 3 * R.x ^ 2 + a - 2 * m * L =
      (R.x - Q.x) * (R.x - S.x) + (R.x - P.x) * (R.x - S.x) +
        (R.x - P.x) * (R.x - Q.x) at hder
    have hcoef := hqr.coeff
    have hleft : (l - m) * (2 * R.y) = (R.x - P.x) * (R.x - S.x) := by
      have hL : L = R.y := by grobner
      rw [hL, ← hq] at hder
      rw [← hq, ← hy] at hcoef
      clear hminus hplus hL
      grobner
    have hright : 2 * R.y = (m + k) * (R.x - S.x) := by
      have hL : L = R.y := by grobner
      rw [hL] at hplus
      grobner
    apply mul_cancel₀ (sub_ne₀ hs)
    rw [show (R.x - S.x) * ((l - m) * (m + k)) = (l - m) * ((m + k) * (R.x - S.x)) by grobner,
      ← hright, hleft, CommSemiring.mul_comm]
  · by_cases hs : R.x = S.x
    · have hy : R.y = S.y := by
        have he := hsr.line
        change R.y - S.y = k * (R.x - S.x) at he
        rw [hs] at he
        grobner
      have hder := h.derivativeAt R.x
      change 3 * R.x ^ 2 + a - 2 * m * L =
        (R.x - Q.x) * (R.x - S.x) + (R.x - P.x) * (R.x - S.x) +
          (R.x - P.x) * (R.x - Q.x) at hder
      have hcoef := hsr.coeff
      change S.x ^ 2 + S.x * R.x + R.x ^ 2 + a = k * (S.y + R.y) at hcoef
      have hleft : (m + k) * (2 * R.y) = (R.x - P.x) * (R.x - Q.x) := by
        have hL : L = -R.y := by grobner
        rw [hL, ← hs] at hder
        rw [← hs, ← hy] at hcoef
        clear hminus hplus hL
        grobner
      have hright : 2 * R.y = (l - m) * (R.x - Q.x) := by
        have hL : L = -R.y := by grobner
        rw [hL] at hminus
        grobner
      apply mul_cancel₀ (sub_ne₀ hq)
      rw [show (R.x - Q.x) * ((l - m) * (m + k)) = (m + k) * ((l - m) * (R.x - Q.x)) by grobner,
        ← hright, hleft, CommSemiring.mul_comm]
    · have hf := h.factorAt R.x
      change R.x ^ 3 + a * R.x + b - L ^ 2 =
        (R.x - P.x) * (R.x - Q.x) * (R.x - S.x) at hf
      rw [← R.onCurve] at hf
      apply mul_cancel₀ (mul_ne₀ (sub_ne₀ hq) (sub_ne₀ hs))
      calc
        _ = (R.y - L) * (R.y + L) := by rw [hminus, hplus]; grobner
        _ = _ := by
          rw [show (R.y - L) * (R.y + L) = R.y ^ 2 - L ^ 2 by grobner, hf]
          grobner

private theorem third_assoc {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {P Q R : Affine a b} (hx : R.x ≠ P.x) {m l k j : F}
    (hpq : Chord P Q m) (hrq : Chord R Q l)
    (hsr : Chord (third hpq) R k) (htp : Chord (third hrq) P j) :
    third hsr.symm = third htp.symm := by
  have h₁ := slope_relation h₂ hd hpq hrq.symm hsr
  have h₂' := slope_relation h₂ hd hrq hpq.symm htp
  have hm : l - m ≠ 0 := by
    intro hm
    apply sub_ne₀ hx
    rw [← h₁, hm, Semiring.zero_mul]
  have hu : m + k = l + j := by
    apply mul_cancel₀ hm
    grobner
  let u := m + k
  have hk : k = u - m := by dsimp [u]; grobner
  have hj : j = u - l := by dsimp [u]; grobner
  change (l - m) * u = R.x - P.x at h₁
  clear h₂' hu hm
  have hl := hpq.line
  have hr := hrq.line
  have x₁ : (third hsr.symm).x = P.x + Q.x - R.x + u^2 - 2*u*m := by
    simp only [third_x, thirdX, hk]
    grobner
  have x₂ : (third htp.symm).x = R.x + Q.x - P.x + u^2 - 2*u*l := by
    simp only [third_x, thirdX, hj]
    grobner
  have eqX : (third hsr.symm).x = (third htp.symm).x := by
    rw [x₁, x₂]
    grobner
  apply Affine.ext eqX
  change -lineAt R k (third hsr.symm).x = -lineAt P j (third htp.symm).x
  rw [← eqX, x₁]
  simp only [lineAt, hk, hj]
  grobner

private theorem add_assoc {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P Q R : Point a b) : add h₂ (add h₂ P Q) R = add h₂ P (add h₂ Q R) := by
  cases P with
  | none => simp
  | some P =>
    cases Q with
    | none => simp
    | some Q =>
      cases R with
      | none => simp
      | some R =>
        by_cases hx : R.x = P.x
        · rcases Affine.eq_or_flip hx with rfl | rfl
          · rw [add_comm h₂ (some Q) (some R), add_comm h₂ (add h₂ (some R) (some Q))]
          · change add h₂ (add h₂ (some P) (some Q)) (opp (some P)) =
              add h₂ (some P) (add h₂ (some Q) (opp (some P)))
            rw [add_cancel h₂ hd, add_comm h₂ (some P), add_comm h₂ (some Q) (opp (some P))]
            simpa using (add_cancel h₂ hd (opp (some P)) (some Q)).symm
        · by_cases hpq : Q = P.flip
          · subst Q
            change add h₂ (add h₂ (some P) (opp (some P))) (some R) =
              add h₂ (some P) (add h₂ (opp (some P)) (some R))
            rw [add_opp, add_none_left]
            rw [add_comm h₂ (some P)]
            simpa using (add_cancel h₂ hd (opp (some P)) (some R)).symm
          · by_cases hrq : Q = R.flip
            · subst Q
              change add h₂ (add h₂ (some P) (opp (some R))) (some R) =
                add h₂ (some P) (add h₂ (opp (some R)) (some R))
              rw [add_comm h₂ (opp (some R)) (some R), add_opp, add_none_right,
                add_comm h₂ (some P)]
              simpa using add_cancel h₂ hd (opp (some R)) (some P)
            · by_cases hn : add h₂ (some P) (some Q) = opp (some R)
              · have h' := add_to_opp h₂ hd hn
                rw [hn, add_comm h₂ (some Q), h', add_comm h₂ (opp (some R))]
                simp
              · by_cases hn' : add h₂ (some R) (some Q) = opp (some P)
                · exact False.elim (hn (add_to_opp h₂ hd hn'))
                · have hPQ := Affine.chord h₂ hpq
                  have hRQ := Affine.chord h₂ hrq
                  rw [add_chord h₂ hpq hPQ] at hn ⊢
                  rw [add_comm h₂ (some Q) (some R), add_chord h₂ hrq hRQ]
                  rw [add_chord h₂ hrq hRQ] at hn'
                  have hs : R ≠ (third hPQ).flip :=
                    flip_ne (fun e => hn (congrArg some e))
                  have ht : P ≠ (third hRQ).flip :=
                    flip_ne (fun e => hn' (congrArg some e))
                  have hSR := Affine.chord h₂ hs
                  have hTP := Affine.chord h₂ ht
                  rw [add_comm h₂ (some (third hPQ)), add_chord h₂ (flip_ne hs) hSR.symm,
                    add_chord h₂ (flip_ne ht) hTP.symm]
                  exact congrArg some (third_assoc h₂ hd hx hPQ hRQ hSR hTP)

end Curve

attribute [local simp] add_none_left add_none_right add_opp opp_opp Affine.flip_flip

section Order

variable {F : Type} [Field F] {a b : F}

private noncomputable def multiple (h₂ : (2 : F) ≠ 0) (P : Point a b) : Nat → Point a b
  | 0 => none
  | k + 1 => add h₂ (multiple h₂ P k) P

@[local simp] private theorem multiple_none (h₂ : (2 : F) ≠ 0) (k : Nat) :
    multiple h₂ (none : Point a b) k = none := by
  induction k <;> simp [multiple, *]

@[local simp] private theorem multiple_one (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    multiple h₂ P 1 = P := rfl

private theorem multiple_add (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P : Point a b) (i j : Nat) :
    multiple h₂ P (i + j) = add h₂ (multiple h₂ P i) (multiple h₂ P j) := by
  induction j with
  | zero => simp [multiple]
  | succ j ih => rw [Nat.add_succ]; simp only [multiple, ih, add_assoc h₂ hd]

private theorem multiple_mul (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P : Point a b) (i j : Nat) :
    multiple h₂ P (i * j) = multiple h₂ (multiple h₂ P j) i := by
  induction i with
  | zero => simp [multiple]
  | succ i ih => rw [Nat.succ_mul, multiple_add h₂ hd, ih, multiple]

private theorem least {P : Nat → Prop} {n : Nat} (hn : P n) :
    ∃ t, P t ∧ ∀ i, P i → t ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, hi, hp⟩ := h
      exact ih i hi hp
    · exact ⟨n, hn, fun i hi => Nat.le_of_not_gt (fun hn => h ⟨i, hn, hi⟩)⟩

private theorem multiple_injective (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {Q : Affine a b} {r : Nat} (hr : Prime r) (htor : multiple h₂ (some Q) r = none)
    {i j : Nat} (hi : i < j) (hj : j < r) :
    multiple h₂ (some Q) i ≠ multiple h₂ (some Q) j := by
  let P : Point a b := some Q
  obtain ⟨t, ⟨ht, hzero⟩, hmin⟩ :=
    least (P := fun k => 0 < k ∧ multiple h₂ P k = none) ⟨by have := hr.1; omega, htor⟩
  have hrem : multiple h₂ P (r % t) = none := by
    calc
      _ = add h₂ (multiple h₂ P (r % t)) none := (add_none_right ..).symm
      _ = multiple h₂ P (r % t + (r / t) * t) := by
        rw [multiple_add h₂ hd, multiple_mul h₂ hd, hzero, multiple_none]
      _ = none := by rw [Nat.mul_comm (r / t), Nat.mod_add_div]; exact htor
  have hdiv : t ∣ r := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases h : r % t = 0
    · exact h
    · have := Nat.mod_lt r ht
      have := hmin (r % t) ⟨by omega, hrem⟩
      omega
  have ht₁ : 1 < t := by
    by_cases h : t = 1
    · rw [h, multiple_one] at hzero
      change some Q = none at hzero
      contradiction
    · omega
  have heq : t = r := by
    have hrpos := Nat.zero_lt_of_lt hr.1
    have := Nat.le_of_dvd hrpos hdiv
    exact Nat.le_antisymm this (Nat.le_of_not_gt (fun h => hr.2 t ht₁ h hdiv))
  intro he
  change multiple h₂ P i = multiple h₂ P j at he
  have e := congrArg (fun v => add h₂ v (multiple h₂ P (r - j))) he
  rw [← multiple_add h₂ hd, ← multiple_add h₂ hd, show j + (r - j) = r by omega, htor] at e
  have bad := hmin (i + (r - j)) ⟨by omega, e⟩
  omega

/-- One bit distinguishes the two possible ordinates above an abscissa. -/
private def pointCode (rank : F → Nat) : Point a b → Nat
  | none => 0
  | some P => 1 + 2 * rank P.x + (if rank P.y ≤ rank (-P.y) then 0 else 1)

private theorem pointCode_lt {rank : F → Nat} {p : Nat} (hb : ∀ x, rank x < p)
    (P : Point a b) : pointCode rank P < 2*p + 1 := by
  cases P with
  | none => simp [pointCode]
  | some P =>
    have := hb P.x
    change 1 + 2 * rank P.x + (if rank P.y ≤ rank (-P.y) then 0 else 1) < 2 * p + 1
    split <;> omega

private theorem pointCode_injective {rank : F → Nat}
    (hi : ∀ {x y}, rank x = rank y → x = y) {P Q : Point a b}
    (h : pointCode rank P = pointCode rank Q) : P = Q := by
  cases P <;> cases Q
  · rfl
  · simp only [pointCode] at h
    omega
  · simp only [pointCode] at h
    omega
  · rename_i P Q
    simp only [pointCode] at h
    have hx : P.x = Q.x := hi (by split at h <;> split at h <;> omega)
    rcases Affine.eq_or_flip hx with rfl | hf
    · rfl
    · subst P
      simp only [Affine.flip_x, Affine.flip_y, AddCommGroup.neg_neg] at h
      have eq : rank Q.y = rank (-Q.y) := by split at h <;> split at h <;> omega
      exact congrArg some (Affine.ext rfl (hi eq).symm)

private theorem order_bound (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {p r : Nat} (rank : F → Nat) (hb : ∀ x, rank x < p)
    (hi : ∀ {x y}, rank x = rank y → x = y)
    (hr : Prime r) {Q : Affine a b} (htor : multiple h₂ (some Q) r = none) :
    r ≤ 2*p + 1 := by
  let codes := (List.range r).map (fun i => pointCode rank (multiple h₂ (some Q) i))
  have hn : codes.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hj₁ hj₂ hlt he
    simp only [codes, List.length_map, List.length_range] at hj₂
    simp only [codes, List.getElem_map, List.getElem_range] at he
    exact multiple_injective h₂ hd hr htor hlt hj₂ (pointCode_injective hi he)
  have hs : codes ⊆ List.range (2*p+1) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (pointCode_lt hb _)
  simpa [codes] using hn.length_le_of_subset hs

end Order

attribute [local simp] multiple_one

/-! The verifier uses Jacobian coordinates, with affine values represented by
`X = x Z²` and `Y = y Z³`. Each output denominator contains the input
denominators and the chord or tangent denominator as factors. -/

private structure Coordinates (F : Type) where
  x : F
  y : F
  z : F

private def finishAdd {F : Type} [CommRing F] (x₁ y₁ x₂ z num den : F) :
    Coordinates F :=
  let denSq := den * den
  let x := num * num - (x₁ + x₂) * denSq
  ⟨x, num * (x₁ * denSq - x) - y₁ * (denSq * den), z * den⟩

private def double {F : Type} [CommRing F] (a : F) (P : Coordinates F) : Coordinates F :=
  finishAdd P.x P.y P.x P.z (3 * P.x ^ 2 + a * P.z ^ 4) (2 * P.y)

private def secant {F : Type} [CommRing F] (P Q : Coordinates F) : Coordinates F :=
  let x₁ := P.x * Q.z ^ 2
  let y₁ := P.y * Q.z ^ 3
  let x₂ := Q.x * P.z ^ 2
  let y₂ := Q.y * P.z ^ 3
  finishAdd x₁ y₁ x₂ (P.z * Q.z) (y₂ - y₁) (x₂ - x₁)

/-- Positive scalar multiplication. A zero output denominator is rejected by
the caller. The recursion consumes one bit of the scalar at each step. -/
private def multiply {F : Type} [CommRing F] (a : F) (P : Coordinates F) :
    Nat → Nat → Coordinates F
  | 0, _ => ⟨0, 0, 0⟩
  | fuel + 1, k =>
    if k = 1 then P
    else
      let T := double a (multiply a P fuel (k / 2))
      if k % 2 = 0 then T else secant T P

/-- Evaluate the polynomial formulas over the integers before reducing the
three outputs. This removes repeated reductions of the intermediate products. -/
private def liftCoords {n : Nat} (P : Coordinates (Fin n)) : Coordinates Int :=
  ⟨P.x.val, P.y.val, P.z.val⟩

private def castCoords {n : Nat} [NeZero n] (P : Coordinates Int) : Coordinates (Fin n) :=
  ⟨Fin.intCast P.x, Fin.intCast P.y, Fin.intCast P.z⟩

private def rawDouble {n : Nat} [NeZero n] (a : Fin n) (P : Coordinates (Fin n)) :
    Coordinates (Fin n) :=
  castCoords (double (a.val : Int) (liftCoords P))

private def rawSecant {n : Nat} [NeZero n] (P Q : Coordinates (Fin n)) : Coordinates (Fin n) :=
  castCoords (secant (liftCoords P) (liftCoords Q))

open Fin.NatCast Fin.IntCast in
private theorem cast_lift {n : Nat} [NeZero n] (x : Fin n) :
    ((x.val : Int) : Fin n) = x := by
  rw [Ring.intCast_natCast]
  exact Fin.ofNat_val_eq_self x

open Fin.NatCast Fin.IntCast in
private theorem rawDouble_eq {n : Nat} [NeZero n] (a : Fin n) (P : Coordinates (Fin n)) :
    rawDouble a P = double a P := by
  simp only [rawDouble, castCoords, double, finishAdd, liftCoords]
  change Coordinates.mk
    ((Int.cast _) : Fin n) (Int.cast _) (Int.cast _) = _
  simp only [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_pow, cast_lift]
  rfl

open Fin.NatCast Fin.IntCast in
private theorem rawSecant_eq {n : Nat} [NeZero n] (P Q : Coordinates (Fin n)) :
    rawSecant P Q = secant P Q := by
  simp only [rawSecant, castCoords, secant, finishAdd, liftCoords]
  change Coordinates.mk
    ((Int.cast _) : Fin n) (Int.cast _) (Int.cast _) = _
  simp only [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_pow, cast_lift]

/-- Splitting on the residue forces it to a numeral during kernel reduction. -/
private def strictFin {n : Nat} {α : Type} (x : Fin n) (f : Fin n → α) : α :=
  match x with
  | ⟨0, h⟩ => f ⟨0, h⟩
  | ⟨k + 1, h⟩ => f ⟨k + 1, h⟩

private def forcePoint {n : Nat} {α : Type} (P : Coordinates (Fin n))
    (f : Coordinates (Fin n) → α) : α :=
  strictFin P.x fun x => strictFin P.y fun y => strictFin P.z fun z => f ⟨x, y, z⟩

/-- Compute each Jacobian point before passing it to the next bit, so kernel
reduction does not recompute earlier points for each coordinate projection. -/
private def multiplyWith {n : Nat} [NeZero n] {α : Type} (a : Fin n) (P : Coordinates (Fin n)) :
    Nat → Nat → (Coordinates (Fin n) → α) → α
  | 0, _, f => f ⟨0, 0, 0⟩
  | fuel + 1, k, f =>
    if k = 1 then f P else
      multiplyWith a P fuel (k / 2) fun T =>
        forcePoint (rawDouble a T) fun D =>
          if k % 2 = 0 then f D else forcePoint (rawSecant D P) f

private theorem strictFin_eq {n : Nat} {α : Type} (x : Fin n) (f : Fin n → α) :
    strictFin x f = f x := by
  obtain ⟨k, hk⟩ := x
  cases k <;> rfl

private theorem forcePoint_eq {n : Nat} {α : Type} (P : Coordinates (Fin n))
    (f : Coordinates (Fin n) → α) : forcePoint P f = f P := by
  cases P
  simp only [forcePoint, strictFin_eq]

private theorem multiplyWith_eq {n : Nat} [NeZero n] {α : Type}
    (a : Fin n) (P : Coordinates (Fin n)) (fuel k : Nat) (f : Coordinates (Fin n) → α) :
    multiplyWith a P fuel k f = f (multiply a P fuel k) := by
  induction fuel generalizing k f with
  | zero => rfl
  | succ fuel ih =>
    by_cases hk : k = 1
    · simp only [multiplyWith, multiply, ite_eq_left hk]
    · simp only [multiplyWith, multiply, ite_eq_right hk, ih, forcePoint_eq, rawDouble_eq, rawSecant_eq]
      split <;> rfl

structure Step where
  n : Nat
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  s : Nat
  r : Nat
  zInv : Nat
  trace : Int

/-- The inverse witness certifies both output denominators are units. The
last two comparisons check that the output points are negatives. -/
def Step.check (c : Step) : Bool :=
  if hn : 5 ≤ c.n then
    letI : NeZero c.n := ⟨by omega⟩
    let a := Fin.ofNat c.n c.a
    let P : Coordinates (Fin c.n) := ⟨Fin.ofNat c.n c.x, Fin.ofNat c.n c.y, 1⟩
    multiplyWith a P (c.s.log2 + 1) c.s fun Q =>
    multiplyWith a Q ((c.r - 1).log2 + 1) (c.r - 1) fun R =>
    c.n.gcd 6 == 1 && c.a < c.n && c.b < c.n &&
    (4 * c.a ^ 3 + 27 * c.b ^ 2).gcd c.n == 1 &&
    P.y ^ 2 == P.x ^ 3 + a * P.x + Fin.ofNat c.n c.b &&
    (c.n : Int) + 1 - c.trace == (c.s * c.r : Nat) &&
    0 < c.s && 4 * c.n < (c.r - 1) ^ 2 &&
    Q.z * R.z * Fin.ofNat c.n c.zInv == 1 &&
    R.x * Q.z ^ 2 == Q.x * R.z ^ 2 &&
    R.y * Q.z ^ 3 + Q.y * R.z ^ 3 == 0
  else false

private def bezout : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (0, 1)
  | fuel + 1, a, b =>
    if a = 0 then (0, 1)
    else
      let (u, v) := bezout fuel (b % a) a
      (v - (b / a : Nat) * u, u)

private theorem bezout_spec (fuel a b : Nat) (hf : a ≤ fuel) :
    (a : Int) * (bezout fuel a b).1 + (b : Int) * (bezout fuel a b).2 = (a.gcd b : Nat) := by
  induction fuel generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simp [bezout]
  | succ fuel ih =>
    by_cases ha : a = 0
    · subst a
      simp [bezout]
    · have hlt := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      have he := ih (b % a) a (by omega)
      have hmod := congrArg Int.ofNat (Nat.mod_add_div b a)
      change ((b % a + a * (b / a) : Nat) : Int) = (b : Int) at hmod
      rw [Int.natCast_add, Int.natCast_mul] at hmod
      rw [Nat.gcd_rec a b]
      simp only [bezout, ite_eq_right ha]
      rcases hb : bezout fuel (b % a) a with ⟨u, v⟩
      rw [hb] at he
      dsimp only at he ⊢
      grobner

private theorem prime_gcd {p a : Nat} (hp : Prime p) (h : ¬ p ∣ a) : a.gcd p = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro k hka hkp
  have kp := Nat.le_of_dvd (by have := hp.1; omega) hkp
  have hk : 0 < k := by
    by_cases hz : k = 0
    · subst k
      have := Nat.eq_zero_of_zero_dvd hkp
      have := hp.1
      omega
    · omega
  by_cases he : k = p
  · subst k
    exact False.elim (h hka)
  · by_cases h₁ : k = 1
    · exact h₁
    · exact False.elim (hp.2 k (by omega) (by omega) hkp)

open Fin.NatCast Fin.IntCast

private def finInv {p : Nat} [NeZero p] (u : Fin p) : Fin p :=
  Fin.intCast (bezout u.val u.val p).1

private theorem finInv_zero {p : Nat} [NeZero p] : finInv (0 : Fin p) = 0 := by
  change Fin.intCast (bezout 0 0 p).1 = 0
  rfl

private theorem fin_zero_ne_one {p : Nat} [NeZero p] (hp : 1 < p) : (0 : Fin p) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 % p at hv
  rw [Nat.mod_eq_of_lt hp] at hv
  contradiction

private theorem fin_mul_inv {p : Nat} [NeZero p] (hp : Prime p) {u : Fin p} (h : u ≠ 0) :
    u * finInv u = 1 := by
  have hdiv : ¬ p ∣ u.val := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt u.isLt] at hz
    exact h (Fin.ext hz)
  have he := bezout_spec u.val u.val p (Nat.le_refl _)
  rw [prime_gcd hp hdiv] at he
  have hr := congrArg (fun i : Int => (i : Fin p)) he
  simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_one] at hr
  have hself : (p : Fin p) = 0 := Fin.ext (Nat.mod_self p)
  rw [hself, Semiring.zero_mul, AddCommMonoid.add_zero] at hr
  rw [show (u.val : Fin p) = u from Fin.ofNat_val_eq_self u] at hr
  exact hr

private theorem fin_eq_inv {p : Nat} [NeZero p] (hp : Prime p) {u v : Fin p} (h : u * v = 1) :
    u = finInv v := by
  have hv : v ≠ 0 := by
    intro he
    rw [he, Semiring.mul_zero] at h
    exact fin_zero_ne_one hp.1 h
  have hi := fin_mul_inv hp hv
  grobner

private def finZPow {p : Nat} [NeZero p] (u : Fin p) : Int → Fin p
  | .ofNat k => u ^ k
  | .negSucc k => finInv (u ^ (k + 1))

@[instance_reducible] def primeField {p : Nat} [NeZero p] (hp : Prime p) : Field (Fin p) where
  inv := finInv
  div u v := u * finInv v
  zpow := ⟨finZPow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := fin_zero_ne_one hp.1
  inv_zero := finInv_zero
  mul_inv_cancel := fin_mul_inv hp
  zpow_zero u := Fin.pow_zero u
  zpow_succ u k := Fin.pow_succ u k
  zpow_neg u := by
    intro k
    cases k with
    | ofNat k =>
      cases k with
      | zero =>
        change u ^ (0 : Nat) = finInv (u ^ (0 : Nat))
        rw [Fin.pow_zero]
        exact fin_eq_inv hp (Semiring.one_mul 1)
      | succ k => rfl
    | negSucc k =>
      change u ^ (k + 1) = finInv (finInv (u ^ (k + 1)))
      generalize u ^ (k + 1) = x
      by_cases hx : x = 0
      · simp only [hx, finInv_zero]
      · exact fin_eq_inv hp (fin_mul_inv hp hx)

private def reduce {n p : Nat} [NeZero p] (x : Fin n) : Fin p := Fin.ofNat p x.val

@[local simp] private theorem reduce_cast {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x : Nat) : reduce (x : Fin n) = (x : Fin p) :=
  Fin.ext (Nat.mod_mod_of_dvd x hd)

@[local simp] private theorem reduce_add {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x y : Fin n) : reduce (x + y) = (reduce x + reduce y : Fin p) := by
  change reduce ((x.val + y.val : Nat) : Fin n) = _
  rw [reduce_cast hd, Semiring.natCast_add]
  rfl

@[local simp] private theorem reduce_mul {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x y : Fin n) : reduce (x * y) = (reduce x * reduce y : Fin p) := by
  change reduce ((x.val * y.val : Nat) : Fin n) = _
  rw [reduce_cast hd, Semiring.natCast_mul]
  rfl

@[local simp] private theorem reduce_neg {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x : Fin n) : reduce (-x) = (-reduce x : Fin p) := by
  have he := reduce_add hd (-x) x
  rw [AddCommGroup.neg_add_cancel] at he
  change (0 : Fin p) = _ at he
  grobner

@[local simp] private theorem reduce_sub {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x y : Fin n) : reduce (x - y) = (reduce x - reduce y : Fin p) := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.sub_eq_add_neg, reduce_add hd, reduce_neg hd]

@[local simp] private theorem reduce_pow {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x : Fin n) (k : Nat) : reduce (x ^ k) = ((reduce x : Fin p) ^ k) := by
  induction k with
  | zero =>
    simp only [Semiring.pow_zero]
    exact reduce_cast hd 1
  | succ k ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ, reduce_mul hd, ih]

private theorem coprime_nonzero {n p m : Nat} [NeZero p] (hp : 1 < p) (hd : p ∣ n)
    (hg : m.gcd n = 1) : (m : Fin p) ≠ 0 := by
  intro h
  have hm : p ∣ m := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  have h1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hm hd
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

private theorem factor_ge_five {n p : Nat} (hp : Prime p) (hd : p ∣ n)
    (hg : n.gcd 6 = 1) : 5 ≤ p := by
  have hn : ¬ p ∣ 6 := by
    intro h
    have h1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hd h
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hp.1
    omega
  rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by have := hp.1; omega) with
    rfl | rfl | rfl | h
  · exact False.elim (hn (by decide))
  · exact False.elim (hn (by decide))
  · exact False.elim (hp.2 2 (by decide) (by decide) (by decide))
  · exact h

@[local simp] private theorem reduce_ofNat {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (k : Nat) :
    reduce (OfNat.ofNat k : Fin n) = (OfNat.ofNat k : Fin p) :=
  reduce_cast hd k

section ProjectiveSound

variable {F : Type} [Field F] {a b : F}

private def Represents (U : Coordinates F) (T : Point a b) : Prop :=
  ∃ P : Affine a b, T = some P ∧ U.x = P.x * U.z ^ 2 ∧ U.y = P.y * U.z ^ 3

private theorem finish_sound {P Q : Affine a b} {m x₁ y₁ x₂ z num den : F}
    (h₂ : (2 : F) ≠ 0) (hn : Q ≠ P.flip) (h : Chord P Q m)
    (hx₁ : x₁ = P.x * z ^ 2) (hy₁ : y₁ = P.y * z ^ 3) (hx₂ : x₂ = Q.x * z ^ 2)
    (hm : num = m * den * z) :
    Represents (finishAdd x₁ y₁ x₂ z num den) (add h₂ (some P) (some Q)) := by
  refine ⟨third h, add_chord h₂ hn h, ?_, ?_⟩
  · simp only [finishAdd, third_x, thirdX, hx₁, hx₂, hm]
    clear h₂ hn h hy₁ hx₁ hx₂ hm
    grobner
  · simp only [finishAdd, third_y, thirdX, lineAt, hx₁, hy₁, hx₂, hm]
    clear h₂ hn h hx₁ hy₁ hx₂ hm
    grobner

private theorem double_sound (h₂ : (2 : F) ≠ 0) {U : Coordinates F} {T : Point a b}
    (hz : (double a U).z ≠ 0) (hU : Represents U T) :
    Represents (double a U) (add h₂ T T) := by
  obtain ⟨P, rfl, hx, hy⟩ := hU
  have hy₀ : P.y ≠ 0 := by
    intro e
    apply hz
    change U.z * (2 * U.y) = 0
    rw [hy, e]
    grobner
  have hn : P ≠ P.flip := by
    intro e
    have e := congrArg Affine.y e
    change P.y = -P.y at e
    have h : 2 * P.y = 0 := by grobner
    exact (Field.of_mul_eq_zero h).elim h₂ hy₀
  have h := Affine.chord h₂ hn
  have hm := h.coeff
  apply finish_sound h₂ hn h hx hy hx
  rw [hx, hy]
  clear hz hx hy hy₀ hn h
  grobner

private theorem secant_sound (h₂ : (2 : F) ≠ 0) {U V : Coordinates F} {T S : Point a b}
    (hz : (secant U V).z ≠ 0) (hU : Represents U T) (hV : Represents V S) :
    Represents (secant U V) (add h₂ T S) := by
  obtain ⟨P, rfl, hx, hy⟩ := hU
  obtain ⟨Q, rfl, hx', hy'⟩ := hV
  have hne : P.x ≠ Q.x := by
    intro e
    apply hz
    change (U.z * V.z) * (V.x * U.z ^ 2 - U.x * V.z ^ 2) = 0
    rw [hx, hx', e]
    grobner
  have hn : Q ≠ P.flip := fun he => hne (congrArg Affine.x he).symm
  have h := Affine.chord h₂ hn
  have hm := h.line
  unfold secant
  apply finish_sound h₂ hn h
  · rw [hx]; clear hx hy hx' hy' hm; grobner
  · rw [hy]; clear hx hy hx' hy' hm; grobner
  · rw [hx']; clear hx hy hx' hy' hm; grobner
  · calc
      _ = (Q.y - P.y) * (U.z * V.z) ^ 3 := by
        rw [hy, hy']
        clear hx hy hx' hy' hm
        grobner
      _ = (P.slope Q) * ((Q.x - P.x) * (U.z * V.z) ^ 2) * (U.z * V.z) := by
        rw [hm]
        clear hx hy hx' hy' hm
        grobner
      _ = _ := by
        congr 2
        rw [hx, hx']
        clear hx hy hx' hy' hm
        grobner

private theorem z_of_double (a : F) {U : Coordinates F} (h : (double a U).z ≠ 0) :
    U.z ≠ 0 := by
  intro hz
  apply h
  change U.z * (2 * U.y) = 0
  rw [hz, Semiring.zero_mul]

private theorem z_of_secant {U V : Coordinates F} (h : (secant U V).z ≠ 0) :
    U.z ≠ 0 := by
  intro hz
  apply h
  change (U.z * V.z) * _ = 0
  rw [hz, Semiring.zero_mul, Semiring.zero_mul]

private theorem multiply_sound (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {U : Coordinates F} {P : Point a b} (hP : Represents U P) (fuel k : Nat)
    (hz : (multiply a U fuel k).z ≠ 0) :
    Represents (multiply a U fuel k) (multiple h₂ P k) := by
  induction fuel generalizing k with
  | zero => exact False.elim (hz rfl)
  | succ fuel ih =>
    unfold multiply at hz ⊢
    by_cases hk : k = 1
    · rw [ite_eq_left hk, hk, multiple_one]
      exact hP
    · rw [ite_eq_right hk] at hz ⊢
      let T := multiply a U fuel (k / 2)
      let D := double a T
      change (if k % 2 = 0 then D else secant D U).z ≠ 0 at hz
      change Represents (if k % 2 = 0 then D else secant D U) _
      by_cases he : k % 2 = 0
      · rw [ite_eq_left he] at hz ⊢
        have ht := double_sound h₂ hz (ih (k / 2) (z_of_double a hz))
        rw [← multiple_add h₂ hd, show k / 2 + k / 2 = k by omega] at ht
        exact ht
      · rw [ite_eq_right he] at hz ⊢
        have hD := z_of_secant hz
        have ht := double_sound h₂ hD (ih (k / 2) (z_of_double a hD))
        rw [← multiple_add h₂ hd] at ht
        have hs := secant_sound h₂ hz ht hP
        rw [show k = k / 2 + k / 2 + 1 by omega, multiple]
        exact hs

end ProjectiveSound

private def reduceCoords {n p : Nat} [NeZero p] (P : Coordinates (Fin n)) :
    Coordinates (Fin p) := ⟨reduce P.x, reduce P.y, reduce P.z⟩

private theorem reduce_finish {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (x₁ y₁ x₂ z num den : Fin n) :
    reduceCoords (finishAdd x₁ y₁ x₂ z num den) =
      finishAdd (reduce x₁ : Fin p) (reduce y₁) (reduce x₂) (reduce z) (reduce num) (reduce den) := by
  simp only [reduceCoords, finishAdd, reduce_mul hd, reduce_sub hd, reduce_add hd]

private theorem reduce_double {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (a : Fin n) (P : Coordinates (Fin n)) :
    reduceCoords (double a P) = double (reduce a : Fin p) (reduceCoords P) := by
  simp only [double, reduce_finish hd, reduce_mul hd, reduce_add hd, reduce_pow hd, reduce_ofNat hd]
  rfl

private theorem reduce_secant {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (P Q : Coordinates (Fin n)) : reduceCoords (secant P Q) =
      (secant (reduceCoords P) (reduceCoords Q) : Coordinates (Fin p)) := by
  simp only [secant, reduce_finish hd, reduce_mul hd, reduce_sub hd, reduce_pow hd]
  rfl

private theorem reduce_multiply {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (a : Fin n) (P : Coordinates (Fin n)) (fuel k : Nat) :
    reduceCoords (multiply a P fuel k) =
      multiply (reduce a : Fin p) (reduceCoords P) fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    by_cases hk : k = 1
    · simp [multiply, hk]
    · by_cases he : k % 2 = 0
      · simp only [multiply, ite_eq_right hk, ite_eq_left he, reduce_double hd, ih]
      · simp only [multiply, ite_eq_right hk, ite_eq_right he, reduce_secant hd, reduce_double hd, ih]

private theorem unit_reduce_nonzero {n p : Nat} [NeZero n] [NeZero p] (hp : 1 < p)
    (hd : p ∣ n) {u v : Fin n} (h : u * v = 1) : (reduce u : Fin p) ≠ 0 := by
  have h := congrArg (reduce (p := p)) h
  simp only [reduce_mul hd, reduce_ofNat hd] at h
  intro hz
  rw [hz, Semiring.zero_mul] at h
  exact fin_zero_ne_one hp h

theorem Step.sound {c : Step} (hc : c.check = true) (hr : Prime c.r) : Prime c.n := by
  unfold Step.check at hc
  split at hc
  · rename_i hn
    letI : NeZero c.n := ⟨by omega⟩
    let a : Fin c.n := Fin.ofNat c.n c.a
    let b : Fin c.n := Fin.ofNat c.n c.b
    let P : Coordinates (Fin c.n) := ⟨Fin.ofNat c.n c.x, Fin.ofNat c.n c.y, 1⟩
    let Q := multiply a P (c.s.log2 + 1) c.s
    let R := multiply a Q ((c.r - 1).log2 + 1) (c.r - 1)
    simp only [multiplyWith_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, _⟩, _⟩, hd⟩, hP⟩, _⟩, _⟩, hlarge⟩, hz⟩, hx⟩, hy⟩ := hc
    change P.y ^ 2 = P.x ^ 3 + a * P.x + b at hP
    change Q.z * R.z * Fin.ofNat c.n c.zInv = 1 at hz
    change R.x * Q.z ^ 2 = Q.x * R.z ^ 2 at hx
    change R.y * Q.z ^ 3 + Q.y * R.z ^ 3 = 0 at hy
    apply prime_of_large_factors (by omega)
    intro p hp hpn
    letI : NeZero p := ⟨by have := hp.1; omega⟩
    letI := primeField hp
    let A : Fin p := reduce a
    let B : Fin p := reduce b
    have hp₅ := factor_ge_five hp hpn hg
    have h₂ : (2 : Fin p) ≠ 0 := by
      intro he
      have he := congrArg Fin.val he
      change 2 % p = 0 at he
      rw [Nat.mod_eq_of_lt (by omega : 2 < p)] at he
      contradiction
    have hdisc : 4*A^3 + 27*B^2 ≠ 0 := by
      have h := coprime_nonzero hp.1 hpn hd
      change (4*A^3 + 27*B^2 : Fin p) ≠ 0
      have hA : A = (c.a : Fin p) := reduce_cast hpn c.a
      have hB : B = (c.b : Fin p) := reduce_cast hpn c.b
      rw [hA, hB, ← Semiring.natCast_pow, ← Semiring.natCast_pow]
      change ((4 : Nat) : Fin p) * ((c.a ^ 3 : Nat) : Fin p) +
        ((27 : Nat) : Fin p) * ((c.b ^ 2 : Nat) : Fin p) ≠ 0
      rw [← Semiring.natCast_mul, ← Semiring.natCast_mul, ← Semiring.natCast_add]
      exact h
    let U : Coordinates (Fin p) := reduceCoords P
    let V : Coordinates (Fin p) := reduceCoords Q
    let W : Coordinates (Fin p) := reduceCoords R
    have hUz : U.z = 1 := reduce_ofNat hpn 1
    have hU : U.y ^ 2 = U.x ^ 3 + A * U.x + B := by
      change (reduce P.y : Fin p) ^ 2 = reduce P.x ^ 3 + reduce a * reduce P.x + reduce b
      simpa only [reduce_pow hpn, reduce_add hpn, reduce_mul hpn] using
        congrArg (reduce (p := p)) hP
    let T : Affine A B := ⟨U.x, U.y, hU⟩
    have hT : Represents U (some T) := by
      refine ⟨T, rfl, ?_, ?_⟩ <;>
        simp only [T, hUz] <;> grobner
    have hV : V = multiply A U (c.s.log2 + 1) c.s := reduce_multiply hpn _ _ _ _
    have hW : W = multiply A V ((c.r - 1).log2 + 1) (c.r - 1) := reduce_multiply hpn _ _ _ _
    have hVWz : V.z * W.z ≠ 0 := by
      change (reduce Q.z : Fin p) * reduce R.z ≠ 0
      rw [← reduce_mul hpn]
      exact unit_reduce_nonzero hp.1 hpn hz
    have hVz : V.z ≠ 0 := fun hz => hVWz (by rw [hz, Semiring.zero_mul])
    have hWz : W.z ≠ 0 := fun hz => hVWz (by rw [hz, Semiring.mul_zero])
    obtain ⟨G, _, hGx, hGy⟩ :=
      multiply_sound h₂ hdisc hT _ _ (hV ▸ hVz)
    have hGx' : V.x = G.x * V.z ^ 2 := hV.symm ▸ hGx
    have hGy' : V.y = G.y * V.z ^ 3 := hV.symm ▸ hGy
    have hG : Represents V (some G) := ⟨G, rfl, hGx', hGy'⟩
    obtain ⟨H, hH, hHx, hHy⟩ :=
      multiply_sound h₂ hdisc hG _ _ (hW ▸ hWz)
    have hHx' : W.x = H.x * W.z ^ 2 := hW.symm ▸ hHx
    have hHy' : W.y = H.y * W.z ^ 3 := hW.symm ▸ hHy
    have hx' : W.x * V.z ^ 2 = V.x * W.z ^ 2 := by
      change reduce R.x * (reduce Q.z : Fin p) ^ 2 = reduce Q.x * reduce R.z ^ 2
      simpa only [reduce_mul hpn, reduce_pow hpn] using congrArg (reduce (p := p)) hx
    have hy' : W.y * V.z ^ 3 + V.y * W.z ^ 3 = 0 := by
      change reduce R.y * (reduce Q.z : Fin p) ^ 3 + reduce Q.y * reduce R.z ^ 3 = 0
      simpa only [reduce_add hpn, reduce_mul hpn, reduce_pow hpn, reduce_ofNat hpn] using
        congrArg (reduce (p := p)) hy
    have hz₂ : V.z ^ 2 * W.z ^ 2 ≠ 0 :=
      mul_ne₀ (fun h => hVz (Field.of_pow_eq_zero _ _ h))
        (fun h => hWz (Field.of_pow_eq_zero _ _ h))
    have hz₃ : V.z ^ 3 * W.z ^ 3 ≠ 0 :=
      mul_ne₀ (fun h => hVz (Field.of_pow_eq_zero _ _ h))
        (fun h => hWz (Field.of_pow_eq_zero _ _ h))
    have hneg : H = G.flip := by
      apply Affine.ext
      · rw [Affine.flip_x]
        apply mul_cancel₀ hz₂
        rw [hHx', hGx'] at hx'
        clear hGy hHy hGy' hHy' hy'
        grobner
      · rw [Affine.flip_y]
        apply mul_cancel₀ hz₃
        rw [hHy', hGy'] at hy'
        clear hGx hHx hGx' hHx' hx'
        grobner
    have htor : multiple h₂ (some G) c.r = none := by
      have hr' := hr.1
      conv => lhs; arg 3; rw [show c.r = (c.r - 1) + 1 by omega]
      rw [multiple, hH, hneg]
      simpa [opp] using add_opp h₂ (some G.flip)
    have hbound := order_bound h₂ hdisc Fin.val Fin.isLt Fin.ext hr htor
    have hsquare : (c.r - 1)^2 ≤ (2*p)^2 := Nat.pow_le_pow_left (by omega) 2
    have he : (2*p)^2 = 4*(p*p) := by grobner
    rw [he] at hsquare
    omega
  · contradiction

/-! Lucas certificates close the ECPP chains at their terminal primes. -/

private theorem prime_dvd_mul {q a b : Nat} (hq : Prime q) (hd : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  by_cases h : q ∣ b
  · exact Or.inr h
  · have hg : q.gcd b = 1 := by
      have h₁ := Nat.gcd_dvd_left q b
      have h₂ := Nat.gcd_dvd_right q b
      have hp := Nat.gcd_pos_of_pos_left b (Nat.zero_lt_of_lt hq.1)
      have hl := Nat.le_of_dvd (by have := hq.1; omega) h₁
      by_cases eq : q.gcd b = q
      · rw [eq] at h₂
        contradiction
      · apply Classical.byContradiction
        intro ne
        exact hq.2 _ (by omega) (by omega) h₁
    exact Or.inl (by simpa [hg] using Nat.dvd_mul_gcd_iff_dvd_mul.mpr hd)

private theorem factor_mem {q : Nat} (hq : Prime q) (fs : List Nat)
    (hf : ∀ f ∈ fs, Prime f) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => have := Nat.le_of_dvd (by decide : 0 < 1) hd; have := hq.1; omega
  | cons a fs ih =>
    rcases prime_dvd_mul hq hd with ha | ht
    · have hp := hf a (by simp)
      have hl := Nat.le_of_dvd (by have := hp.1; omega) ha
      have : q = a := by
        apply Classical.byContradiction
        intro ne
        exact hp.2 _ hq.1 (by omega) ha
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun f hf' => hf f (by simp [hf'])) ht)

open Lean.Grind

theorem pow_times {α : Type} [Semiring α] (x : α) (a b : Nat) :
    x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => simp [Semiring.pow_zero]
  | succ b ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

private theorem leastPeriod {P : Nat → Prop} {e : Nat} (he : P e) :
    ∃ t, P t ∧ ∀ i, P i → t ≤ i := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases h : ∃ i, i < e ∧ P i
    · obtain ⟨i, hi, hp⟩ := h
      exact ih i hi hp
    · exact ⟨e, he, fun i hp => by
        by_cases hi : i < e
        · exact False.elim (h ⟨i, hi, hp⟩)
        · omega⟩

private theorem period_dvd {n : Nat} [NeZero n] {g : Fin n} {t : Nat}
    (ht : 0 < t) (hperiod : g ^ t = 1)
    (hmin : ∀ i, 0 < i ∧ g ^ i = 1 → t ≤ i) {e : Nat} (he : g ^ e = 1) : t ∣ e := by
  have eq := Nat.mod_add_div e t
  have hrem : g ^ (e % t) = 1 := by
    calc
      _ = g ^ (e % t + t * (e / t)) := by
        rw [Semiring.pow_add, pow_times, hperiod, Semiring.one_pow, Semiring.mul_one]
      _ = 1 := by rw [eq, he]
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : e % t = 0
  · exact hz
  · have := hmin _ ⟨by omega, hrem⟩
    have := Nat.mod_lt e ht
    omega

private def Fermat (n : Nat) [NeZero n] := ∀ x : Fin n, x ≠ 0 → x ^ (n-1) = 1

private theorem lucasFermat {n : Nat} [NeZero n] (hn : 1 < n) (g : Fin n)
    (fs : List Nat) (hf : ∀ f ∈ fs, Prime f) (hprod : fs.prod = n-1)
    (hg : g ^ (n-1) = 1) (hchecks : ∀ q ∈ fs, g ^ ((n-1)/q) ≠ 1) : Fermat n := by
  let e := n-1
  have he : 0 < e := by dsimp [e]; omega
  obtain ⟨t, ⟨ht, hp⟩, hm⟩ := leastPeriod (P := fun t => 0 < t ∧ g ^ t = 1) ⟨he, hg⟩
  obtain ⟨u, hu⟩ := period_dvd ht hp hm hg
  have hte : t = e := by
    by_cases h : 1 < u
    · obtain ⟨q, hq, v, hv⟩ := primeFactor h
      have eq : e = (t*v)*q := by dsimp [e]; rw [hu, hv]; grind only
      have hqe : q ∣ fs.prod := ⟨t*v, by rw [hprod]; exact eq.trans (Nat.mul_comm ..)⟩
      have bad := hchecks q (factor_mem hq fs hf hqe)
      change g ^ (e / q) ≠ 1 at bad
      rw [eq, Nat.mul_div_cancel _ (Nat.zero_lt_of_lt hq.1), pow_times, hp, Semiring.one_pow] at bad
      contradiction
    · change e = t * u at hu
      rcases u with _ | u
      · simp at hu; omega
      · have : u = 0 := by omega
        simpa [this] using hu.symm
  subst t
  let powers := (List.range e).map (fun i => (g ^ i).val)
  have distinct : powers.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    simp only [powers, List.length_map, List.length_range] at hi hj
    simp only [powers, List.getElem_map, List.getElem_range] at eq
    have eq' := congrArg (· * g ^ (e-i)) (Fin.ext eq)
    rw [← Semiring.pow_add, ← Semiring.pow_add,
      show i+(e-i) = e by omega, show j+(e-i) = (j-i)+e by omega,
      Semiring.pow_add, hp, Semiring.mul_one] at eq'
    have := hm (j-i) ⟨by omega, eq'.symm⟩
    omega
  have oneval : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
  have nz : 0 ∉ powers := by
    intro hz
    obtain ⟨i, hi, hzero⟩ := List.mem_map.mp hz
    have hi' := List.mem_range.mp hi
    have hz' : g ^ i = 0 := Fin.ext hzero
    have eq : (1 : Fin n) = 0 := by
      calc
        _ = g ^ (i+(e-i)) := by rw [show i+(e-i) = e by omega, hp]
        _ = 0 := by rw [Semiring.pow_add, hz', Semiring.zero_mul]
    have := congrArg Fin.val eq
    rw [oneval] at this
    contradiction
  intro x hx
  have mem : x.val ∈ powers := by
    apply Classical.byContradiction
    intro h
    have hnodup : (x.val :: 0 :: powers).Nodup := by
      simp [List.nodup_cons, distinct, nz, h, show x.val ≠ 0 from fun h => hx (Fin.ext h)]
    have sublist : x.val :: 0 :: powers ⊆ List.range n := by
      intro a ha
      apply List.mem_range.mpr
      rcases List.mem_cons.mp ha with rfl | ha
      · exact x.isLt
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact Fin.isLt _
    have := hnodup.length_le_of_subset sublist
    simp [powers, e] at this
    omega
  obtain ⟨i, _, hi⟩ := List.mem_map.mp mem
  rw [← Fin.ext hi, ← pow_times, Nat.mul_comm, pow_times, hg, Semiring.one_pow]

private theorem prime_of_fermat {n : Nat} [NeZero n] (hn : 1 < n) (hf : Fermat n) : Prime n := by
  refine ⟨hn, fun k hk hkn hd => ?_⟩
  let x : Fin n := ⟨k, hkn⟩
  have hx : x ≠ 0 := fun h => by have := congrArg Fin.val h; change k = 0 at this; omega
  have eq := congrArg Fin.val (hf x hx)
  rw [Fin.val_pow] at eq
  change k ^ (n-1) % n = 1 % n at eq
  rw [Nat.mod_eq_of_lt hn] at eq
  have hmod := congrArg (· % k) eq
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_eq_of_lt hk] at hmod
  rw [show n-1 = (n-2)+1 by omega, Nat.pow_succ, Nat.mul_mod_left] at hmod
  contradiction

private structure Node where
  n : Nat
  g : Nat
  fs : List Nat

private def Node.check (c : Node) (known : List Nat) : Bool :=
  1 < c.n && c.g < c.n && c.fs.prod == c.n-1 &&
  Nat.powMod c.g (c.n-1) c.n == 1 &&
  c.fs.all (fun f => known.contains f && Nat.powMod c.g ((c.n-1)/f) c.n != 1)

private theorem Node.sound {c : Node} {known : List Nat} (ok : c.check known)
    (hk : ∀ f ∈ known, Prime f) :
    ∃ hn : NeZero c.n, @Fermat c.n hn ∧ Prime c.n := by
  simp only [Node.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hn, hgn⟩, hprod⟩, hg⟩, hs⟩ := ok
  letI : NeZero c.n := ⟨by omega⟩
  have oneval : (1 : Fin c.n).val = 1 := Nat.mod_eq_of_lt hn
  have hfer := lucasFermat hn (⟨c.g, hgn⟩ : Fin c.n) c.fs
    (fun f hf => hk f (hs f hf).1) hprod
    (Fin.ext (hg.trans oneval.symm))
    (fun q hq he => (hs q hq).2 ((congrArg Fin.val he).trans oneval))
  exact ⟨inferInstance, hfer, prime_of_fermat hn hfer⟩

private def checkLucas (known : List Nat) : List Node → Bool
  | [] => true
  | c :: cs => c.check known && checkLucas (c.n :: known) cs

private theorem chain_sound {known : List Nat} (hk : ∀ f ∈ known, Prime f) (cs : List Node)
    (ok : checkLucas known cs) (c : Node) (hc : c ∈ cs) :
    ∃ hn : NeZero c.n, @Fermat c.n hn ∧ Prime c.n := by
  induction cs generalizing known with
  | nil => simp at hc
  | cons a cs ih =>
    simp only [checkLucas, Bool.and_eq_true] at ok
    obtain ⟨ha, ht⟩ := ok
    have hs := Node.sound ha hk
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hs
    · exact ih (fun f h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hs.choose_spec.2
        · exact hk _ h) ht hc

private def baseCertificate : List Node := [
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨1999, 3, [2, 3, 3, 3, 37]⟩,
  ⟨475763, 2, [2, 7, 17, 1999]⟩,
  ⟨12369839, 11, [2, 13, 475763]⟩,
  ⟨24739679, 19, [2, 12369839]⟩,
  ⟨4156266073, 5, [2, 2, 2, 3, 7, 24739679]⟩,
  ⟨256657742539897, 7, [2, 2, 2, 3, 31, 83, 4156266073]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨2441, 6, [2, 2, 2, 5, 61]⟩,
  ⟨41921177453, 2, [2, 2, 7, 11, 11, 37, 137, 2441]⟩,
  ⟨2265252744850309, 2, [2, 2, 3, 3, 19, 79, 41921177453]⟩]

private theorem baseCertificate_ok : checkLucas [2] baseCertificate = true := by
  decide +kernel

private theorem base_prime {c : Node} (hc : c ∈ baseCertificate) : Prime c.n := by
  have known : ∀ f ∈ ([2] : List Nat), Prime f := by
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    exact ⟨by decide, fun k hk hl _ => by omega⟩
  exact (chain_sound known baseCertificate baseCertificate_ok c hc).choose_spec.2

/-- Check that every successive elliptic-curve witness proves the modulus in
the preceding link, ending at a previously certified prime. -/
def checkChain (n stop : Nat) : List Step → Bool
  | [] => n == stop
  | c :: cs => n == c.n && c.check && checkChain c.r stop cs

theorem checkChain_sound {n stop : Nat} {cs : List Step}
    (h : checkChain n stop cs = true) (hp : Prime stop) : Prime n := by
  induction cs generalizing n with
  | nil =>
    have he : n = stop := by simpa [checkChain] using h
    exact he ▸ hp
  | cons c cs ih =>
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hc⟩, ht⟩ := h
    exact Step.sound hc (ih ht)

/-- The PARI ECPP links for `n` from `spec/solidus416_cert.json`.
The coefficients `b` and Jacobian denominator inverses are derived from the
recorded points and checked in the kernel. -/
private def nCertificate : List Step := [
  ⟨n,
    3391094784,
    8375434071410593887617717517575933126810687883643444599533666419410700028326360871733279597135922951561906923688854352614535,
    1290566778873188089071599353537204503570667454793321332127946607371230973882473039154412918837063103402230812950618826350488,
    10633741337958550393753838135850929109529574319107068393848891975464609862190574421536938692225626850610023142037957825699056,
    69, 613153362356172613520617097305758645637940575503101420785761192748776022654577807979681171056021325540022397282067557722721,
    21158386264037810868909544537907589643691668156477162241735054358695120930794128232896826190025276250349999257979986483229183, 410615967293129594299155891014682510181514410252286877717606441⟩,
  ⟨613153362356172613520617097305758645637940575503101420785761192748776022654577807979681171056021325540022397282067557722721,
    433180138456988273554479191509588060453174450136065290959367851182285746986154747369228819936864486322279776011558681848475,
    185974195354028237440780210069856226159349706362024331112489394174584402444677965184188055627554987333711690488100028494513,
    355723555213864232704728759605575206505279780226680669215193807382319900334963222317381359403131689255237272036448806415661,
    68524190416795312901159889881517891030430600256146763800383961295684189116057562602270641099541920747476249452256860442912,
    3, 204384454118724204506872365768586215212646858501033806928587073366827657441201732458592334455622210985863077247472689901729,
    324764583275260376049977669555063968906892728474253182115634905922208798880282024424823547559453884280497628582438658632960, (-27351706949669027389396095832310845307417566834460350511982465)⟩,
  ⟨204384454118724204506872365768586215212646858501033806928587073366827657441201732458592334455622210985863077247472689901729,
    116900674815078387035351218635903406136490199421062567844541572441327300996672447255572261404613514779232096885434312046095,
    0,
    170839200170141059073896804623168416186297539785788986701186641180074366453197848870708759075446527926755257745002676439942,
    38665412600793877999076179733290564652252127961924969703553431888183101467695695329420457283908627364141601344652449542740,
    1016698, 201027693689496983870207638618927366054272614386016109925058439108003040646541961466075453436587110874817475683376433,
    187472706798279745637921239930994001264958009507141101202733429987565063515019929304279739265062755368421941681404811130208, 8442599182021943813319956353097550968533657899355135237223496⟩,
  ⟨201027693689496983870207638618927366054272614386016109925058439108003040646541961466075453436587110874817475683376433,
    4546424223782979629678954593365260439767308334779066716703636791283981484965534107085685103124629893633888804846709,
    136104121573291761667437336219209059157411550909255837942089604773676678881139090910865935923540514901783952801105443,
    194368492661863354547071393453605102029946476552493729881217532503404354287062581570112185416834421712595303375613229,
    43851744159964012172789377251202985696689449850455794564451663892331430665828693660413136603608751860332357813241162,
    177600, 1131912689693113647917835803034500934990273729650991609938497270989546069077398409152325207838627052585465540951,
    73177378806361387556125626963419283821814854553222029347595796333208990571316806805819595192338311085639710309963766, (-18676219740341221603995999377503475553053664361204389521166)⟩,
  ⟨1131912689693113647917835803034500934990273729650991609938497270989546069077398409152325207838627052585465540951,
    0,
    495088759336134875196065367980121875878221573569882234706544679949728592913476349139435011239723699270352834969,
    707164264177021797142859459596003866162480473394786421629179430400972871713844145267923695027185223936399094618,
    436026084250582059370718196209852657255424008122703862921189612611622641941633661243033292687894984091455025680,
    332027477973, 3409093417819952751618269760577449010186635375178288000392143782079030808119895895646822899949766427,
    279757763440578597588179262483663493294193735994439886604939375786237705490621816427188442016970478953105019656, (-59555463976948244710818714882603389161876002561771871519)⟩,
  ⟨3409093417819952751618269760577449010186635375178288000392143782079030808119895895646822899949766427,
    0,
    143284092280867957161829779963504195298517667186875660644666870606808143190793827393213309371691125,
    2333058476466626077022862080425368144273345271338070409947625191483195865062138585014672517611938097,
    300566077920405843133810532863238391389033674567545663654727889868323216189049029381038815588282404,
    3163537, 1077620845850689513547105584849315500399279469523567939656096364917344973243441904969799018907,
    2865136703502961851156826832349550419758583134384886031610366063261483973891933793732713055539335527, 108451276315656097508043500257421924379821073772369⟩,
  ⟨1077620845850689513547105584849315500399279469523567939656096364917344973243441904969799018907,
    0,
    1,
    812906659024959600116419793706372185523038397409956290979893161205508422616310234332034411056,
    354771172585422061913861048456467013754433908222379141450839333821557925658295101971646669346,
    10093634964252, 106762415092999928003307729188895794571918474743903172454780354157548345839839737,
    1067648623900323944667825616209298863897959864816623674118473743068562012626410173444830862573, 58832476700540073793807575906369408278394937184⟩,
  ⟨106762415092999928003307729188895794571918474743903172454780354157548345839839737,
    0,
    74175787311472564936591211810944832011118057530235033621646702394980487821600576,
    88852089031918662513512031094977868554928229150397821742177361717378486916415613,
    44986428748040327350985350401969950513178675077080574255920509853649130271470700,
    3351, 31859867231572643391019913216620648932239025428518007574919105721865829868083,
    63814993702425708430897851530208761384625381101230837117537303455128613318105252, (-14499467060670928773569116424050048106395)⟩,
  ⟨31859867231572643391019913216620648932239025428518007574919105721865829868083,
    0,
    25216710946922371080273430960201948804031152027244615785893779189123884017304,
    31120535987596528787543654099550989366369335255403568395040253315362187572795,
    9369970751401686751646564491199543364000154170786524301066212802949859371890,
    127983, 248938274861291291742027560040166654414465822418580982453059521178137353,
    16604901571178884806979333409347814856273672243768973896648230373521763874588, 312446077920757697629189022924277019085⟩,
  ⟨248938274861291291742027560040166654414465822418580982453059521178137353,
    248938274861291291742027560040166654414465822418580982453059521027609353,
    629407744000,
    22979860616634215918216652688124591473636435478312355614896934668809140,
    115058750923164972035446492944896660951041547199755930009983266272099987,
    117296, 2122308304301010194226807052586334191274919008666316698971987316419,
    159859623180661088385900248199113646529938330827559480636030448896251435, (-885317077621943301069558703088545670)⟩,
  ⟨2122308304301010194226807052586334191274919008666316698971987316419,
    2122308304301010194226807052586334191274919008666316698971836788419,
    629407744000,
    1211427648737980331134611648219696647184492143097953222361716164152,
    152908930115394813464718294690660664022043001932769379717617055526,
    56694, 37434442874043288429583501827112802053171159203487265047769747,
    1004447130523415038260258569742794500845326786141374617606530125850, 991672433308783809694353729280002⟩,
  ⟨37434442874043288429583501827112802053171159203487265047769747,
    37434442874043288429583501827112802053171159203487264996101872,
    175774110750,
    27675320729986804275708016573547026870361499572438881358902720,
    15500047842622285533214195847375945591515882539289919852347730,
    2141584, 17479792001641443169907648650309347232997340560529386591,
    2601298286666430173242567407074490371693463859591350572952131, (-11291031460217383493500805330396)⟩,
  ⟨17479792001641443169907648650309347232997340560529386591,
    17479792001641443169907648650309347232997340560477718716,
    175774110750,
    11450054123331660774828377154842606349204483957685269349,
    5143632627728398683452828945446534810877858507696798277,
    2097219032475368, 8334747935703155831940929507346119433763,
    10697624702945252621187175745775132933243254313565879772, 6214585967116403480124336808⟩,
  ⟨8334747935703155831940929507346119433763,
    8334747935703155831940929507345968905763,
    8334747935703155831940929506716711689763,
    7942740800270083963406533790575750842913,
    913126424087129948751560758558419461143,
    793122818, 10508773353313302142160058886067,
    6654079656974723826983227273084435072461, 65506996582719456958⟩,
  ⟨10508773353313302142160058886067,
    10508773353313302142156667791283,
    77986137112576,
    1055183450684007977838095114136,
    1277859742666344654912365169782,
    1005, 10456490898819200581137646867,
    10208160675395406377980631232101, 5558116723784733⟩,
  ⟨10456490898819200581137646867,
    0,
    1,
    9249280050247750181821915379,
    1211518225444842066437485742,
    64514532, 162079621050640254067,
    7849376777616364436018044300, (-203710355954776)⟩,
  ⟨162079621050640254067,
    0,
    49220741628946247852,
    17261323542481979200,
    37297650955822961823,
    631501, 256657742539897,
    108470641315795278991, (-21047241329)⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment0 :
    checkChain n nCertificate[2].n (nCertificate.take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment2 :
    checkChain nCertificate[2].n nCertificate[4].n ((nCertificate.drop 2).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment4 :
    checkChain nCertificate[4].n nCertificate[6].n ((nCertificate.drop 4).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment6 :
    checkChain nCertificate[6].n nCertificate[8].n ((nCertificate.drop 6).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment8 :
    checkChain nCertificate[8].n nCertificate[10].n ((nCertificate.drop 8).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment10 :
    checkChain nCertificate[10].n nCertificate[12].n ((nCertificate.drop 10).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment12 :
    checkChain nCertificate[12].n nCertificate[14].n ((nCertificate.drop 12).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment14 :
    checkChain nCertificate[14].n nCertificate[16].n ((nCertificate.drop 14).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nSegment16 :
    checkChain nCertificate[16].n 256657742539897 (nCertificate.drop 16) = true := by decide +kernel

theorem nCertified : Prime n := by
  apply checkChain_sound nSegment0
  apply checkChain_sound nSegment2
  apply checkChain_sound nSegment4
  apply checkChain_sound nSegment6
  apply checkChain_sound nSegment8
  apply checkChain_sound nSegment10
  apply checkChain_sound nSegment12
  apply checkChain_sound nSegment14
  apply checkChain_sound nSegment16
  exact base_prime (List.getElem_mem (l := baseCertificate) (n := 14) (by decide))

/-- The PARI ECPP links for `nL` from `spec/liquidus416_cert.json`.
The coefficients `b` and Jacobian denominator inverses are derived from the
recorded points and checked in the kernel. -/
private def nLCertificate : List Step := [
  ⟨nL,
    0,
    5114328386912160700516100415646540028413527752649653955743934702007857504584968261518200442937541217745691904856248396284559,
    3932512804518506708620510220571782669180308954721474713789702803038990411240249980872943811552046665367036888385348918383550,
    1628528379855637385668692317527175806717240392498426508342043956843436139855251691579703722293028644088844725612290070476127,
    51601081863, 204974297413481684916561163622367764565844930789421334744591277838667937747872489607282093647160247739533240327107,
    8703197706555873317909141531454026916170437830403294060849461997633019304647772011228781410175371660239844670720159789819625, (-71942375316638925498860418333075020270389400470243903561901287)⟩,
  ⟨204974297413481684916561163622367764565844930789421334744591277838667937747872489607282093647160247739533240327107,
    202634737018008406506286464372309565533778056963810725602464789603929257015686745534921924884719034517106052846447,
    183258254278202517755514375617706872167739242830341324772430519798058036906798669356328115609442226016323863218758,
    157218647914295901387440491942161474323183187735823697317001736051784850430296361603290510411110329976141813346637,
    81780868252198984128872315167235452783001564560134777528016494544451139148198602434930637334600772497424468698408,
    761251, 269259807098423102126054564949494666760168368631924732768546791231355153365379636554429868487591611296981959,
    198039052612199093046297160808826766108443087501861305745080983298071230312519518047122757636598305283053058895312, (-197735532992404106676124099414198168887353951905572943601)⟩,
  ⟨269259807098423102126054564949494666760168368631924732768546791231355153365379636554429868487591611296981959,
    60037430846326588425239913678073498746496303536873731901040725995644076970126806460929105867305894128540741,
    115193287712691885098383733411132661105956069180938061878399510659508106122018800775647279679175241916742928,
    258788875572337728564240010547677722905058563194900676361747980281912747523299915342944325416728269899113456,
    69656575098171324307690365355044884930953592719372598469562952031075427405790645984655105873786362504918213,
    2, 134629903549211551063027282474747333380084184315962366628821234423993867083743892888495952171289051273347143,
    27270539091598971095690760952136188088031889745623777463431429306199782892854062907796158428869686837644262, (-489095677616632580802108149222562035854986491249712326)⟩,
  ⟨134629903549211551063027282474747333380084184315962366628821234423993867083743892888495952171289051273347143,
    134629903549211551063027282474747333380084184315962366628821234423993867083743892888430950459306994178179143,
    6378745995050415640528904257536000,
    79649669341538500382545027162738849555454857449826342654142311706705194414082528824491753229948227121072054,
    12260961548114864402304430632983455898233996720722982576588413725406787658288334254001194526547431967826378,
    23, 5853474067357023959262055759771623190438442796346189859765561569924278447821409236817737298052368931813727,
    51015858210719744181745855809554446378583452730601091384519306182442069681966349761927181925276467898612437, (-145786681684264537216148519558312005683915434158368577)⟩,
  ⟨5853474067357023959262055759771623190438442796346189859765561569924278447821409236817737298052368931813727,
    5853474067357023959262055759771623190438442796346189859765561569924278447821409236817737298052365540718943,
    77986137112576,
    4283973848833328312717129247643617674311467949920317916025875128663952243971243939476835501087073833923508,
    2033349146180333514526612826549182614741585364456680212232910165624560992882099471603659989795967624314778,
    324, 18066277985669827034759431357319824661847045667735153926203098140406973318483124475360971051691882676479,
    5143611094233604487373970361571135964120318229127783317070022910413259130187264916603515355400481634247097, (-12324242227567580907367123093199217322695801055365468)⟩,
  ⟨18066277985669827034759431357319824661847045667735153926203098140406973318483124475360971051691882676479,
    0,
    479390553979405706231110901992693908190538135335522812287618902722429632149599773853366477037520880688,
    4231710230433561870465663001863731895240549558142287119461625786086936562723874513059977616177212752502,
    7406984598192981564727505558928517845195152676666746653030639388758111154940328223253248371449921816030,
    42666913820001, 423425937528223212110022330509109098707166267659441731722276263726254283496185976029909483,
    13942935482027286289887843798291473047733715853185690764011710170844539931468042170510111654432710613193, (-6716770482819964432543118217116883258787845902293003)⟩,
  ⟨423425937528223212110022330509109098707166267659441731722276263726254283496185976029909483,
    423425937528223212110022330509109098707166267659441731722276263726254283496185975879381483,
    629407744000,
    59903606755242166497615075507963916746891643871772385654503612426669624398298030783429519,
    146131925455563231697970929259060371292734445735329409014001050741342862088547173978654946,
    2, 211712968764111606055011165254554549353583133436708542707164101354189696592423138106832537,
    55618735053032217081373873599013073320650389594600340922532333675933426754347792263708146, 786024646307948061017874890311339699816244410⟩,
  ⟨211712968764111606055011165254554549353583133436708542707164101354189696592423138106832537,
    108314712776542068747315077455678916393800862840378774208285083514077825116886727112329977,
    193422286647047801015182069443557120863807387465014281949433435323221718369562821390067379,
    93080682475260415654475607880597721850794150627304870719819368348395895234669323586486067,
    29223890596588693111131279717403285373118825462679939509265628630372517078897061871627256,
    1980902, 106877053364634699775663392360931812554878097780760134791129513507702855464847146661,
    122654996492362369547301822391219803338089766219147405866176317920528716724252253639344430, (-213394769820853934212245905203603504408235684)⟩,
  ⟨106877053364634699775663392360931812554878097780760134791129513507702855464847146661,
    0,
    76173291129512712151449029946727688311354688014256619039309106012127542630958507432,
    15688659569756558149313686211144317767012433877081240106337443349559852500126207755,
    18432862866247170213087836891149781028937216102269137005799549811234698692309677810,
    138713186287, 770489498694840832581295288034838049851150630718301929724094223301451913,
    21264823265349849765502642876453113012323507851803537893798933134087256457486969496, (-352279365225407000351001452019900694370369)⟩,
  ⟨770489498694840832581295288034838049851150630718301929724094223301451913,
    0,
    226862420340568323127024301318874629426376506468473760076296723690313675,
    151029908171797991547955445258900256347596613994443502659641901274447357,
    289315010900173376876085094488889269638607770429136355305731367272079440,
    6021, 127967031837708160202839277202265080701927802642453274500735308748757,
    625466145410220693605989890583838354155711095844179437663382114701069531, (-1055156668991909236044833070674813983)⟩,
  ⟨127967031837708160202839277202265080701927802642453274500735308748757,
    0,
    61456576106124152354287575716002537454391864839308941497825975437987,
    36872536178202995429628202856941483458204558796813827672648486043133,
    48232582690786858080731381551503444108224538046797495617360220885713,
    19893, 6432766894772440567176357372053742166704782904780415819579102153,
    101491176520061626575517945014041509523787784605950345572104959730007, (-12220330443682343537398151770380871)⟩,
  ⟨6432766894772440567176357372053742166704782904780415819579102153,
    5908795846430252152108655550941283878507161746036149788619426479,
    2695750499396029996140085420849505848083426247292575301858013505,
    4762462078184386127422830305039169863738214112788907361164765744,
    1736188046772199172580168385495056447519200212097218099268505650,
    288292, 22313372881566053054459913462925043687100628159343910308587,
    4421935093904173018958276963907406023139226724157059793399444902, 155472063168611466841228895938750⟩,
  ⟨22313372881566053054459913462925043687100628159343910308587,
    0,
    8742449518211949188477645814819160279934515956730176086021,
    14201756489947361574285307640825098456039744536551272217862,
    3655754763762941214665412966249601949787189341118625654179,
    811414083, 27499366043867460277319235859374564918481974615349,
    13205483513472703662780234574904967435521332867521512695436, (-170085859753393025198776251379)⟩,
  ⟨27499366043867460277319235859374564918481974615349,
    0,
    21483787567666472381360312329509185931062286820591,
    1267826866794016180610498612193859698702649859952,
    9270831134057030121040347135854857494204689918630,
    29852158621, 921185177695075341912549705093637309393,
    10201130048385521651035201463562850372829677688132, (-7447627467699361514611703)⟩,
  ⟨921185177695075341912549705093637309393,
    0,
    1,
    796811094930376230675667034508618402337,
    456637865276596534352073986661234992844,
    4138932, 222565912582056274896999535048273,
    272818007311315008564979752096177144527, (-59438374502781355042)⟩,
  ⟨222565912582056274896999535048273,
    0,
    84525834323293328951695534039991,
    176094200264262291847632372726671,
    321764925614429767957051693163,
    44018212, 5056223378224818919313377,
    24950290766405195188906250412152, 12045052411826350⟩,
  ⟨5056223378224818919313377,
    0,
    972704582725669092949598,
    1864914764769041470717190,
    50941195337329200253044,
    2232079131, 2265252744850309,
    3459515635974933195470129, 3976481511899⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment0 :
    checkChain nL nLCertificate[2].n (nLCertificate.take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment2 :
    checkChain nLCertificate[2].n nLCertificate[4].n ((nLCertificate.drop 2).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment4 :
    checkChain nLCertificate[4].n nLCertificate[6].n ((nLCertificate.drop 4).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment6 :
    checkChain nLCertificate[6].n nLCertificate[8].n ((nLCertificate.drop 6).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment8 :
    checkChain nLCertificate[8].n nLCertificate[10].n ((nLCertificate.drop 8).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment10 :
    checkChain nLCertificate[10].n nLCertificate[12].n ((nLCertificate.drop 10).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment12 :
    checkChain nLCertificate[12].n nLCertificate[14].n ((nLCertificate.drop 12).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment14 :
    checkChain nLCertificate[14].n nLCertificate[16].n ((nLCertificate.drop 14).take 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nLSegment16 :
    checkChain nLCertificate[16].n 2265252744850309 (nLCertificate.drop 16) = true := by decide +kernel

theorem nLCertified : Prime nL := by
  apply checkChain_sound nLSegment0
  apply checkChain_sound nLSegment2
  apply checkChain_sound nLSegment4
  apply checkChain_sound nLSegment6
  apply checkChain_sound nLSegment8
  apply checkChain_sound nLSegment10
  apply checkChain_sound nLSegment12
  apply checkChain_sound nLSegment14
  apply checkChain_sound nLSegment16
  exact base_prime (List.getElem_mem (l := baseCertificate) (n := 22) (by decide))

end ECPP
open Lean.Grind

theorem n_prime : ∀ k, 1 < k → k < n → ¬ k ∣ n := ECPP.nCertified.2

theorem nL_prime : ∀ k, 1 < k → k < nL → ¬ k ∣ nL := ECPP.nLCertified.2

instance : NeZero n := ⟨Nat.ne_of_gt n_pos⟩
instance : NeZero nL := ⟨Nat.ne_of_gt nL_pos⟩

instance : Field (Fin n) := ECPP.primeField ECPP.nCertified
instance : Field (Fin nL) := ECPP.primeField ECPP.nLCertified

-- Core also provides quotient of the natural representatives on Fin.
-- Give the two prime fields priority for the ordinary division notation.
instance (priority := high) : Div (Fin n) := (inferInstance : Field (Fin n)).toDiv
instance (priority := high) : Div (Fin nL) := (inferInstance : Field (Fin nL)).toDiv

def residueN (k : Nat) : Fin n := Fin.ofNat n k

def invN (x : Fin n) : Fin n := x⁻¹

theorem n_mod_eight : n % 8 = 5 := by decide
theorem nL_mod_eight : nL % 8 = 5 := by decide

private theorem prod_perm {F : Type} [CommRing F] {xs ys : List F}
    (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons, ih]
  | swap => simp only [List.prod_cons]; grobner
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem prod_map_mul {F : Type} [CommRing F] (a : F) (xs : List F) :
    (xs.map (a * ·)).prod = a ^ xs.length * xs.prod := by
  induction xs with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, Semiring.pow_zero,
      Semiring.one_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, Semiring.pow_succ]
    grobner

private theorem prod_nonzero {F : Type} [Field F] (xs : List F)
    (hn : ∀ x ∈ xs, x ≠ 0) : xs.prod ≠ 0 := by
  induction xs with
  | nil => exact Field.zero_ne_one.symm
  | cons x xs ih =>
    intro h
    rcases Field.of_mul_eq_zero h with hx | hs
    · exact hn x (by simp) hx
    · exact ih (fun y hy => hn y (List.mem_cons_of_mem _ hy)) hs

private theorem pow_eq_one_of_nonzero_list {F : Type} [Field F] [BEq F] [LawfulBEq F]
    (xs : List F) (hd : xs.Nodup) (hm : ∀ x, x ∈ xs ↔ x ≠ 0)
    {a : F} (ha : a ≠ 0) : a ^ xs.length = 1 := by
  have hmap : (xs.map (a * ·)).Nodup := List.pairwise_map.mpr
    (hd.imp (fun h eq => h (by
      have hi := Field.inv_mul_cancel ha
      calc
        _ = a⁻¹ * (a * _) := by rw [← Semiring.mul_assoc, hi, Semiring.one_mul]
        _ = a⁻¹ * (a * _) := congrArg (a⁻¹ * ·) eq
        _ = _ := by rw [← Semiring.mul_assoc, hi, Semiring.one_mul])))
  have hmem (x : F) : x ∈ xs.map (a * ·) ↔ x ∈ xs := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      apply (hm _).mpr
      intro hz
      exact (Field.of_mul_eq_zero hz).elim ha ((hm _).mp hy)
    · intro h
      have he : a * (a⁻¹ * x) = x := by
        rw [← Semiring.mul_assoc, Field.mul_inv_cancel ha, Semiring.one_mul]
      have hz : a⁻¹ * x ≠ 0 := by
        intro hz
        rw [hz, Semiring.mul_zero] at he
        exact (hm _).mp h he.symm
      exact List.mem_map.mpr ⟨_, (hm _).mpr hz, he⟩
  have hp : (xs.map (a * ·)).Perm xs := List.perm_iff_count.mpr fun x => by
    simp only [hmap.count, hd.count, hmem]
  have he := prod_perm hp
  rw [prod_map_mul] at he
  have hprod := prod_nonzero xs fun x h => (hm x).mp h
  have hi := Field.mul_inv_cancel hprod
  have eq := congrArg (· * xs.prod⁻¹) he
  rwa [Semiring.mul_assoc, hi, Semiring.mul_one] at eq

theorem finFermat {m : Nat} [NeZero m] (hmPrime : ECPP.Prime m) {x : Fin m}
    (hx : x ≠ 0) : x ^ (m - 1) = 1 := by
  letI := ECPP.primeField hmPrime
  let rs := List.finRange m
  let xs := rs.erase (0 : Fin m)
  have hn : rs.Nodup := List.nodup_finRange _
  have hl : xs.length = m - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange _), List.length_finRange]
  have hd : xs.Nodup := hn.sublist (List.erase_sublist ..)
  have hm (y : Fin m) : y ∈ xs ↔ y ≠ 0 := by
    rw [hn.mem_erase_iff]
    exact and_iff_left (List.mem_finRange y)
  rw [← hl]
  exact pow_eq_one_of_nonzero_list xs hd hm hx

/-- Fermat's little theorem in the Liquidus416 base field. -/
theorem fermatN {x : Fin n} (hx : x ≠ 0) : x ^ (n - 1) = 1 :=
  finFermat ECPP.nCertified hx

/-- Fermat's little theorem in the Liquidus416 scalar field. -/
theorem fermatNL {x : Fin nL} (hx : x ≠ 0) : x ^ (nL - 1) = 1 :=
  finFermat ECPP.nLCertified hx

def d_L : Fin n := -12918

def SQRT_M1 : Fin n :=
  residueN 33939811914461095186670670625534370071909751603655119703058004329238073378313269058270227148621331225353076216542206385367080

def SQRT_2_DIV_I : Fin n :=
  residueN 8367770088114815146251909088562976477108148106058878331159518381043439477982193991483664668926650418422879448207332815107110

theorem SQRT_M1_sq : SQRT_M1 ^ 2 = -1 := by decide +kernel

theorem SQRT_M1_even : SQRT_M1.val % 2 = 0 := by decide +kernel

theorem SQRT_2_DIV_I_sq : SQRT_2_DIV_I ^ 2 * SQRT_M1 = 2 := by decide +kernel

private theorem euler_nonsquare {a : Fin n} (ha : a ≠ 0)
    (hEuler : a ^ ((n - 1) / 2) = -1) (x : Fin n) : x ^ 2 ≠ a := by
  intro he
  have hx : x ≠ 0 := by
    intro hz
    subst x
    exact ha (by simpa only [Semiring.pow_succ, Semiring.zero_mul, Semiring.mul_zero] using he.symm)
  have h := fermatN hx
  rw [show n - 1 = 2 * ((n - 1) / 2) by decide, ECPP.pow_times, he, hEuler] at h
  exact (by decide : (-1 : Fin n) ≠ 1) h

theorem two_nonsquare (x : Fin n) : x ^ 2 ≠ 2 :=
  euler_nonsquare (by decide +kernel) (by decide +kernel) x

theorem SQRT_M1_nonsquare (x : Fin n) : x ^ 2 ≠ SQRT_M1 :=
  euler_nonsquare (by decide +kernel) (by decide +kernel) x

theorem dL_nonsquare (x : Fin n) : x ^ 2 ≠ d_L :=
  euler_nonsquare (by decide +kernel) (by decide +kernel) x

theorem neg_half_nonsquare (x : Fin n) : x ^ 2 ≠ (-1 : Fin n) / 2 :=
  euler_nonsquare (by decide +kernel) (by decide +kernel) x

theorem montgomery_ratio_nonsquare (x : Fin n) : x ^ 2 ≠ (12919 : Fin n) / 2 :=
  euler_nonsquare (by decide +kernel) (by decide +kernel) x

theorem opposite_parityN {x : Fin n} (hx : x ≠ 0) :
    (-x).val % 2 ≠ x.val % 2 := by
  rw [Fin.val_neg, ite_eq_right hx]
  have h := x.isLt
  have ho : n % 2 = 1 := by decide
  omega

end Solidus416Math
