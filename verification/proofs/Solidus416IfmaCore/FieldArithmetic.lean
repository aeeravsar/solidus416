import Solidus416Math.PrimeP

/-! Arithmetic of one lane of the IFMA radix-2^52 schedule. -/

namespace Solidus416IfmaCore.FieldArithmetic

open Solidus416Math (p)
open Solidus416Math.PrimeP (residue residue_eq)

set_option exponentiation.threshold 1024

abbrev B : Nat := 2^52

def value (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => value a i + B^i * a i

def carry (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (a i + carry a i) / B

def digit (a : Nat → Nat) (i : Nat) : Nat :=
  (a i + carry a i) % B

theorem digit_lt (a : Nat → Nat) (i : Nat) : digit a i < B :=
  Nat.mod_lt _ (by decide)

theorem value_congr {a b : Nat → Nat} {n : Nat} (h : ∀ i < n, a i = b i) :
    value a n = value b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value, value, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem carry_congr {a b : Nat → Nat} {n : Nat} (h : ∀ i < n, a i = b i) :
    carry a n = carry b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [carry, carry, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem digit_congr {a b : Nat → Nat} {i : Nat} (h : ∀ j ≤ i, a j = b j) :
    digit a i = digit b i := by
  rw [digit, digit, h i (Nat.le_refl _), carry_congr (fun j hj => h j (by omega))]

theorem value_add (a b : Nat → Nat) (n : Nat) :
    value (fun i => a i + b i) n = value a n + value b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value, ih, Nat.mul_add]
    omega

theorem value_mul (a : Nat → Nat) (k n : Nat) :
    value (fun i => a i * k) n = value a n * k := by
  induction n with
  | zero => simp only [value, Nat.zero_mul]
  | succ n ih =>
    rw [value, value, ih, Nat.add_mul, Nat.mul_assoc]

theorem carry_mass (a : Nat → Nat) (n : Nat) :
    value (digit a) n + B^n * carry a n = value a n := by
  induction n with
  | zero => simp [value, carry]
  | succ n ih =>
    rw [value, value, carry, digit, Nat.pow_succ, Nat.mul_assoc,
      Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.mul_add, ← Nat.add_assoc]
    omega

theorem value_lt (a : Nat → Nat) {n : Nat} (h : ∀ i < n, a i < B) :
    value a n < B^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h n (by omega)
    rw [value, Nat.pow_succ]
    calc
      value a n + B^n * a n < B^n + B^n * a n := Nat.add_lt_add_right h₁ _
      _ = B^n * (a n + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ B^n * B := Nat.mul_le_mul_left _ (by omega)

def fold (a : Nat → Nat) (c : Nat) (i : Nat) : Nat :=
  a i + if i = 0 ∨ i = 4 then c else 0

def preFold (a : Nat → Nat) : Nat → Nat :=
  fold (fun i => if i = 7 then a i % B else a i) (a 7 / B)

private theorem p_value : p = B^8 - B^4 - 1 := rfl

local macro "radix_omega" : tactic =>
  `(tactic| (simp only [p_value, B, Nat.reducePow, Nat.reduceMul,
    Nat.reduceSub, Nat.reduceAdd] at *; omega))

theorem fold_mass (a : Nat → Nat) (c : Nat) :
    value (fold a c) 8 = value a 8 + (1+B^4)*c := by
  simp only [value, fold, Nat.reduceEqDiff, or_true,
    or_false, Nat.add_zero, ↓reduceIte]
  radix_omega

theorem preFold_mass (a : Nat → Nat) :
    value (preFold a) 8 + p * (a 7 / B) = value a 8 := by
  rw [preFold, fold_mass]
  simp only [value, Nat.reduceEqDiff, ↓reduceIte]
  have h := Nat.mod_add_div (a 7) B
  radix_omega

theorem preFold_bound (a : Nat → Nat) (ha : ∀ i < 8, a i < 2^60) :
    (∀ i < 8, preFold a i < 2^61) ∧ preFold a 7 < B := by
  have ht := ha 7 (by decide)
  have hq : a 7 / B < 256 := by radix_omega
  constructor
  · intro i hi
    have hm := ha i hi
    have hr := Nat.mod_lt (a i) (show 0 < B by decide)
    simp only [preFold, fold]
    split <;> split <;> radix_omega
  · simpa only [preFold, fold, Nat.reduceEqDiff, or_self, ite_true, ite_false, ↓reduceIte,
      Nat.add_zero] using Nat.mod_lt (a 7) (show 0 < B by decide)

private theorem preFold_value_bound (a : Nat → Nat) (ha : ∀ i < 8, a i < 2^60) :
    value (preFold a) 8 + (1+B^4) < 2 * B^8 := by
  obtain ⟨hb, ht⟩ := preFold_bound a ha
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h5 := hb 5 (by decide)
  have h6 := hb 6 (by decide)
  simp only [value]
  clear ha hb
  radix_omega

theorem first_carry_le_one (a : Nat → Nat) (ha : ∀ i < 8, a i < 2^60) :
    carry (preFold a) 8 ≤ 1 := by
  have h₁ := preFold_value_bound a ha
  have h₂ := carry_mass (preFold a) 8
  radix_omega

def secondPass (a : Nat → Nat) : Nat → Nat :=
  fold (digit (preFold a)) (carry (preFold a) 8)

theorem secondPass_bound (a : Nat → Nat) (ha : ∀ i < 8, a i < 2^60) :
    value (secondPass a) 8 < B^8 := by
  have h₁ := preFold_value_bound a ha
  have h₂ := carry_mass (preFold a) 8
  have h₃ := first_carry_le_one a ha
  have h₄ := value_lt (digit (preFold a)) (n := 8) (fun i _ => digit_lt _ i)
  rw [secondPass, fold_mass]
  radix_omega

theorem final_carry_zero (a : Nat → Nat) (ha : ∀ i < 8, a i < 2^60) :
    carry (secondPass a) 8 = 0 := by
  have h₁ := secondPass_bound a ha
  have h₂ := carry_mass (secondPass a) 8
  radix_omega

theorem carry_reduce_residue (a : Nat → Nat) (ha : ∀ i < 8, a i < 2^60) :
    residue (value (digit (secondPass a)) 8) = residue (value a 8) := by
  have h₁ := preFold_mass a
  have h₂ := carry_mass (preFold a) 8
  have h₃ := carry_mass (secondPass a) 8
  rw [final_carry_zero a ha, Nat.mul_zero, Nat.add_zero] at h₃
  have hfold : value (secondPass a) 8 =
      value (digit (preFold a)) 8 + (1+B^4)*carry (preFold a) 8 := fold_mass _ _
  have hm : value (digit (secondPass a)) 8 + p * (a 7 / B + carry (preFold a) 8) =
      value a 8 := by
    rw [Nat.mul_add]
    rw [h₃, hfold]
    radix_omega
  apply residue_eq.mpr
  rw [← hm, Nat.add_mul_mod_self_left]

def productCarry (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => a i / B

def productDigit (a : Nat → Nat) (i : Nat) : Nat :=
  a i % B + productCarry a i

theorem product_split_mass (a : Nat → Nat) (n : Nat) :
    value (productDigit a) n + B^n * productCarry a n = value a n := by
  induction n with
  | zero => simp only [value, productCarry, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    rw [value, value, productDigit, productCarry, Nat.pow_succ, Nat.mul_assoc]
    have e := congrArg (B^n * ·) (Nat.mod_add_div (a n) B)
    rw [Nat.mul_add] at e
    rw [Nat.mul_add]
    omega

theorem product_fold_residue (a : Nat → Nat) :
    residue (value (fold (productDigit a) (productCarry a 8)) 8) = residue (value a 8) := by
  have eq := product_split_mass a 8
  rw [fold_mass]
  have he : value (productDigit a) 8 + (1+B^4)*productCarry a 8 +
      p * productCarry a 8 = value a 8 := by radix_omega
  exact residue_eq.mpr (by rw [← he, Nat.add_mul_mod_self_left])

def modulusDigit (i : Nat) : Nat :=
  if i = 4 then B - 2 else B - 1

theorem modulus_value : value modulusDigit 8 = p := by decide

theorem subtraction_mass (a b : Nat → Nat)
    (hb : ∀ i < 8, b i < B) :
    value (fun i => a i + 2 * modulusDigit i - b i) 8 + value b 8 =
      value a 8 + 2 * p := by
  rw [← value_add, value_congr (b := fun i => a i + 2 * modulusDigit i),
    value_add]
  · have eq : value (fun i => 2 * modulusDigit i) 8 = 2 * p := by decide
    rw [eq]
  · intro i hi
    have h := hb i hi
    unfold modulusDigit
    split <;> radix_omega

theorem subtraction_residue (a b : Nat → Nat)
    (hb : ∀ i < 8, b i < B) :
    residue (value (fun i => a i + 2*modulusDigit i - b i) 8) =
      residue (value a 8) - residue (value b 8) := by
  have eq : residue (value (fun i => a i + 2*modulusDigit i - b i) 8) +
      residue (value b 8) = residue (value a 8) := by
    rw [← Solidus416Math.PrimeP.res_add, subtraction_mass a b hb]
    exact residue_eq.mpr (by rw [Nat.add_mul_mod_self_right])
  exact (Lean.Grind.AddCommGroup.sub_eq_iff.mpr eq.symm).symm

/-- Every input to a folded column subtraction fits in the machine word and
the bias is greater than the subtrahend. Adding the carry product leaves the
column within the carry reducer's input range. -/
theorem karatsuba_column_bounds (low high sum : Nat → Nat)
    (hl : ∀ i < 8, low i < 7*B) (hh : ∀ i < 8, high i < 7*B)
    (hs : ∀ i < 4, sum i < 7*B) (ht : ∀ i < 4, sum (i+4) < 9*B)
    (i : Nat) (hi : i < 4) (c : Nat) (hc : c ≤ 1) :
    let lower := 16 * modulusDigit i + low i + high i + sum (i+4)
    let upper := 16 * modulusDigit (i+4) + high (i+4) + sum i + sum (i+4)
    low (i+4) ≤ lower ∧ low i ≤ upper ∧
    lower + c < 44*B ∧ upper + 2*c < 44*B ∧ 44*B < 2^60 := by
  have hl₁ := hl i (by omega)
  have hl₂ := hl (i+4) (by omega)
  have hh₁ := hh i (by omega)
  have hh₂ := hh (i+4) (by omega)
  have hs₁ := hs i hi
  have hs₂ := ht i hi
  dsimp only [modulusDigit]
  split <;> split <;> radix_omega


/-- Split the evaluation at the four-limb boundary. -/
theorem value_split (a : Nat → Nat) :
    value a 8 = value a 4 + B^4 * value (fun i => a (i+4)) 4 := by
  simp only [value]
  radix_omega

private theorem radix_square : residue (B^4) * residue (B^4) = 1 + residue (B^4) := by decide

/-- The column assembly accumulates the low and high halves of the three
products, including the carry product at weights zero and four. -/
theorem karatsuba_mass (r low high sum : Nat → Nat) (q : Nat)
    (hl : ∀ i < 4,
      r i + low (i+4) = 16 * modulusDigit i + low i + high i + sum (i+4) +
        (if i = 0 then q else 0))
    (hh : ∀ i < 4,
      r (i+4) + low i = 16 * modulusDigit (i+4) + high (i+4) + sum i + sum (i+4) +
        (if i = 0 then 2*q else 0)) :
    value r 8 + value (fun i => low (i+4)) 4 + B^4 * value low 4 =
      16*p + value low 4 + value high 8 + (1+B^4) * value (fun i => sum (i+4)) 4 +
        B^4 * value sum 4 + (1+2*B^4)*q := by
  have e0 := hl 0 (by decide)
  have e1 := hl 1 (by decide)
  have e2 := hl 2 (by decide)
  have e3 := hl 3 (by decide)
  have e4 := hh 0 (by decide)
  have e5 := hh 1 (by decide)
  have e6 := hh 2 (by decide)
  have e7 := hh 3 (by decide)
  clear hl hh
  simp only [value, modulusDigit, Nat.reduceEqDiff, Nat.reduceAdd, ↓reduceIte, Nat.add_zero] at *
  radix_omega

open Solidus416Math.PrimeP (F res_add res_mul)

private theorem karatsuba_identity (t l0 l1 h s0 s1 q r a0 a1 b0 b1 : F)
    (ht : t*t = 1+t)
    (hr : r + l1 + t*l0 = l0 + h + (1+t)*s1 + t*s0 + (1+2*t)*q)
    (hl : l0+t*l1 = a0*b0) (hh : h = a1*b1)
    (hs : s0+t*s1+(t*t)*q = (a0+a1)*(b0+b1)) :
    r = (a0+t*a1)*(b0+t*b1) := by
  grobner

theorem karatsuba_residue (r low high sum : Nat → Nat) (q a0 a1 b0 b1 : Nat)
    (hr : value r 8 + value (fun i => low (i+4)) 4 + B^4 * value low 4 =
      16*p + value low 4 + value high 8 + (1+B^4) * value (fun i => sum (i+4)) 4 +
        B^4 * value sum 4 + (1+2*B^4)*q)
    (hl : value low 8 = a0*b0) (hh : value high 8 = a1*b1)
    (hs : value sum 8 + B^8*q = (a0+a1)*(b0+b1)) :
    residue (value r 8) = residue (a0+B^4*a1) * residue (b0+B^4*b1) := by
  have zero : residue (16*p) = 0 := by decide
  have h1 : residue 1 = 1 := rfl
  have h2 : residue 2 = 2 := rfl
  have hpow : B^8 = B^4*B^4 := by decide
  have rEq := congrArg residue hr
  have lEq := congrArg residue hl
  have hEq := congrArg residue hh
  have sEq := congrArg residue hs
  rw [value_split low] at lEq
  rw [value_split sum, hpow] at sEq
  simp only [res_add, res_mul, zero, h1, h2, Lean.Grind.AddCommMonoid.zero_add] at rEq lEq hEq sEq ⊢
  exact karatsuba_identity _ _ _ _ _ _ _ _ _ _ _ _ radix_square rEq lEq hEq sEq

end Solidus416IfmaCore.FieldArithmetic
