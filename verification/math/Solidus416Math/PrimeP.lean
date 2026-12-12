import Solidus416Math
import Std

namespace Solidus416Math.PrimeP

set_option exponentiation.threshold 512

instance : NeZero p := ⟨Nat.ne_of_gt p_pos⟩

/-! A Lucas primality certificate. A generator of period n−1 enumerates
all nonzero residues modulo n. Each factorization and power in the
certificate is checked in the kernel. -/

private def Prime (n : Nat) := 1 < n ∧ ∀ k, 1 < k → k < n → ¬ k ∣ n

private theorem primeFactor {n : Nat} (hn : 1 < n) : ∃ q, Prime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, h, Nat.dvd_refl _⟩
    · have : ∃ k, 1 < k ∧ k < n ∧ k ∣ n := by
        apply Classical.byContradiction
        intro contra
        exact h ⟨hn, fun k hk hkn hd => contra ⟨k, hk, hkn, hd⟩⟩
      obtain ⟨k, hk, hkn, hd⟩ := this
      obtain ⟨q, hq, hqk⟩ := ih k hkn hk
      exact ⟨q, hq, Nat.dvd_trans hqk hd⟩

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

private theorem least {P : Nat → Prop} {e : Nat} (he : P e) :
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
  obtain ⟨t, ⟨ht, hp⟩, hm⟩ := least (P := fun t => 0 < t ∧ g ^ t = 1) ⟨he, hg⟩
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

private def checkChain (known : List Nat) : List Node → Bool
  | [] => true
  | c :: cs => c.check known && checkChain (c.n :: known) cs

private theorem chain_sound {known : List Nat} (hk : ∀ f ∈ known, Prime f) (cs : List Node)
    (ok : checkChain known cs) (c : Node) (hc : c ∈ cs) :
    ∃ hn : NeZero c.n, @Fermat c.n hn ∧ Prime c.n := by
  induction cs generalizing known with
  | nil => simp at hc
  | cons a cs ih =>
    simp only [checkChain, Bool.and_eq_true] at ok
    obtain ⟨ha, ht⟩ := ok
    have hs := Node.sound ha hk
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hs
    · exact ih (fun f h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hs.choose_spec.2
        · exact hk _ h) ht hc

/-- Small leaves are certified by checking proper divisors directly. -/
private def smallPrimes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61,
   67, 73, 89, 97, 103, 107, 173, 179, 191, 193, 239, 271, 347, 367, 373, 383, 683, 709]

private def checkSmall (q : Nat) : Bool :=
  decide (1 < q) && (List.range q).all fun k => decide (k ≤ 1 ∨ ¬ k ∣ q)

private theorem checkSmall_sound {q : Nat} (h : checkSmall q = true) : Prime q := by
  simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1, fun k hk hlt => (h.2 k hlt).resolve_left (Nat.not_le_of_lt hk)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem smallPrimes_ok : smallPrimes.all checkSmall = true := by decide +kernel

private def rootNode : Node :=
  ⟨p, 7, [2, 7, 47, 73, 65537, 79903, 178481, 928513, 634569679, 18558466369,
    23877647873, 2232578641663, 10052678938039, 21316654212673, 42166482463639, 715668470267111297]⟩

private def certificate : List Node := [
  ⟨65537, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨79903, 3, [2, 3, 3, 23, 193]⟩,
  ⟨178481, 3, [2, 2, 2, 2, 5, 23, 97]⟩,
  ⟨928513, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 31]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨8563, 2, [2, 3, 1427]⟩,
  ⟨634569679, 3, [2, 3, 3, 23, 179, 8563]⟩,
  ⟨10487, 5, [2, 7, 7, 107]⟩,
  ⟨18558466369, 37, [2, 2, 2, 2, 2, 2, 3, 13, 709, 10487]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨23877647873, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 29, 103, 1201]⟩,
  ⟨654931, 7, [2, 3, 3, 5, 19, 383]⟩,
  ⟨30126827, 5, [2, 23, 654931]⟩,
  ⟨2232578641663, 5, [2, 3, 3, 23, 179, 30126827]⟩,
  ⟨108943, 3, [2, 3, 67, 271]⟩,
  ⟨10052678938039, 6, [2, 3, 11, 23, 89, 683, 108943]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨57487, 6, [2, 3, 11, 13, 67]⟩,
  ⟨21316654212673, 5, [2, 2, 2, 2, 2, 2, 3, 7, 13, 19, 1117, 57487]⟩,
  ⟨13859, 2, [2, 13, 13, 41]⟩,
  ⟨859259, 2, [2, 31, 13859]⟩,
  ⟨166696247, 5, [2, 97, 859259]⟩,
  ⟨42166482463639, 14, [2, 3, 3, 13, 23, 47, 166696247]⟩,
  ⟨938983, 3, [2, 3, 11, 41, 347]⟩,
  ⟨430089224920139, 2, [2, 7, 239, 367, 373, 938983]⟩,
  ⟨715668470267111297, 3, [2, 2, 2, 2, 2, 2, 2, 13, 430089224920139]⟩,
  rootNode]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate_ok : checkChain smallPrimes certificate = true := by decide +kernel

private theorem certified : Fermat p ∧ Prime p := by
  have known (q : Nat) (hq : q ∈ smallPrimes) : Prime q :=
    checkSmall_sound (List.all_eq_true.mp smallPrimes_ok q hq)
  have h := chain_sound known certificate certificate_ok rootNode
    (by simp [certificate])
  exact h.choose_spec

theorem p_prime (k : Nat) (hk : 1 < k) (hlt : k < p) : ¬ k ∣ p :=
  certified.2.2 k hk hlt

theorem fermat {x : Fin p} (hx : x ≠ 0) : x ^ (p-1) = 1 := certified.1 x hx

theorem p_mod_four : p % 4 = 3 := by decide

theorem p_mod_eight : p % 8 = 7 := by decide

theorem goldilocks_phi : 2 ^ 416 % p = (2 ^ 208 + 1) % p := by decide

abbrev F := Fin p

def residue (n : Nat) : Fin p := Fin.ofNat p n

def pow (x : F) (e : Nat) : F := x ^ e

/-- Fermat inversion, with zero sent to zero. -/
def inv (x : F) : F := x ^ (p - 2)

theorem residue_eq {a b : Nat} : residue a = residue b ↔ a % p = b % p :=
  Fin.ext_iff

theorem res_add (a b) : residue (a+b) = residue a + residue b := by
  apply Fin.ext
  exact Nat.add_mod ..

theorem res_mul (a b) : residue (a*b) = residue a * residue b := by
  apply Fin.ext
  exact Nat.mul_mod ..

theorem res_pow (a e) : residue (a^e) = residue a ^ e := by
  apply Fin.ext
  rw [Fin.val_pow]
  exact Nat.pow_mod ..

theorem inv_mul {x : Fin p} (hx : x ≠ 0) : x * x ^ (p-2) = 1 := by
  rw [CommSemiring.mul_comm, ← Semiring.pow_succ, show p-2+1 = p-1 by decide, fermat hx]

theorem mul_ne {a b : Fin p} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro hz
  have he := congrArg (· * b ^ (p-2)) hz
  rw [Semiring.mul_assoc, inv_mul hb, Semiring.mul_one, Semiring.zero_mul] at he
  exact ha he

theorem zero_product {a b : Fin p} (h : a*b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (Classical.byContradiction fun hb => mul_ne ha hb h)

abbrev d : Fin p := -44875

theorem d_euler : d ^ ((p - 1) / 2) = -1 := by decide +kernel

theorem one_minus_d_euler : (1 - d) ^ ((p - 1) / 2) = -1 := by decide +kernel

private theorem nonsquare_of_euler {a : F} (ha : a ≠ 0)
    (he : a ^ ((p - 1) / 2) = -1) (x : F) : x ^ 2 ≠ a := by
  intro h
  have hx : x ≠ 0 := by
    intro hz
    subst x
    exact ha (h.symm.trans (by decide))
  apply (by decide : (-1 : F) ≠ 1)
  rw [← he, ← h, ← pow_times, show 2 * ((p - 1) / 2) = p - 1 by decide, fermat hx]

theorem nonsquare (x : F) : x ^ 2 ≠ d :=
  nonsquare_of_euler (by decide) d_euler x

theorem one_minus_d_nonsquare (x : F) : x ^ 2 ≠ 1 - d :=
  nonsquare_of_euler (by decide) one_minus_d_euler x

/-- The canonical even square root of `-d` from the Solidus416 parameters. -/
def sqrtMinusD : F :=
  120152305723524700073838442093198003755077773237658627772915319466273732388835024319118553363323704858980766831635186348745608

def invSqrtMinusD : F :=
  104361694024175068329179722165012962277607675374727566106548834507239755410158457167218754152056220801569221851847274039651821

theorem sqrtMinusD_spec : sqrtMinusD ^ 2 = 44875 ∧ sqrtMinusD * invSqrtMinusD = 1 := by
  decide +kernel

theorem sqrtMinusD_even : sqrtMinusD.val % 2 = 0 := by decide

theorem d_not_square (r : Nat) : (r ^ 2 + 44875) % p ≠ 0 := by
  intro hz
  have eq : residue (r^2 + 44875) = 0 := Fin.ext hz
  rw [res_add, res_pow] at eq
  change residue r ^ 2 + 44875 = 0 at eq
  apply nonsquare (residue r)
  change _ = -(44875 : Fin p)
  grobner

theorem opposite_parity {a : Fin p} (ha : a ≠ 0) :
    (-a).val % 2 ≠ a.val % 2 := by
  rw [Fin.val_neg, ite_eq_right ha]
  have h := a.isLt
  unfold p at *
  omega

theorem cancel {s x y : F} (hs : s ≠ 0) : s*x = s*y ↔ x = y := by
  constructor
  · intro h
    have e : s*(x-y) = 0 := by grobner
    rcases zero_product e with h | h
    · contradiction
    · grobner
  · rintro rfl
    rfl

theorem square_eq {x y : F} (h : x^2 = y^2) : x = y ∨ x = -y := by
  have e : (x-y)*(x+y) = 0 := by grobner
  rcases zero_product e with e | e
  · exact Or.inl (by grobner)
  · exact Or.inr (by grobner)

def abs (x : F) : F := if x.val % 2 = 1 then -x else x

theorem abs_cases (x : F) : abs x = x ∨ abs x = -x := by
  unfold abs
  split <;> simp_all

theorem abs_sq (x : F) : (abs x)^2 = x^2 := by
  rcases abs_cases x with h | h <;> rw [h] <;> grobner

theorem abs_even (x : F) : (abs x).val % 2 = 0 := by
  unfold abs
  split
  · rename_i h
    have hn : x ≠ 0 := by rintro rfl; contradiction
    have := opposite_parity hn
    omega
  · omega

theorem even_unique {x y : F} (h : x^2 = y^2) (hx : x.val % 2 = 0)
    (hy : y.val % 2 = 0) : x = y := by
  rcases square_eq h with e | e
  · exact e
  · by_cases hz : y = 0
    · subst y
      grobner
    · have := opposite_parity hz
      rw [e] at hx
      omega

theorem abs_eq {x y : F} (h : x^2 = y^2) : abs x = abs y :=
  even_unique (by rw [abs_sq, abs_sq, h]) (abs_even x) (abs_even y)

def isNeg (x : F) : Bool := x.val % 2 == 1

theorem isNeg_false {x : F} : isNeg x = false ↔ x.val % 2 = 0 := by
  simp only [isNeg, beq_eq_false_iff_ne]
  omega

theorem inv_zero : (0 : F) ^ (p-2) = 0 := by
  change (0 : F)^((p-3)+1) = 0
  rw [Semiring.pow_succ, Semiring.mul_zero]

private def zpow (x : F) : Int → F
  | .ofNat e => pow x e
  | .negSucc e => inv (pow x (e + 1))

private theorem inv_inv (x : F) : inv (inv x) = x := by
  by_cases hx : x = 0
  · subst x
    have hz : inv 0 = 0 := inv_zero
    rw [hz, hz]
  · have hi : x * inv x = 1 := inv_mul hx
    have hix : inv x ≠ 0 := by
      intro hz
      rw [hz, Semiring.mul_zero] at hi
      exact (by decide : (0 : F) ≠ 1) hi
    have hj : inv x * inv (inv x) = 1 := inv_mul hix
    apply (cancel hix).mp
    rwa [CommSemiring.mul_comm (inv x) x, hi]

/-- Use division in the prime field for `Fin p`. -/
instance (priority := high) : Div F where
  div x y := x * inv y

instance : Field F where
  inv := inv
  toDiv := inferInstance
  zpow := ⟨zpow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := inv_zero
  mul_inv_cancel := inv_mul
  zpow_zero := Fin.pow_zero
  zpow_succ := Fin.pow_succ
  zpow_neg x e := by
    cases e with
    | ofNat e =>
      cases e with
      | zero =>
        change pow x 0 = inv (pow x 0)
        rw [show pow x 0 = 1 from Fin.pow_zero x]
        decide +kernel
      | succ e => rfl
    | negSucc e =>
      exact (inv_inv (pow x (e + 1))).symm

theorem sq_ne {x : F} (hx : x ≠ 0) : x^2 ≠ 0 := by
  rw [Semiring.pow_two]
  exact mul_ne hx hx

theorem minus_one_nonsquare (x : F) : x^2 ≠ -1 := by
  exact nonsquare_of_euler (by decide) (by decide +kernel) x

theorem one_plus_sq (x : F) : 1 + x^2 ≠ 0 := by
  intro h
  exact minus_one_nonsquare x (by grobner)

/-- RFC 9496 §5.2. -/
def sqrtRatioM1 (u v : F) : Bool × F :=
  let r := u * (u*v)^((p-3)/4)
  (v*r^2 == u, abs r)

theorem ratio_ok (u v : F) :
    (sqrtRatioM1 u v).1 = true ↔ v * (sqrtRatioM1 u v).2 ^ 2 = u := by
  simp only [sqrtRatioM1, abs_sq, beq_iff_eq]

theorem ratio_zero_u (v : F) : sqrtRatioM1 0 v = (true, 0) := by
  simp [sqrtRatioM1, Semiring.zero_mul, Semiring.mul_zero, abs, show (0:F)^2 = 0 by decide]

theorem ratio_zero_v (u : F) : sqrtRatioM1 u 0 = (0 == u, 0) := by
  have h : (0 : F)^((p-3)/4) = 0 := by
    change (0 : F)^(((p-3)/4-1)+1) = 0
    rw [Semiring.pow_succ, Semiring.mul_zero]
  simp only [sqrtRatioM1, Semiring.mul_zero, h, abs]
  rfl

attribute [local irreducible] sqrtRatioM1

theorem ratio_cases (u v : F) (hv : v ≠ 0) :
    let r := (sqrtRatioM1 u v).2
    v*r^2 = u ∨ v*r^2 = -u := by
  by_cases hu : u = 0
  · subst u
    exact Or.inl ((ratio_ok 0 v).mp (by simp [ratio_zero_u]))
  let a := u*v
  let e := (p-3)/4
  have hpow : (a*(a^e)^2)^2 = 1 := by
    have h : (a*(a^e)^2)^2 = a^((e*2+1)*2) := by
      rw [pow_times, Semiring.pow_succ a (e*2), pow_times]
      grobner
    rw [h, show (e*2+1)*2 = p-1 by decide, fermat (mul_ne hu hv)]
  unfold sqrtRatioM1
  change v*(abs (u*a^e))^2 = u ∨ v*(abs (u*a^e))^2 = -u
  rw [abs_sq, show v*(u*a^e)^2 = u*(a*(a^e)^2) by dsimp [a]; grobner]
  rcases square_eq (y := 1) (hpow.trans (by decide)) with h | h
  · left; rw [h, Semiring.mul_one]
  · right; rw [h]; grobner

theorem ratio_accepts_square {u v k : F} (hk : v*k^2 = u) :
    (sqrtRatioM1 u v).1 = true := by
  by_cases hu : u = 0
  · rw [hu, ratio_zero_u]
  have hv : v ≠ 0 := by rintro rfl; exact hu (hk.symm.trans (Semiring.zero_mul _))
  let r := (sqrtRatioM1 u v).2
  rcases ratio_cases u v hv with h | h
  · exact (ratio_ok u v).mpr h
  exfalso
  apply minus_one_nonsquare (v*k*r*u^(p-2))
  change v*r^2 = -u at h
  calc
    _ = (v*k^2)*(v*r^2)*(u^(p-2))^2 := by grobner
    _ = -((u*u^(p-2))^2) := by rw [hk,h]; grobner
    _ = _ := by rw [inv_mul hu]; decide

theorem sqrtRatioM1_spec (u v : F) :
    let (square, r) := sqrtRatioM1 u v
    (square = true ↔ ∃ x : F, v*x^2 = u) ∧
    (square = true → v*r^2 = u) ∧
    (square = false → v ≠ 0 → v*r^2 = -u) ∧
    isNeg r = false ∧
    (u = 0 → square = true ∧ r = 0) ∧
    (v = 0 → u ≠ 0 → square = false ∧ r = 0) := by
  change _ ∧ _ ∧ _ ∧ isNeg (sqrtRatioM1 u v).2 = false ∧ _ ∧ _
  refine ⟨⟨fun h => ⟨_, (ratio_ok u v).mp h⟩, fun ⟨_, hx⟩ => ratio_accepts_square hx⟩,
    (ratio_ok u v).mp, ?_, (by unfold sqrtRatioM1; exact isNeg_false.mpr (abs_even _)), ?_, ?_⟩
  · intro hf hv
    rcases ratio_cases u v hv with h | h
    · exact Bool.noConfusion (hf.symm.trans ((ratio_ok u v).mpr h))
    · exact h
  · rintro rfl; rw [ratio_zero_u]; exact ⟨rfl, rfl⟩
  · rintro rfl hu; rw [ratio_zero_v]; exact ⟨beq_eq_false_iff_ne.mpr (Ne.symm hu), rfl⟩

/-- Solidus416 rejects a zero denominator, including when both inputs are zero. -/
def sqrt_ratio_m1 (u v : F) : Bool × F :=
  if v = 0 then (false, 0) else sqrtRatioM1 u v

theorem sqrt_ratio_m1_zero_denominator (u : F) : sqrt_ratio_m1 u 0 = (false, 0) := by
  simp [sqrt_ratio_m1]

theorem sqrt_ratio_m1_ne_zero (u : F) {v : F} (hv : v ≠ 0) :
    sqrt_ratio_m1 u v = sqrtRatioM1 u v := by
  simp [sqrt_ratio_m1, hv]

theorem sqrt_ratio_m1_spec (u v : F) :
    let (square, r) := sqrt_ratio_m1 u v
    (square = true ↔ v ≠ 0 ∧ ∃ x : F, v * x ^ 2 = u) ∧
    (square = true → v * r ^ 2 = u) ∧
    (square = false → v ≠ 0 → v * r ^ 2 = -u) ∧
    isNeg r = false ∧
    (u = 0 → v ≠ 0 → square = true ∧ r = 0) ∧
    (v = 0 → square = false ∧ r = 0) := by
  by_cases hv : v = 0
  · subst v
    rw [sqrt_ratio_m1_zero_denominator]
    simp [isNeg]
  · rw [sqrt_ratio_m1_ne_zero u hv]
    obtain ⟨hs, hy, hn, hp, hz, _⟩ := sqrtRatioM1_spec u v
    exact ⟨⟨fun h => ⟨hv, hs.mp h⟩, fun h => hs.mpr h.2⟩, hy, hn, hp,
      fun hu _ => hz hu, fun hz => (hv hz).elim⟩

/-- Interpret bytes in little-endian order. -/
def leBytesList : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesList bs

def leBytes {n : Nat} (b : Vector UInt8 n) : Nat := leBytesList b.toList

private def writeBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: writeBytes n (x / 256)

private theorem writeBytes_length (n x : Nat) : (writeBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [writeBytes, ih]

def toLEBytes (n x : Nat) : Vector UInt8 n :=
  ⟨(writeBytes n x).toArray, by simp [writeBytes_length]⟩

theorem leBytes_toLEBytes {n x : Nat} (hx : x < 256 ^ n) :
    leBytes (toLEBytes n x) = x := by
  simp only [leBytes, toLEBytes, Vector.toList_mk]
  induction n generalizing x with
  | zero => exact (Nat.lt_one_iff.mp hx).symm
  | succ n ih =>
    have hdiv : x / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [Nat.pow_succ] using hx)
    simp only [writeBytes, leBytesList, UInt8.toNat_ofNat', ih hdiv, Nat.mod_add_div]

theorem toLEBytes_leBytes {n : Nat} (b : Vector UInt8 n) : toLEBytes n (leBytes b) = b := by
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

end Solidus416Math.PrimeP
