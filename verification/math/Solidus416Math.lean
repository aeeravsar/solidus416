/-! # Solidus416 standalone mathematical foundations

Elementary integer and modular arithmetic definitions for Solidus416
and Liquidus416 with zero external Lean dependencies.
-/

namespace Solidus416Math

set_option exponentiation.threshold 512

/-- Solidus416 base field prime `p = 2^416 - 2^208 - 1`. -/
def p : Nat := 2 ^ 416 - 2 ^ 208 - 1

/-- Solidus416 prime subgroup order `n` (also Liquidus416's base field prime `p_L`). -/
def n : Nat :=
  42307582002575910332922579714097346549017899709713998034217522710281512856295463049753891817547981643775955664749539200474189

/-- Liquidus416 prime subgroup order `n_L`. -/
def nL : Nat :=
  10576895500643977583230644928524336637254474927428499508554380652286506645962430691450561702146127910697614965284797643059053

theorem p_pos : 0 < p := by decide
theorem n_pos : 0 < n := by decide
theorem nL_pos : 0 < nL := by decide

end Solidus416Math
