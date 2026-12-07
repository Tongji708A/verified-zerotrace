import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedZeroTrace.BranchlessCMOVSelect

/-- Branchless arithmetic multiplexer: `c = 1` selects `x`, `c = 0` selects `y`. -/
def cmov (c x y : ℤ) : ℤ := c * x + (1 - c) * y

/-- Oblivious swap: exchange `x` and `y` when `c = 1`, leave them when `c = 0`. -/
def oswap (c x y : ℤ) : ℤ × ℤ := (cmov c y x, cmov c x y)

theorem cmov_one_selects_left (x y : ℤ) : cmov 1 x y = x := by
  unfold cmov
  ring

theorem cmov_zero_selects_right (x y : ℤ) : cmov 0 x y = y := by
  unfold cmov
  ring

theorem oswap_conserves_sum_for_any_c (c x y : ℤ) :
    (oswap c x y).1 + (oswap c x y).2 = x + y := by
  unfold oswap cmov
  ring

theorem oswap_boolean_exact_cases (x y : ℤ) :
    oswap 0 x y = (x, y) ∧ oswap 1 x y = (y, x) := by
  constructor
  · unfold oswap cmov
    ext <;> ring
  · unfold oswap cmov
    ext <;> ring

theorem oswap_involutive_for_boolean (c x y : ℤ) (hc : c = 0 ∨ c = 1) :
    let p := oswap c x y
    oswap c p.1 p.2 = (x, y) := by
  rcases hc with rfl | rfl
  · unfold oswap cmov
    ext <;> ring
  · unfold oswap cmov
    ext <;> ring

end VerifiedZeroTrace.BranchlessCMOVSelect
