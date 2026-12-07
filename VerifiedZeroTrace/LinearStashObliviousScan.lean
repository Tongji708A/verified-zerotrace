import Mathlib.Data.Int.Basic

namespace VerifiedZeroTrace.LinearStashObliviousScan

/-- Branchless arithmetic multiplexer: `c = 1` selects `x`, `c = 0` selects `y`. -/
def cmov (c x y : ℤ) : ℤ := c * x + (1 - c) * y

/-- Oblivious slot update: rewrite index `target` to `newVal`, leave every other slot.
The selector is `decide (i = target)`, so every index is visited with the same control flow. -/
def obliviousWrite (stash : ℕ → ℤ) (target : ℕ) (newVal : ℤ) (i : ℕ) : ℤ :=
  cmov (if decide (i = target) then 1 else 0) newVal (stash i)

/-- Full-stash address trace. The target is ignored, so every scan touches `[0, S)`. -/
def accessTrace (S : ℕ) (_target : ℕ) : List ℕ := List.range S

theorem cmov_implements_obliviousWrite (stash : ℕ → ℤ) (target : ℕ) (newVal : ℤ) (i : ℕ) :
    (if i = target then (1 : ℤ) else 0) * newVal +
        (1 - (if i = target then 1 else 0)) * stash i =
      obliviousWrite stash target newVal i := by
  by_cases h : i = target <;> simp [obliviousWrite, cmov, h]

theorem obliviousWrite_hits_target (stash : ℕ → ℤ) (target : ℕ) (newVal : ℤ) :
    obliviousWrite stash target newVal target = newVal := by
  simp [obliviousWrite, cmov]

theorem obliviousWrite_preserves_other_slots (stash : ℕ → ℤ) (target : ℕ) (newVal : ℤ) (i : ℕ)
    (h : i ≠ target) : obliviousWrite stash target newVal i = stash i := by
  simp [obliviousWrite, cmov, h]

theorem accessTrace_identical_for_all_targets (S t1 t2 : ℕ) :
    accessTrace S t1 = accessTrace S t2 := rfl

theorem accessTrace_length_constant_S (S t : ℕ) : (accessTrace S t).length = S := by
  simp [accessTrace]

end VerifiedZeroTrace.LinearStashObliviousScan
