import Mathlib.Data.Int.Basic

namespace VerifiedZeroTrace.ZeroTraceSoundnessExtractor

/-- Host-visible step count of a stash search that returns on the first hit. -/
def earlyExitSteps (hitIdx : ℕ) : ℕ := hitIdx + 1

/-- Counting enclave cache and page steps separates two distinct hit slots. -/
theorem early_exit_stash_search_leaks_exact_slot_index (idx1 idx2 : ℕ) (h : idx1 ≠ idx2) :
    earlyExitSteps idx1 ≠ earlyExitSteps idx2 := by
  unfold earlyExitSteps
  omega

/-- A signed C flag of `-1` is not the boolean selector `1`, and the arithmetic mux yields neither input. -/
theorem signed_minus_one_selector_corrupts_cmov :
    (-1 : ℤ) ≠ 1 ∧
      (-1 : ℤ) * 10 + (1 - (-1)) * 3 = -4 ∧
        (-4 : ℤ) ≠ 10 ∧ (-4 : ℤ) ≠ 3 := by
  decide

/-- A full scan of a 64-slot stash has one length, while early exit distinguishes slot 0 from slot 63. -/
theorem full_stash_scan_hides_index_zero_vs_last :
    List.range 64 = List.range 64 ∧
      (List.range 64).length = 64 ∧
        earlyExitSteps 0 = 1 ∧ 1 ≠ 64 ∧ 64 = earlyExitSteps 63 := by
  decide

/-- A boolean bitmask normalizes to the integer selector `0` or `1`. -/
theorem normalized_bitmask_zero_or_one (b : Bool) :
    (if b then (1 : ℤ) else 0) = 0 ∨ (if b then (1 : ℤ) else 0) = 1 := by
  cases b <;> simp

end VerifiedZeroTrace.ZeroTraceSoundnessExtractor
