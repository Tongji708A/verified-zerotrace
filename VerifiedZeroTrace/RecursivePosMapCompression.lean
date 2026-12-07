import Mathlib.Data.Int.Basic

namespace VerifiedZeroTrace.RecursivePosMapCompression

/-- Number of position-map entries after `d` levels of `c`-ary compression. -/
def posMapEntries (N c d : Nat) : Nat := N / (c ^ d)

theorem single_recursion_step_shrinks_map (c N : Nat) (hc : 2 ≤ c) (hN : c ≤ N) :
    N / c < N := by
  have hpos : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hc) hN
  have hcm : 1 < c := Nat.lt_of_lt_of_le Nat.one_lt_two hc
  exact Nat.div_lt_self hpos hcm

theorem concrete_5_level_posmap_fits_1_register :
    posMapEntries (2 ^ 20) 16 5 = 1 := by
  decide

theorem packed_posmap_address_decomposition (c blockId : Nat) (hc : 0 < c) :
    c * (blockId / c) + blockId % c = blockId := by
  rcases c with _ | c
  · exact (Nat.lt_irrefl 0 hc).elim
  · exact Nat.div_add_mod blockId (c + 1)

theorem sub_offset_in_bounds (c blockId : Nat) (hc : 0 < c) :
    blockId % c < c :=
  Nat.mod_lt blockId hc

theorem recursive_depth_logarithmic_vs_linear_map :
    5 * 16 < 2 ^ 20 := by
  decide

end VerifiedZeroTrace.RecursivePosMapCompression
