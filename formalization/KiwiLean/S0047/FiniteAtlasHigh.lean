import KiwiLean.S0047.FiniteAtlas20
import KiwiLean.S0047.FiniteAtlas21
import KiwiLean.S0047.FiniteFourReduction

/-! The finite base through degree 21 joined with the four-row
boundaries, both strip constructions, and the complete large range. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section

theorem base21 (i : Fin 55) (lo : 5 ≤ i.val) (up : i.val ≤ 11) : Solved i := by
  by_cases first : i.val ≤ 9
  · exact base19 i lo first
  rcases (by omega : i = 10 ∨ i = 11) with rfl|rfl
  · exact FiniteAtlas20.degree_20_optimal
  · exact FiniteAtlas21.degree_21_optimal

theorem from_high_twenty_one (rest : HighRemaining 11) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_remaining (by decide) base21 (remaining_of_deep (deep_of_high rest)) n hn

#print axioms base21
#print axioms from_high_twenty_one
end
end KiwiLean.S0047.FiniteCore
