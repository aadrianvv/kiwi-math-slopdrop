import KiwiLean.S0047.FiniteAtlas23
import KiwiLean.S0047.FiniteResidualSix

/-! The first open degree in the six-row reduction is 24. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section

theorem base23 (i : Fin 55) (lo : 5 ≤ i.val) (up : i.val ≤ 13) : Solved i := by
  by_cases first : i.val ≤ 12
  · exact base22 i lo first
  have E : i = 13 := by omega
  subst i
  exact FiniteAtlas23.degree_23_optimal

theorem from_six_twenty_three (rest : SixResidual 13) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_shift_residual (by decide) base23 (shifted_of_six (by decide) rest) n hn

#print axioms from_six_twenty_three
end
end KiwiLean.S0047.FiniteCore
