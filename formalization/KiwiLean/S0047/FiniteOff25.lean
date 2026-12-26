import KiwiLean.S0047.FiniteAtlas25
import KiwiLean.S0047.FiniteSixRegionAll

/-! Advancing the lower endpoint of the residual interval to degree 26. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem base25 (i : Fin 55) (lo : 5 ≤ i.val) (up : i.val ≤ 15) : Solved i := by
  by_cases first : i.val ≤ 14
  · exact base24 i lo first
  have E : i = 15 := by omega
  subst i
  exact FiniteAtlas25.degree_25_optimal

theorem from_four_off_25 (rest : FourOffResidual 15) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_shift_residual (by decide) base25
    (shifted_of_six (by decide) (six_of_four_off (by decide) rest)) n hn

theorem from_display_twenty_five (rest : DisplayResidual 15) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_four_off_25 (four_off_of_display rest) n hn

#print axioms from_four_off_25
#print axioms from_display_twenty_five
end
end KiwiLean.S0047.FiniteCore
