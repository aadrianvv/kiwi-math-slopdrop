import KiwiLean.S0047.FiniteAtlas24
import KiwiLean.S0047.FiniteThirdTall

/-! Advancing the lower endpoint of the residual interval to degree 25. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem base24 (i : Fin 55) (lo : 5 ≤ i.val) (up : i.val ≤ 14) : Solved i := by
  by_cases first : i.val ≤ 13
  · exact base23 i lo first
  have E : i = 14 := by omega
  subst i
  exact FiniteAtlas24.degree_24_optimal

theorem from_four_off_24 (rest : FourOffResidual 14) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_shift_residual (by decide) base24
    (shifted_of_six (by decide) (six_of_four_off (by decide) rest)) n hn

#print axioms from_four_off_24
end
end KiwiLean.S0047.FiniteCore
