import KiwiLean.S0047.RectangleChecks
import KiwiLean.S0047.RectangleTwelveNumerical
namespace KiwiLean.S0047
open OAI.Saxl
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

theorem rectangle_twelve_zero_numerator : quickRowNumerator 12 (smallChar 2) [4,4,4] [6,6] false = 0 := by decide

theorem rectangle_twelve_ordinary {α μ : YoungDiagram} (a : Tableau 12 α) (t : Tableau 12 μ)
    (ha : α.rowLens = [4,4,4]) (ht : μ.rowLens = [6,6]) :
    signedMultiplicity a t true = 1 ∧ signedMultiplicity a t false = 0 ∧ kronecker a a t = 1 := by
  apply ranks_of_exact_pair a t (smallChar 2) ((smallChar_correct 2).genuine (by decide) a)
    ((smallChar_correct 2).genuine (by decide) t) <;> rw [ha,ht]
  · exact rectangle_twelve_positive_numerator
  · exact rectangle_twelve_zero_numerator
#print axioms rectangle_twelve_ordinary
end KiwiLean.S0047
