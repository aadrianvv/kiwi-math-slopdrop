import KiwiLean.S0047.R12Low3Plus
import KiwiLean.S0047.R12Low3Minus
import KiwiLean.S0047.R12Low4Plus
import KiwiLean.S0047.R12Low4Minus
namespace KiwiLean.S0047
open OAI.Saxl
theorem rectangle_twelve_three_signed {α μ : YoungDiagram} (a : Tableau 12 α) (t : Tableau 12 μ)
    (ha : α.rowLens=[6,4,2]) (ht : μ.rowLens=[4,4,4]) :
    signedMultiplicity a t true=9 ∧ signedMultiplicity a t false=2 := by
  constructor
  · apply signedRank_of_quickNumerator a t (fastSmallChar 2) (fastSmallChar_correct 2) (by decide)
    rw [ha,ht];exact rect_3_true_numerator
  · apply signedRank_of_quickNumerator a t (fastSmallChar 2) (fastSmallChar_correct 2) (by decide)
    rw [ha,ht];exact rect_3_false_numerator
#print axioms rectangle_twelve_three_signed
theorem rectangle_twelve_four_signed {α μ : YoungDiagram} (a : Tableau 12 α) (t : Tableau 12 μ)
    (ha : α.rowLens=[6,4,2]) (ht : μ.rowLens=[3,3,3,3]) :
    signedMultiplicity a t true=2 ∧ signedMultiplicity a t false=5 := by
  constructor
  · apply signedRank_of_quickNumerator a t (fastSmallChar 2) (fastSmallChar_correct 2) (by decide)
    rw [ha,ht];exact rect_4_true_numerator
  · apply signedRank_of_quickNumerator a t (fastSmallChar 2) (fastSmallChar_correct 2) (by decide)
    rw [ha,ht];exact rect_4_false_numerator
#print axioms rectangle_twelve_four_signed
end KiwiLean.S0047
