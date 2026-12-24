import KiwiLean.S0047.RectTwelveClassJoin
import KiwiLean.S0047.QuickExactRank
namespace KiwiLean.S0047
open OAI.Saxl
theorem rectangle_twelve_ordinary_pos {α μ : YoungDiagram} (a : Tableau 12 α) (t : Tableau 12 μ)
    (ha : α.rowLens = [4,4,4]) (ht : μ.rowLens = [6,6]) : 0 < kronecker a a t := by
  have P : signedMultiplicity a t true = 1 := by
    apply signedRank_of_quickNumerator a t (fastSmallChar 2) (fastSmallChar_correct 2) (by decide)
    rw [ha,ht,Rect12Cert.true_positive]
    decide
  rw [←signedMultiplicity_sum,P]
  omega
#print axioms rectangle_twelve_ordinary_pos
end KiwiLean.S0047
