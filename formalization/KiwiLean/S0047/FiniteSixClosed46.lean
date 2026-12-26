import KiwiLean.S0047.FiniteSixValid46
import KiwiLean.S0047.FiniteSixPaths46
import KiwiLean.S0047.FiniteSixPaths47
import KiwiLean.S0047.FiniteSixPaths48
import KiwiLean.S0047.FiniteSixPaths49

/-! Coverage of six-row targets at degrees 46–49. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt46 {μ : YoungDiagram} (t : Tableau 46 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 36) μ :=
  six_row_coverage (i:=36) sixCones46 sixEx46 sixRegion46 sixCones46_valid sixEx46_valid t height thin

theorem sixAt47 {μ : YoungDiagram} (t : Tableau 47 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 37) μ :=
  six_row_coverage (i:=37) sixCones47 sixEx47 sixRegion47 sixCones47_valid sixEx47_valid t height thin

theorem sixAt48 {μ : YoungDiagram} (t : Tableau 48 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 38) μ :=
  six_row_coverage (i:=38) sixCones48 sixEx48 sixRegion48 sixCones48_valid sixEx48_valid t height thin

theorem sixAt49 {μ : YoungDiagram} (t : Tableau 49 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 39) μ :=
  six_row_coverage (i:=39) sixCones49 sixEx49 sixRegion49 sixCones49_valid sixEx49_valid t height thin

#print axioms sixAt49
end
end KiwiLean.S0047.FiniteCore
