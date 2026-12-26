import KiwiLean.S0047.FiniteSixValid56
import KiwiLean.S0047.FiniteSixPaths56
import KiwiLean.S0047.FiniteSixPaths57
import KiwiLean.S0047.FiniteSixPaths58
import KiwiLean.S0047.FiniteSixPaths59

/-! Coverage of six-row targets at degrees 56–59. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt56 {μ : YoungDiagram} (t : Tableau 56 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 46) μ :=
  six_row_coverage (i:=46) sixCones56 sixEx56 sixRegion56 sixCones56_valid sixEx56_valid t height thin

theorem sixAt57 {μ : YoungDiagram} (t : Tableau 57 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 47) μ :=
  six_row_coverage (i:=47) sixCones57 sixEx57 sixRegion57 sixCones57_valid sixEx57_valid t height thin

theorem sixAt58 {μ : YoungDiagram} (t : Tableau 58 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 48) μ :=
  six_row_coverage (i:=48) sixCones58 sixEx58 sixRegion58 sixCones58_valid sixEx58_valid t height thin

theorem sixAt59 {μ : YoungDiagram} (t : Tableau 59 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 49) μ :=
  six_row_coverage (i:=49) sixCones59 sixEx59 sixRegion59 sixCones59_valid sixEx59_valid t height thin

#print axioms sixAt59
end
end KiwiLean.S0047.FiniteCore
