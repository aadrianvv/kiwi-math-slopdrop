import KiwiLean.S0047.FiniteSixValid50
import KiwiLean.S0047.FiniteSixPaths50
import KiwiLean.S0047.FiniteSixPaths51
import KiwiLean.S0047.FiniteSixPaths52
import KiwiLean.S0047.FiniteSixPaths53
import KiwiLean.S0047.FiniteSixPaths54

/-! Coverage of six-row targets at degrees 50–54. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt50 {μ : YoungDiagram} (t : Tableau 50 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 40) μ :=
  six_row_coverage (i:=40) sixCones50 sixEx50 sixRegion50 sixCones50_valid sixEx50_valid t height thin

theorem sixAt51 {μ : YoungDiagram} (t : Tableau 51 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 41) μ :=
  six_row_coverage (i:=41) sixCones51 sixEx51 sixRegion51 sixCones51_valid sixEx51_valid t height thin

theorem sixAt52 {μ : YoungDiagram} (t : Tableau 52 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 42) μ :=
  six_row_coverage (i:=42) sixCones52 sixEx52 sixRegion52 sixCones52_valid sixEx52_valid t height thin

theorem sixAt53 {μ : YoungDiagram} (t : Tableau 53 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 43) μ :=
  six_row_coverage (i:=43) sixCones53 sixEx53 sixRegion53 sixCones53_valid sixEx53_valid t height thin

theorem sixAt54 {μ : YoungDiagram} (t : Tableau 54 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 44) μ :=
  six_row_coverage (i:=44) sixCones54 sixEx54 sixRegion54 sixCones54_valid sixEx54_valid t height thin

#print axioms sixAt54
end
end KiwiLean.S0047.FiniteCore
