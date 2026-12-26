import KiwiLean.S0047.FiniteSixValid26
import KiwiLean.S0047.FiniteSixPaths26
import KiwiLean.S0047.FiniteSixPaths27
import KiwiLean.S0047.FiniteSixPaths28
import KiwiLean.S0047.FiniteSixPaths29

/-! Coverage of six-row targets at degrees 26–29. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt26 {μ : YoungDiagram} (t : Tableau 26 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 16) μ :=
  six_row_coverage (i:=16) sixCones26 sixEx26 sixRegion26 sixCones26_valid sixEx26_valid t height thin

theorem sixAt27 {μ : YoungDiagram} (t : Tableau 27 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 17) μ :=
  six_row_coverage (i:=17) sixCones27 sixEx27 sixRegion27 sixCones27_valid sixEx27_valid t height thin

theorem sixAt28 {μ : YoungDiagram} (t : Tableau 28 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 18) μ :=
  six_row_coverage (i:=18) sixCones28 sixEx28 sixRegion28 sixCones28_valid sixEx28_valid t height thin

theorem sixAt29 {μ : YoungDiagram} (t : Tableau 29 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 19) μ :=
  six_row_coverage (i:=19) sixCones29 sixEx29 sixRegion29 sixCones29_valid sixEx29_valid t height thin

#print axioms sixAt29
end
end KiwiLean.S0047.FiniteCore
