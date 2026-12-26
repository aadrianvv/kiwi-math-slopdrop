import KiwiLean.S0047.FiniteSixValid37
import KiwiLean.S0047.FiniteSixPaths37
import KiwiLean.S0047.FiniteSixPaths38
import KiwiLean.S0047.FiniteSixPaths39

/-! Coverage of six-row targets at degrees 37–39. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt37 {μ : YoungDiagram} (t : Tableau 37 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 27) μ :=
  six_row_coverage (i:=27) sixCones37 sixEx37 sixRegion37 sixCones37_valid sixEx37_valid t height thin

theorem sixAt38 {μ : YoungDiagram} (t : Tableau 38 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 28) μ :=
  six_row_coverage (i:=28) sixCones38 sixEx38 sixRegion38 sixCones38_valid sixEx38_valid t height thin

theorem sixAt39 {μ : YoungDiagram} (t : Tableau 39 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+9) :
    Both (finiteSource 29) μ :=
  six_row_coverage (i:=29) sixCones39 sixEx39 sixRegion39 sixCones39_valid sixEx39_valid t height thin

#print axioms sixAt39
end
end KiwiLean.S0047.FiniteCore
