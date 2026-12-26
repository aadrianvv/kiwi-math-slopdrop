import KiwiLean.S0047.FiniteSixValid60
import KiwiLean.S0047.FiniteSixPaths60
import KiwiLean.S0047.FiniteSixPaths61

/-! Coverage of six-row targets at degrees 60–61. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt60 {μ : YoungDiagram} (t : Tableau 60 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+11) :
    Both (finiteSource 50) μ :=
  six_row_coverage (i:=50) sixCones60 sixEx60 sixRegion60 sixCones60_valid sixEx60_valid t height thin

theorem sixAt61 {μ : YoungDiagram} (t : Tableau 61 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+10) :
    Both (finiteSource 51) μ :=
  six_row_coverage (i:=51) sixCones61 sixEx61 sixRegion61 sixCones61_valid sixEx61_valid t height thin

#print axioms sixAt61
end
end KiwiLean.S0047.FiniteCore
