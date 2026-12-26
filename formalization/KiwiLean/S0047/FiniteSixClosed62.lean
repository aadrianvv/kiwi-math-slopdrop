import KiwiLean.S0047.FiniteSixValid62
import KiwiLean.S0047.FiniteSixPaths62
import KiwiLean.S0047.FiniteSixPaths63
import KiwiLean.S0047.FiniteSixPaths64

/-! Coverage of six-row targets at degrees 62–64. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt62 {μ : YoungDiagram} (t : Tableau 62 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+11) :
    Both (finiteSource 52) μ :=
  six_row_coverage (i:=52) sixCones62 sixEx62 sixRegion62 sixCones62_valid sixEx62_valid t height thin

theorem sixAt63 {μ : YoungDiagram} (t : Tableau 63 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 53) μ :=
  six_row_coverage (i:=53) sixCones63 sixEx63 sixRegion63 sixCones63_valid sixEx63_valid t height thin

theorem sixAt64 {μ : YoungDiagram} (t : Tableau 64 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 54) μ :=
  six_row_coverage (i:=54) sixCones64 sixEx64 sixRegion64 sixCones64_valid sixEx64_valid t height thin

#print axioms sixAt64
end
end KiwiLean.S0047.FiniteCore
