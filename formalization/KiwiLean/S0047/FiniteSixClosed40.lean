import KiwiLean.S0047.FiniteSixValid40
import KiwiLean.S0047.FiniteSixPaths40
import KiwiLean.S0047.FiniteSixPaths41
import KiwiLean.S0047.FiniteSixPaths42
import KiwiLean.S0047.FiniteSixPaths43
import KiwiLean.S0047.FiniteSixPaths44

/-! Coverage of six-row targets at degrees 40–44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt40 {μ : YoungDiagram} (t : Tableau 40 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 30) μ :=
  six_row_coverage (i:=30) sixCones40 sixEx40 sixRegion40 sixCones40_valid sixEx40_valid t height thin

theorem sixAt41 {μ : YoungDiagram} (t : Tableau 41 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 31) μ :=
  six_row_coverage (i:=31) sixCones41 sixEx41 sixRegion41 sixCones41_valid sixEx41_valid t height thin

theorem sixAt42 {μ : YoungDiagram} (t : Tableau 42 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 32) μ :=
  six_row_coverage (i:=32) sixCones42 sixEx42 sixRegion42 sixCones42_valid sixEx42_valid t height thin

theorem sixAt43 {μ : YoungDiagram} (t : Tableau 43 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 33) μ :=
  six_row_coverage (i:=33) sixCones43 sixEx43 sixRegion43 sixCones43_valid sixEx43_valid t height thin

theorem sixAt44 {μ : YoungDiagram} (t : Tableau 44 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 34) μ :=
  six_row_coverage (i:=34) sixCones44 sixEx44 sixRegion44 sixCones44_valid sixEx44_valid t height thin

#print axioms sixAt44
end
end KiwiLean.S0047.FiniteCore
