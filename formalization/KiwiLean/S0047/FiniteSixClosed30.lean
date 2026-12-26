import KiwiLean.S0047.FiniteSixValid30
import KiwiLean.S0047.FiniteSixPaths30
import KiwiLean.S0047.FiniteSixPaths31
import KiwiLean.S0047.FiniteSixPaths32
import KiwiLean.S0047.FiniteSixPaths33
import KiwiLean.S0047.FiniteSixPaths34
import KiwiLean.S0047.FiniteSixPaths35

/-! Coverage of six-row targets at degrees 30–35. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAt30 {μ : YoungDiagram} (t : Tableau 30 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 20) μ :=
  six_row_coverage (i:=20) sixCones30 sixEx30 sixRegion30 sixCones30_valid sixEx30_valid t height thin

theorem sixAt31 {μ : YoungDiagram} (t : Tableau 31 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 21) μ :=
  six_row_coverage (i:=21) sixCones31 sixEx31 sixRegion31 sixCones31_valid sixEx31_valid t height thin

theorem sixAt32 {μ : YoungDiagram} (t : Tableau 32 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 22) μ :=
  six_row_coverage (i:=22) sixCones32 sixEx32 sixRegion32 sixCones32_valid sixEx32_valid t height thin

theorem sixAt33 {μ : YoungDiagram} (t : Tableau 33 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 23) μ :=
  six_row_coverage (i:=23) sixCones33 sixEx33 sixRegion33 sixCones33_valid sixEx33_valid t height thin

theorem sixAt34 {μ : YoungDiagram} (t : Tableau 34 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 24) μ :=
  six_row_coverage (i:=24) sixCones34 sixEx34 sixRegion34 sixCones34_valid sixEx34_valid t height thin

theorem sixAt35 {μ : YoungDiagram} (t : Tableau 35 μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 25) μ :=
  six_row_coverage (i:=25) sixCones35 sixEx35 sixRegion35 sixCones35_valid sixEx35_valid t height thin

#print axioms sixAt35
end
end KiwiLean.S0047.FiniteCore
