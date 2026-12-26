import KiwiLean.S0047.FiniteFiveSmallAtoms
import KiwiLean.S0047.FiniteFiveMiddleAtoms
import KiwiLean.S0047.FiniteFiveLargeAtoms
import KiwiLean.S0047.FiniteFiveFifteenAtoms

/-! Explicit signed paths for exceptional targets of height five. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fivePath46x0 : Both (rowsShape (finiteSourceRows 36)) (five 10 9 9 9 9) := by
  have h0 := fiveAtom3_2_1x2_1_1_1_1
  have h1 := five_join (w:=[3,3,3,3,2,1,1]) h0 fiveAtom3_3_3_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,8,7]) h1 fiveAtom3_3_3_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,8,7,3,3,2,1,1]) h2 fiveAtom3_3_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 36)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath47x0 : Both (rowsShape (finiteSourceRows 37)) (five 10 10 9 9 9) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 fiveAtom3_3_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,3,2,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,7,6,3,2,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 37)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath47x1 : Both (rowsShape (finiteSourceRows 37)) (five 10 10 10 9 8) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,3,2,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,7,6,3,2,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 37)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath47x2 : Both (rowsShape (finiteSourceRows 37)) (five 10 10 10 10 7) := by
  have h0 := fiveAtom4_2_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,3,2]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,3,2,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,7,6,3,2,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 37)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath47x3 : Both (rowsShape (finiteSourceRows 37)) (five 11 9 9 9 9) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 fiveAtom4_2_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,3,2,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,7,6,3,2,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 37)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath47x4 : Both (rowsShape (finiteSourceRows 37)) (five 11 10 10 10 6) := by
  have h0 := fiveAtom3_3_3_1x3_2_2_2_1
  have h1 := five_join (w:=[7,6,5,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,4,3,2,1]) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,7,6,3,2,1]) h2 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 37)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath47x5 : Both (rowsShape (finiteSourceRows 37)) (five 11 11 9 8 8) := by
  have h0 := fiveAtom4_2_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,3,2,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,7,6,3,2,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 37)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath49x0 : Both (rowsShape (finiteSourceRows 39)) (five 10 10 10 10 9) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[4,3,3,3,3,2,1]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,8,7,3]) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,8,7,6,3,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 39)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath49x1 : Both (rowsShape (finiteSourceRows 39)) (five 11 10 10 9 9) := by
  have h0 := fiveAtom3_3_2_1x3_2_2_1_1
  have h1 := five_join (w:=[4,3,3,3,3,2,1]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,8,7,3]) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,8,7,6,3,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 39)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath49x2 : Both (rowsShape (finiteSourceRows 39)) (five 11 10 10 10 8) := by
  have h0 := fiveAtom3_3_3_1x3_2_2_2_1
  have h1 := five_join (w:=[4,3,3,3,3,2,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,8,7,3]) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,8,7,6,3,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 39)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath49x3 : Both (rowsShape (finiteSourceRows 39)) (five 11 11 11 11 5) := by
  have h0 := fiveAtom4_4_4_1x3_3_3_3_1
  have h1 := five_join (w:=[8,7,6,5]) h0 fiveAtom4_4_3_2x3_3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,7,6,6,5,4,2,1]) h1 fiveAtom6_4_2_1x3_3_3_3_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,8,7,6,5,4,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 39)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath50x0 : Both (rowsShape (finiteSourceRows 40)) (five 10 10 10 10 10) := by
  have h0 := fiveAtom4_3_2_1x2_2_2_2_2
  have h1 := five_join (w:=[4,3,3,3,3,2,1,1]) h0 fiveAtom3_3_3_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,9,7,3]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,9,7,6,3,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 40)) h3 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath50x1 : Both (rowsShape (finiteSourceRows 40)) (five 11 10 10 10 9) := by
  have h0 := fiveAtom4_3_3x3_2_2_2_1
  have h1 := five_join (w:=[4,4,3,3,3,3]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,9,7,3]) h1 fiveAtom4_2_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,9,7,6,3,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 40)) h3 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath50x2 : Both (rowsShape (finiteSourceRows 40)) (five 11 11 11 11 6) := by
  have h0 := fiveAtom5_5_3x3_3_3_3_1
  have h1 := five_join (w:=[5,5,5,5,3,3]) h0 ⟨true,fiveAtom5_5_3x3_3_3_3_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,9,7,4,4]) h1 ⟨true,fiveAtom3_2_2_1_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,9,7,6,4,4,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 40)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath51x0 : Both (rowsShape (finiteSourceRows 41)) (five 11 10 10 10 10) := by
  have h0 := fiveAtom5_3_3x3_2_2_2_2
  have h1 := five_join (w:=[5,4,3,3,3,3]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,9,7,3,1]) h1 fiveAtom4_2_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,9,7,6,3,2,2,1]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 41)) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath51x1 : Both (rowsShape (finiteSourceRows 41)) (five 11 11 11 11 7) := by
  have h0 := fiveAtom5_5_3x3_3_3_3_1
  have h1 := five_join (w:=[5,5,5,5,3,3]) h0 ⟨true,fiveAtom5_5_3x3_3_3_3_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[11,9,7,5,4]) h1 fiveAtom4_2_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[11,9,7,6,5,4,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 41)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath52x0 : Both (rowsShape (finiteSourceRows 42)) (five 11 11 11 11 8) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[6,5,3,2,2]) h0 fiveAtom5_2_2x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,5,3,3,2,2,1]) h1 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[12,9,7,4,4,1]) h2 ⟨true,fiveAtom5_3_1_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,7,6,4,4,2,2,1]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 42)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath53x0 : Both (rowsShape (finiteSourceRows 43)) (five 11 11 11 10 10) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[3,3,3,3,2,2,1,1]) h0 fiveAtom3_3_3_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[12,9,7]) h1 fiveAtom3_3_3_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[12,9,7,6,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,7,6,5,4,2,2,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 43)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath59x0 : Both (rowsShape (finiteSourceRows 49)) (five 12 12 12 12 11) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[5,5,4,3,1,1]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,4,3]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,4,3,2,1,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,10,8,7,4,4,3,1]) h3 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 49)) h4 fiveAtom5_2_2_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath59x1 : Both (rowsShape (finiteSourceRows 49)) (five 13 13 13 13 7) := by
  have h0 := fiveAtom6_5_2x3_3_3_3_1
  have h1 := five_join (w:=[6,6,5,5,2,2]) h0 ⟨true,fiveAtom6_5_2x3_3_3_3_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,9,7,7,5,2]) h1 ⟨true,fiveAtom5_4_4x3_3_3_3_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,9,7,7,5,4,4,2,2]) h2 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,10,8,7,5,4,4,2,2]) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 49)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x1 : Both (rowsShape (finiteSourceRows 50)) (five 13 12 12 12 11) := by
  have h0 := fiveAtom5_4_1x3_2_2_2_1
  have h1 := five_join (w:=[5,5,4,4,1,1]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,5,3]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,5,3,2,1,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,4,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x2 : Both (rowsShape (finiteSourceRows 50)) (five 13 13 12 11 11) := by
  have h0 := fiveAtom5_4_1x3_3_2_1_1
  have h1 := five_join (w:=[5,5,4,4,1,1]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,5,3]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,5,3,2,1,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,4,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x3 : Both (rowsShape (finiteSourceRows 50)) (five 13 13 12 12 10) := by
  have h0 := fiveAtom5_5_1x3_3_2_2_1
  have h1 := five_join (w:=[6,4,4,4,3]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,7,7,6,1,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,5,3,2,1,1]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,4,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x4 : Both (rowsShape (finiteSourceRows 50)) (five 13 13 13 11 10) := by
  have h0 := fiveAtom5_5_1x3_3_3_1_1
  have h1 := five_join (w:=[6,4,4,4,3]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,7,7,6,1,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,5,3,2,1,1]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,4,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x5 : Both (rowsShape (finiteSourceRows 50)) (five 13 13 13 12 9) := by
  have h0 := fiveAtom5_5_2x3_3_3_2_1
  have h1 := five_join (w:=[5,5,5,3,2,1]) h0 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,5,3]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,5,3,2,1,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,4,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x6 : Both (rowsShape (finiteSourceRows 50)) (five 13 13 13 13 8) := by
  have h0 := fiveAtom5_4_4x3_3_3_3_1
  have h1 := five_join (w:=[6,6,5,4,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,7,7,6,5,2]) h1 ⟨true,fiveAtom5_5_3x3_3_3_3_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,8,7,7,6,4,3,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,6,4,2,1]) h3 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x7 : Both (rowsShape (finiteSourceRows 50)) (five 14 12 12 11 11) := by
  have h0 := fiveAtom5_4_1x4_2_2_1_1
  have h1 := five_join (w:=[5,5,4,4,1,1]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,5,3]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,5,3,2,1,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,4,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x8 : Both (rowsShape (finiteSourceRows 50)) (five 14 12 12 12 10) := by
  have h0 := fiveAtom5_4_1x3_2_2_2_1
  have h1 := five_join (w:=[5,5,4,4,1,1]) h0 ⟨true,fiveAtom5_4_1x3_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,5,3]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,7,6,5,3,2,1,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,4,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath61x0 : Both (rowsShape (finiteSourceRows 51)) (five 13 12 12 12 12) := by
  have h0 := fiveAtom3_2_1x2_1_1_1_1
  have h1 := five_join (w:=[6,3,2]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,4,4,3,2,2]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[6,5,4,4,4,3,2,2,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,10,8,7,3,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[12,10,8,7,6,3,2,2,1]) h4 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 51)) h5 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h6

theorem fivePath61x1 : Both (rowsShape (finiteSourceRows 51)) (five 13 13 13 13 9) := by
  have h0 := fiveAtom6_4_3x3_3_3_3_1
  have h1 := five_join (w:=[6,6,6,4,3,1]) h0 fiveAtom6_6_1x3_3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,6,6,4,3,2,2,1]) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[12,10,8,7,5,4]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,10,8,7,6,5,4,2,2]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 51)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath62x0 : Both (rowsShape (finiteSourceRows 52)) (five 13 13 12 12 12) := by
  have h0 := fiveAtom5_5_2x3_3_2_2_2
  have h1 := five_join (w:=[6,5,4,4,3]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,8,7,5,3,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,8,7,6,5,3,2,2,1]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,10,8,7,6,4,3,2]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 52)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath62x1 : Both (rowsShape (finiteSourceRows 52)) (five 13 13 13 12 11) := by
  have h0 := fiveAtom5_5_2x3_3_3_2_1
  have h1 := five_join (w:=[6,5,4,4,3]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,8,7,5,3,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,8,7,6,5,3,2,2,1]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,10,8,7,6,4,3,2]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 52)) h4 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h5

theorem fivePath62x2 : Both (rowsShape (finiteSourceRows 52)) (five 13 13 13 13 10) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,5,4,3,1]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,7,6,4,3,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,7,6,6,6,4,3,1,1]) h2 fiveAtom6_6_1x3_3_3_3_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,10,8,7,6,6,2,1]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 52)) h4 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  exact h5

theorem fivePath62x3 : Both (rowsShape (finiteSourceRows 52)) (five 14 12 12 12 12) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[6,3,3]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,4,3,3,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,7,5,3,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[9,7,7,6,5,3,2,2,1]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[12,10,8,7,6,4,3,1,1]) h4 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 52)) h5 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h6

theorem fivePath63x0 : Both (rowsShape (finiteSourceRows 53)) (five 13 13 13 12 12) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[4,4,4,3,2,1]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[4,4,4,4,4,3,2,2,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[13,10,8,7]) h2 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[13,10,8,7,6,2,2]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,5,4,2,2,1]) h4 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 53)) h5 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h6

theorem fivePath64x0 : Both (rowsShape (finiteSourceRows 54)) (five 13 13 13 13 12) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,6,4,3]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,6,5,3,2]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[7,6,6,6,5,3,2,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[13,10,8,7,6,4,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,6,4,2,2,1]) h4 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 54)) h5 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h6

theorem fivePath64x1 : Both (rowsShape (finiteSourceRows 54)) (five 14 13 13 12 12) := by
  have h0 := fiveAtom4_3_2x3_2_2_1_1
  have h1 := five_join (w:=[6,6,4,3]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,6,5,3,2]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[7,6,6,6,5,3,2,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[13,10,8,7,6,4,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,6,4,2,2,1]) h4 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 54)) h5 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h6

theorem fivePath64x2 : Both (rowsShape (finiteSourceRows 54)) (five 14 14 12 12 12) := by
  have h0 := fiveAtom3_3_3x3_3_1_1_1
  have h1 := five_join (w:=[7,6,6]) h0 fiveAtom3_3_3_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,6,5,3,2]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[7,6,6,6,5,3,2,2,1,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[13,10,8,7,6,4,1]) h3 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,6,4,2,2,1]) h4 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 54)) h5 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h6

theorem fivePath64x3 : Both (rowsShape (finiteSourceRows 54)) (five 14 14 14 11 11) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,4,4,3,1]) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,8,7,5,3,1,1]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[9,8,7,6,5,3,2,2,1,1]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,4,3,2,1]) h4 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 54)) h5 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h6

theorem fivePath64x4 : Both (rowsShape (finiteSourceRows 54)) (five 14 14 14 12 10) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,4,3,1]) h1 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,8,7,5,3,1,1]) h2 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h4 := five_join (w:=[9,8,7,6,5,3,2,2,1,1]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,4,3,2,1]) h4 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 54)) h5 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h6

theorem fivePath64x5 : Both (rowsShape (finiteSourceRows 54)) (five 14 14 14 13 9) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,4]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,3,2]) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,8,7,6,2,2,1]) h2 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[9,8,7,6,5,3,2,2,1,1]) h3 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,4,3,2,1]) h4 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 54)) h5 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h6

theorem fivePath64x6 : Both (rowsShape (finiteSourceRows 54)) (five 14 14 14 14 8) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,5,2,2,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,6,4,1,1]) h2 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,7,7,6,5,4,2,2,1,1]) h3 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h5 := five_join (w:=[13,10,8,7,6,4,3,1,1,1]) h4 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h6 := five_join (w:=(finiteSourceRows 54)) h5 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h6

theorem fivePath47x6 : Both (rowsShape (finiteSourceRows 37)) (five 11 11 11 11 3) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[5,5,4,3]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,6,5,2]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[7,7,6,6,4,3]) h2 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,8,7,6,5,4,2]) h3 ⟨true,fiveAtom5_2_1_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 37)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath60x0 : Both (rowsShape (finiteSourceRows 50)) (five 12 12 12 12 12) := by
  have h0 := fiveAtom6_5_4x3_3_3_3_3
  have h1 := five_join (w:=[6,5,5,4,4,1]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,8,7,6,4,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,8,7,7,6,6,4,2,1]) h2 fiveAtom7_6_2x3_3_3_3_3 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[12,9,8,7,6,6,4,2,1]) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 50)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

#print axioms fivePath60x0
end
end KiwiLean.S0047.FiniteCore
