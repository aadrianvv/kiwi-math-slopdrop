import KiwiLean.S0047.FiniteFiveLowNineAtoms
import KiwiLean.S0047.FiniteFiveLowTenAtoms
import KiwiLean.S0047.FiniteFiveLowMiddleAtoms
import KiwiLean.S0047.FiniteFiveLowLargeAtoms
import KiwiLean.S0047.FiniteFivePaths

/-! Explicit signed paths for exceptional targets of height five. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fivePath29x0 : Both (rowsShape (finiteSourceRows 19)) (five 6 6 6 6 5) := by
  have h0 := fiveAtom4_2_2_1x2_2_2_2_1
  have h1 := five_join (w:=[8,5,3,3]) h0 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 19)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath29x1 : Both (rowsShape (finiteSourceRows 19)) (five 7 6 6 5 5) := by
  have h0 := fiveAtom4_2_2_1x3_2_2_1_1
  have h1 := five_join (w:=[8,5,3,3]) h0 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 19)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath29x2 : Both (rowsShape (finiteSourceRows 19)) (five 7 6 6 6 4) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[5,4,3,1,1]) h0 fiveAtom3_2x2_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,3,2]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 19)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath29x3 : Both (rowsShape (finiteSourceRows 19)) (five 7 7 5 5 5) := by
  have h0 := fiveAtom4_2_2_1x3_3_1_1_1
  have h1 := five_join (w:=[8,5,3,3]) h0 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 19)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath29x4 : Both (rowsShape (finiteSourceRows 19)) (five 7 7 6 5 4) := by
  have h0 := fiveAtom5_3_2x3_3_2_1_1
  have h1 := five_join (w:=[5,5,2,1,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,3,2]) h1 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 19)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath29x5 : Both (rowsShape (finiteSourceRows 19)) (five 7 7 6 6 3) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[5,4,3,3]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,3,2]) h1 ⟨true,fiveAtom5_2_1_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 19)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath29x6 : Both (rowsShape (finiteSourceRows 19)) (five 7 7 7 4 4) := by
  have h0 := fiveAtom4_4_1_1_1x3_3_3_1_1
  have h1 := five_join (w:=[8,5,3,3]) h0 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 19)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath29x7 : Both (rowsShape (finiteSourceRows 19)) (five 7 7 7 5 3) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[5,5,4,3,2]) h0 fiveAtom5_5x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,3,2]) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 19)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath29x8 : Both (rowsShape (finiteSourceRows 19)) (five 7 7 7 6 2) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[5,4,3,3,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,3,2]) h1 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 19)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath29x9 : Both (rowsShape (finiteSourceRows 19)) (five 7 7 7 7 1) := by
  have h0 := fiveAtom5_2_1_1x2_2_2_2_1
  have h1 := five_join (w:=[5,4,4,2,1,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,3,3,1]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 19)) h2 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath29x10 : Both (rowsShape (finiteSourceRows 19)) (five 8 6 5 5 5) := by
  have h0 := fiveAtom4_2_2_1x4_2_1_1_1
  have h1 := five_join (w:=[8,5,3,3]) h0 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 19)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath29x11 : Both (rowsShape (finiteSourceRows 19)) (five 9 5 5 5 5) := by
  have h0 := fiveAtom4_2_2_1x5_1_1_1_1
  have h1 := five_join (w:=[8,5,3,3]) h0 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 19)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath30x0 : Both (rowsShape (finiteSourceRows 20)) (five 6 6 6 6 6) := by
  have h0 := fiveAtom4_3_2_1x2_2_2_2_2
  have h1 := five_join (w:=[8,5,4,3]) h0 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 20)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath30x1 : Both (rowsShape (finiteSourceRows 20)) (five 7 6 6 6 5) := by
  have h0 := fiveAtom4_4_1_1x3_2_2_2_1
  have h1 := five_join (w:=[8,5,4,3]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 20)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath30x2 : Both (rowsShape (finiteSourceRows 20)) (five 7 7 6 5 5) := by
  have h0 := fiveAtom4_4_1_1x3_3_2_1_1
  have h1 := five_join (w:=[8,5,4,3]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 20)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath30x3 : Both (rowsShape (finiteSourceRows 20)) (five 7 7 6 6 4) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[4,4,4,2,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,5,4,3]) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 20)) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath30x4 : Both (rowsShape (finiteSourceRows 20)) (five 7 7 7 5 4) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[5,4,4,2]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,4,2]) h1 ⟨true,fiveAtom5_3_1_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 20)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath30x5 : Both (rowsShape (finiteSourceRows 20)) (five 7 7 7 6 3) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[5,5,4,2]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,4,2]) h1 ⟨true,fiveAtom4_3_1_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 20)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath30x6 : Both (rowsShape (finiteSourceRows 20)) (five 7 7 7 7 2) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[5,4,4,3,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,4,2]) h1 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 20)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath30x7 : Both (rowsShape (finiteSourceRows 20)) (five 8 7 5 5 5) := by
  have h0 := fiveAtom4_4_1_1x4_3_1_1_1
  have h1 := five_join (w:=[8,5,4,3]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 20)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath31x0 : Both (rowsShape (finiteSourceRows 21)) (five 7 6 6 6 6) := by
  have h0 := fiveAtom3_2_1x2_1_1_1_1
  have h1 := five_join (w:=[6,3,2]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,4,3,2,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,6,5,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 21)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath31x1 : Both (rowsShape (finiteSourceRows 21)) (five 7 7 6 6 5) := by
  have h0 := fiveAtom3_2_1_1x2_2_1_1_1
  have h1 := five_join (w:=[6,4,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,4,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,6,5,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 21)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath31x2 : Both (rowsShape (finiteSourceRows 21)) (five 7 7 7 5 5) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,3,2]) h0 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,6,5,3,2,1]) h1 fiveAtom4_3_1_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 21)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath31x3 : Both (rowsShape (finiteSourceRows 21)) (five 7 7 7 6 4) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,4,3,2,1]) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,6,5,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 21)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath31x4 : Both (rowsShape (finiteSourceRows 21)) (five 7 7 7 7 3) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[6,5,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,4,3,2,1]) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,6,5,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 21)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath32x0 : Both (rowsShape (finiteSourceRows 22)) (five 7 7 6 6 6) := by
  have h0 := fiveAtom3_2_1_1x2_2_1_1_1
  have h1 := five_join (w:=[9,6,2]) h0 fiveAtom3_2_2_2_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,6,5,4,2,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 22)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath32x1 : Both (rowsShape (finiteSourceRows 22)) (five 7 7 7 6 5) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,4,4,2,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,6,5,4,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 22)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath32x2 : Both (rowsShape (finiteSourceRows 22)) (five 7 7 7 7 4) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[6,5,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,4,4,2,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,6,5,4,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 22)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x0 : Both (rowsShape (finiteSourceRows 23)) (five 7 7 7 6 6) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[9,7,2]) h0 fiveAtom3_2_2_2_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,3,2,2]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 23)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath33x1 : Both (rowsShape (finiteSourceRows 23)) (five 7 7 7 7 5) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,6,4,3]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,4,3,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,2,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x2 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 6 6 5) := by
  have h0 := fiveAtom4_3_2x3_3_1_1_1
  have h1 := five_join (w:=[6,6,4,3]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,4,3,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,2,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x3 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 7 5 5) := by
  have h0 := fiveAtom3_2_2_2_1x3_3_2_1_1
  have h1 := five_join (w:=[9,7,2]) h0 ⟨true,fiveAtom3_2_2_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,3,2,2]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 23)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath33x4 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 7 6 4) := by
  have h0 := fiveAtom4_4_2x3_3_2_1_1
  have h1 := five_join (w:=[6,6,4,3]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,4,3,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,2,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x5 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 7 7 3) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,6,4,3]) h0 fiveAtom4_4_2x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,4,3,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,2,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x6 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 8 5 4) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[9,7,2]) h0 fiveAtom3_2_2_2_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,3,2,2]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 23)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath33x7 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 8 6 3) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,6,4,3]) h0 fiveAtom4_4_2x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,4,3,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,2,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x8 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 8 7 2) := by
  have h0 := fiveAtom4_2_1_1x2_2_2_1_1
  have h1 := five_join (w:=[4,4,4,2,1,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,3]) h1 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,2,2]) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x9 : Both (rowsShape (finiteSourceRows 23)) (five 8 8 8 8 1) := by
  have h0 := fiveAtom3_2_2_1_1x2_2_2_2_1
  have h1 := five_join (w:=[7,5,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,2,1,1]) h1 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,3,1,1]) h2 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x10 : Both (rowsShape (finiteSourceRows 23)) (five 9 9 7 7 1) := by
  have h0 := fiveAtom3_3_3x3_3_1_1_1
  have h1 := five_join (w:=[7,5,5]) h0 fiveAtom3_3_1_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,3,3,1,1]) h1 fiveAtom3_3_1_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,3,3,1,1]) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 23)) h3 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath33x11 : Both (rowsShape (finiteSourceRows 23)) (five 9 9 9 3 3) := by
  have h0 := fiveAtom4_2_2_2_1x3_3_3_1_1
  have h1 := five_join (w:=[9,7,2,2,1,1]) h0 fiveAtom6_2_2_1x3_3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 23)) h1 fiveAtom5_3_3x3_3_3_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath34x0 : Both (rowsShape (finiteSourceRows 24)) (five 7 7 7 7 6) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[6,4,4,3,2]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,4,2,2]) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 24)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath34x1 : Both (rowsShape (finiteSourceRows 24)) (five 8 7 7 6 6) := by
  have h0 := fiveAtom5_3_1x3_2_2_1_1
  have h1 := five_join (w:=[6,4,4,3,2]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,4,2,2]) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 24)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath34x2 : Both (rowsShape (finiteSourceRows 24)) (five 8 7 7 7 5) := by
  have h0 := fiveAtom3_3_2_2x3_2_2_2_1
  have h1 := five_join (w:=[6,6,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,4,4,2,2]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,5,4,2,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 24)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath34x3 : Both (rowsShape (finiteSourceRows 24)) (five 8 8 8 5 5) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[4,4,3,2,2,1]) h0 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,3]) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 24)) h2 fiveAtom4_2_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath34x4 : Both (rowsShape (finiteSourceRows 24)) (five 8 8 8 6 4) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,4,4,3,2]) h0 fiveAtom6_4x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,4,2,2]) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 24)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath35x0 : Both (rowsShape (finiteSourceRows 25)) (five 7 7 7 7 7) := by
  have h0 := fiveAtom4_3_2_1x2_2_2_2_2
  have h1 := five_join (w:=[7,4,3,1]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,3,2,2,1]) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,5,3,2,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 25)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath35x1 : Both (rowsShape (finiteSourceRows 25)) (five 8 7 7 7 6) := by
  have h0 := fiveAtom4_3_2_1x3_2_2_2_1
  have h1 := five_join (w:=[7,4,3,1]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,3,2,2,1]) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,5,3,2,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 25)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath35x2 : Both (rowsShape (finiteSourceRows 25)) (five 8 8 8 6 5) := by
  have h0 := fiveAtom4_2_1_1x2_2_2_1_1
  have h1 := five_join (w:=[7,4,3,1]) h0 fiveAtom3_3_1x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,3,2,2,1]) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,5,3,2,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 25)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath35x3 : Both (rowsShape (finiteSourceRows 25)) (five 8 8 8 7 4) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[5,4,2,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,3,1]) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[7,6,4,3,2,2,1]) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,7,5,3,2,2,1]) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 25)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath35x4 : Both (rowsShape (finiteSourceRows 25)) (five 8 8 8 8 3) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[5,4,4,3,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,3,1]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[7,6,4,3,2,2,1]) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,7,5,3,2,2,1]) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 25)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath35x5 : Both (rowsShape (finiteSourceRows 25)) (five 9 9 9 4 4) := by
  have h0 := fiveAtom4_4_2_1x3_3_3_1_1
  have h1 := five_join (w:=[10,7,3,2]) h0 fiveAtom3_2_2_2_1_1x3_3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,7,5,3,2,2,1]) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 25)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

#print axioms fivePath29x0
end
end KiwiLean.S0047.FiniteCore
