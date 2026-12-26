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

theorem fivePath27x0 : Both (rowsShape (finiteSourceRows 17)) (five 6 6 5 5 5) := by
  have h0 := fiveAtom4_1_1_1x2_2_1_1_1
  have h1 := five_join (w:=[8,4,3,2]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath27x1 : Both (rowsShape (finiteSourceRows 17)) (five 6 6 6 5 4) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[8,6,4]) h0 fiveAtom3_3_3_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x2 : Both (rowsShape (finiteSourceRows 17)) (five 6 6 6 6 3) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[8,6,4]) h0 ⟨true,fiveAtom3_3_2_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x3 : Both (rowsShape (finiteSourceRows 17)) (five 7 5 5 5 5) := by
  have h0 := fiveAtom3_2_1_1x3_1_1_1_1
  have h1 := five_join (w:=[8,4,3,2]) h0 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath27x4 : Both (rowsShape (finiteSourceRows 17)) (five 7 6 5 5 4) := by
  have h0 := fiveAtom4_2_2x3_2_1_1_1
  have h1 := five_join (w:=[5,5,1,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom3_3_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x5 : Both (rowsShape (finiteSourceRows 17)) (five 7 6 6 4 4) := by
  have h0 := fiveAtom4_2_1_1_1x3_2_2_1_1
  have h1 := five_join (w:=[8,4,3,2]) h0 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath27x6 : Both (rowsShape (finiteSourceRows 17)) (five 7 6 6 5 3) := by
  have h0 := fiveAtom3_3_2_1x3_2_2_1_1
  have h1 := five_join (w:=[8,6,4]) h0 ⟨true,fiveAtom3_3_2_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x7 : Both (rowsShape (finiteSourceRows 17)) (five 7 6 6 6 2) := by
  have h0 := fiveAtom3_3_2_1_1x3_2_2_2_1
  have h1 := five_join (w:=[8,6,4]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x8 : Both (rowsShape (finiteSourceRows 17)) (five 7 7 5 4 4) := by
  have h0 := fiveAtom4_2_1_1_1x3_3_1_1_1
  have h1 := five_join (w:=[8,4,3,2]) h0 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath27x9 : Both (rowsShape (finiteSourceRows 17)) (five 7 7 5 5 3) := by
  have h0 := fiveAtom3_3_3x3_3_1_1_1
  have h1 := five_join (w:=[5,5,3]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[5,5,3,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,6,4,2,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 17)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath27x10 : Both (rowsShape (finiteSourceRows 17)) (five 7 7 6 4 3) := by
  have h0 := fiveAtom3_3_2_1_1x3_3_2_1_1
  have h1 := five_join (w:=[8,6,4]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x11 : Both (rowsShape (finiteSourceRows 17)) (five 7 7 6 6 1) := by
  have h0 := fiveAtom3_2_1_1x2_2_1_1_1
  have h1 := five_join (w:=[6,4,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,4,4,3,1,1]) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,6,4,3,1,1]) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 17)) h3 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath27x12 : Both (rowsShape (finiteSourceRows 17)) (five 7 7 7 3 3) := by
  have h0 := fiveAtom5_2_2_1_1x3_3_3_1_1
  have h1 := five_join (w:=[8,6,4,2,2]) h0 fiveAtom5_3_3x3_3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath27x13 : Both (rowsShape (finiteSourceRows 17)) (five 7 7 7 4 2) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[8,6,4]) h0 fiveAtom3_3_3_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x14 : Both (rowsShape (finiteSourceRows 17)) (five 8 5 5 5 4) := by
  have h0 := fiveAtom4_2_2x4_1_1_1_1
  have h1 := five_join (w:=[5,5,1,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,4,2,2]) h1 fiveAtom3_3_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 17)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath27x15 : Both (rowsShape (finiteSourceRows 17)) (five 8 6 5 4 4) := by
  have h0 := fiveAtom4_2_1_1_1x4_2_1_1_1
  have h1 := five_join (w:=[8,4,3,2]) h0 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath27x16 : Both (rowsShape (finiteSourceRows 17)) (five 8 7 4 4 4) := by
  have h0 := fiveAtom4_3_1_1_1x4_3_1_1_1
  have h1 := five_join (w:=[8,4,3,2]) h0 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath27x17 : Both (rowsShape (finiteSourceRows 17)) (five 9 6 4 4 4) := by
  have h0 := fiveAtom4_3_1_1_1x5_2_1_1_1
  have h1 := five_join (w:=[8,4,3,2]) h0 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 17)) h1 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x0 : Both (rowsShape (finiteSourceRows 18)) (five 6 6 6 5 5) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x1 : Both (rowsShape (finiteSourceRows 18)) (five 6 6 6 6 4) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x2 : Both (rowsShape (finiteSourceRows 18)) (five 7 6 5 5 5) := by
  have h0 := fiveAtom3_3_2x3_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x3 : Both (rowsShape (finiteSourceRows 18)) (five 7 6 6 5 4) := by
  have h0 := fiveAtom3_3_2_1x3_2_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x4 : Both (rowsShape (finiteSourceRows 18)) (five 7 6 6 6 3) := by
  have h0 := fiveAtom4_3_2_1x3_2_2_2_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x5 : Both (rowsShape (finiteSourceRows 18)) (five 7 7 5 5 4) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x6 : Both (rowsShape (finiteSourceRows 18)) (five 7 7 6 4 4) := by
  have h0 := fiveAtom4_3_2_1x3_3_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x7 : Both (rowsShape (finiteSourceRows 18)) (five 7 7 6 5 3) := by
  have h0 := fiveAtom4_3_2_1x3_3_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x8 : Both (rowsShape (finiteSourceRows 18)) (five 7 7 6 6 2) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_3x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x9 : Both (rowsShape (finiteSourceRows 18)) (five 7 7 7 4 3) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2_2x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x10 : Both (rowsShape (finiteSourceRows 18)) (five 7 7 7 5 2) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_3x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x11 : Both (rowsShape (finiteSourceRows 18)) (five 7 7 7 6 1) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[4,4,4,3,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,3]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 18)) h2 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath28x12 : Both (rowsShape (finiteSourceRows 18)) (five 8 5 5 5 5) := by
  have h0 := fiveAtom3_3_2x4_1_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x13 : Both (rowsShape (finiteSourceRows 18)) (five 8 6 5 5 4) := by
  have h0 := fiveAtom3_3_2_1x4_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x14 : Both (rowsShape (finiteSourceRows 18)) (five 8 6 6 4 4) := by
  have h0 := fiveAtom4_3_2_1x4_2_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x15 : Both (rowsShape (finiteSourceRows 18)) (five 8 6 6 5 3) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[4,3,3,3,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,1]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 18)) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath28x16 : Both (rowsShape (finiteSourceRows 18)) (five 8 6 6 6 2) := by
  have h0 := fiveAtom3_3_3_1x3_2_2_2_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_2x3_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x17 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 5 4 4) := by
  have h0 := fiveAtom4_3_2_1x4_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x18 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 5 5 3) := by
  have h0 := fiveAtom4_3_2_1x4_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x19 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 6 4 3) := by
  have h0 := fiveAtom3_3_2x3_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom4_3_2_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x20 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 6 5 2) := by
  have h0 := fiveAtom3_3_2_1x3_2_2_1_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_3x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x21 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 6 6 1) := by
  have h0 := fiveAtom4_3_3x3_2_2_2_1
  have h1 := five_join (w:=[7,6,5,2]) h0 fiveAtom4_3_2_1x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x22 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 7 3 3) := by
  have h0 := fiveAtom3_3_2_1x3_2_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 fiveAtom4_4_3x3_3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x23 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 7 4 2) := by
  have h0 := fiveAtom3_3_2_1x3_2_2_1_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_3x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x24 : Both (rowsShape (finiteSourceRows 18)) (five 8 7 7 5 1) := by
  have h0 := fiveAtom3_2_1x2_1_1_1_1
  have h1 := five_join (w:=[4,3,3,2,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,2]) h1 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 18)) h2 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath28x25 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 4 4 4) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x3_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x26 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 5 4 3) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom4_3_2x3_3_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x27 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 5 5 2) := by
  have h0 := fiveAtom3_3_3x3_3_1_1_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_2_1x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x28 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 6 3 3) := by
  have h0 := fiveAtom4_3_3x3_3_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x3_3_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x29 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 6 4 2) := by
  have h0 := fiveAtom3_3_3x3_3_1_1_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_2_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x30 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 6 5 1) := by
  have h0 := fiveAtom4_3_3x3_3_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 fiveAtom4_3_2_1x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x31 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 7 3 2) := by
  have h0 := fiveAtom4_3_3x3_3_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 fiveAtom4_3_2_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x32 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 7 4 1) := by
  have h0 := fiveAtom4_3_3x3_3_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 fiveAtom4_3_2_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x33 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 8 2 2) := by
  have h0 := fiveAtom7_5_2x4_4_4_1_1
  have h1 := five_join (w:=(finiteSourceRows 18)) h0 fiveAtom6_4_3_1x4_4_4_1_1 (by decide) (by decide +kernel)
  exact h1

theorem fivePath28x34 : Both (rowsShape (finiteSourceRows 18)) (five 8 8 8 3 1) := by
  have h0 := fiveAtom4_2_1_1x2_2_2_1_1
  have h1 := five_join (w:=[7,5,3,2,1]) h0 fiveAtom5_3_2x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom6_4x3_3_3_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x35 : Both (rowsShape (finiteSourceRows 18)) (five 9 5 5 5 4) := by
  have h0 := fiveAtom3_3_2_1x5_1_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x36 : Both (rowsShape (finiteSourceRows 18)) (five 9 6 5 4 4) := by
  have h0 := fiveAtom4_3_2_1x5_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x37 : Both (rowsShape (finiteSourceRows 18)) (five 9 6 5 5 3) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[4,3,3,3,1]) h0 fiveAtom4_3x3_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,1]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 18)) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath28x38 : Both (rowsShape (finiteSourceRows 18)) (five 9 6 6 4 3) := by
  have h0 := fiveAtom3_3_2x4_1_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom4_3_2_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x39 : Both (rowsShape (finiteSourceRows 18)) (five 9 6 6 5 2) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[3,3,3,2,1]) h0 fiveAtom3_2x2_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,1]) h1 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 18)) h2 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h3

theorem fivePath28x40 : Both (rowsShape (finiteSourceRows 18)) (five 9 6 6 6 1) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[3,3,3,2,1]) h0 fiveAtom3_2x2_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,2]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 18)) h2 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath28x41 : Both (rowsShape (finiteSourceRows 18)) (five 9 7 4 4 4) := by
  have h0 := fiveAtom3_3_2_1x4_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x3_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x42 : Both (rowsShape (finiteSourceRows 18)) (five 9 7 5 4 3) := by
  have h0 := fiveAtom3_3_2_1x4_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom4_3_2x3_3_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x43 : Both (rowsShape (finiteSourceRows 18)) (five 9 7 5 5 2) := by
  have h0 := fiveAtom3_3_2_1x4_2_1_1_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_3x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x44 : Both (rowsShape (finiteSourceRows 18)) (five 9 7 6 3 3) := by
  have h0 := fiveAtom4_3_3x4_2_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x3_3_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x45 : Both (rowsShape (finiteSourceRows 18)) (five 9 7 7 3 2) := by
  have h0 := fiveAtom4_3_3x4_2_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 fiveAtom4_3_2_1x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x46 : Both (rowsShape (finiteSourceRows 18)) (five 9 8 4 4 3) := by
  have h0 := fiveAtom4_3_2_1x4_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x47 : Both (rowsShape (finiteSourceRows 18)) (five 9 8 5 3 3) := by
  have h0 := fiveAtom4_3_3x4_3_1_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x3_3_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x48 : Both (rowsShape (finiteSourceRows 18)) (five 9 9 4 3 3) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x3_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom5_3_2x3_3_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x49 : Both (rowsShape (finiteSourceRows 18)) (five 10 5 5 4 4) := by
  have h0 := fiveAtom4_3_2_1x6_1_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x50 : Both (rowsShape (finiteSourceRows 18)) (five 10 5 5 5 3) := by
  have h0 := fiveAtom4_3_1x4_1_1_1_1
  have h1 := five_join (w:=[4,3,3,3,1]) h0 fiveAtom3_3x3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,1]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 18)) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath28x51 : Both (rowsShape (finiteSourceRows 18)) (five 10 6 4 4 4) := by
  have h0 := fiveAtom3_3_2_1x5_1_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x3_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x52 : Both (rowsShape (finiteSourceRows 18)) (five 10 6 5 4 3) := by
  have h0 := fiveAtom3_3_2_1x5_1_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom4_3_2x3_3_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x53 : Both (rowsShape (finiteSourceRows 18)) (five 10 6 5 5 2) := by
  have h0 := fiveAtom3_3_2_1x5_1_1_1_1
  have h1 := five_join (w:=[7,6,5,1]) h0 fiveAtom4_3_3x3_3_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x54 : Both (rowsShape (finiteSourceRows 18)) (five 10 6 6 3 3) := by
  have h0 := fiveAtom4_3_3x4_2_2_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x4_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x55 : Both (rowsShape (finiteSourceRows 18)) (five 10 7 4 4 3) := by
  have h0 := fiveAtom4_3_2_1x5_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x56 : Both (rowsShape (finiteSourceRows 18)) (five 10 7 5 3 3) := by
  have h0 := fiveAtom4_3_3x5_2_1_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x3_3_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x57 : Both (rowsShape (finiteSourceRows 18)) (five 10 8 4 3 3) := by
  have h0 := fiveAtom4_3_3x4_3_1_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x4_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x58 : Both (rowsShape (finiteSourceRows 18)) (five 10 9 3 3 3) := by
  have h0 := fiveAtom4_3_2_1x4_3_1_1_1
  have h1 := five_join (w:=[7,5,4,3]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom6_2_1x3_3_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x59 : Both (rowsShape (finiteSourceRows 18)) (five 11 6 4 4 3) := by
  have h0 := fiveAtom4_3_2_1x6_1_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x60 : Both (rowsShape (finiteSourceRows 18)) (five 11 6 5 3 3) := by
  have h0 := fiveAtom4_3_3x6_1_1_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x3_3_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x61 : Both (rowsShape (finiteSourceRows 18)) (five 11 7 4 3 3) := by
  have h0 := fiveAtom4_3_3x5_2_1_1_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x4_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x62 : Both (rowsShape (finiteSourceRows 18)) (five 11 8 3 3 3) := by
  have h0 := fiveAtom4_3_2_1x5_2_1_1_1
  have h1 := five_join (w:=[7,5,4,3]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom6_2_1x3_3_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath28x63 : Both (rowsShape (finiteSourceRows 18)) (five 12 7 3 3 3) := by
  have h0 := fiveAtom4_3_2_1x6_1_1_1_1
  have h1 := five_join (w:=[7,5,4,3]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 18)) h1 fiveAtom6_2_1x3_3_1_1_1 (by decide) (by decide +kernel)
  exact h2

#print axioms fivePath27x0
end
end KiwiLean.S0047.FiniteCore
