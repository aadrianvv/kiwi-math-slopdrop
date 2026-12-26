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

theorem fivePath37x0 : Both (rowsShape (finiteSourceRows 27)) (five 8 8 7 7 7) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 fiveAtom3_3_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x1 : Both (rowsShape (finiteSourceRows 27)) (five 8 8 8 7 6) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x2 : Both (rowsShape (finiteSourceRows 27)) (five 8 8 8 8 5) := by
  have h0 := fiveAtom4_2_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,3,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x3 : Both (rowsShape (finiteSourceRows 27)) (five 9 7 7 7 7) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 fiveAtom4_2_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x4 : Both (rowsShape (finiteSourceRows 27)) (five 9 8 7 7 6) := by
  have h0 := fiveAtom3_2_2_1x3_2_1_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x5 : Both (rowsShape (finiteSourceRows 27)) (five 9 8 8 6 6) := by
  have h0 := fiveAtom4_2_2_1x3_2_2_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x6 : Both (rowsShape (finiteSourceRows 27)) (five 9 8 8 7 5) := by
  have h0 := fiveAtom3_2_1x2_1_1_1_1
  have h1 := five_join (w:=[4,3,3,2,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,3,1]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[7,6,5,3,3,2,1]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,7,6,3,3,2,1]) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 27)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath37x7 : Both (rowsShape (finiteSourceRows 27)) (five 9 8 8 8 4) := by
  have h0 := fiveAtom3_3_3_1x3_2_2_2_1
  have h1 := five_join (w:=[7,6,5]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 ⟨true,fiveAtom3_3_2_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x8 : Both (rowsShape (finiteSourceRows 27)) (five 9 9 9 5 5) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[4,3,3,3,1,1,1]) h0 fiveAtom3_3_1_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,7,6,1]) h1 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x9 : Both (rowsShape (finiteSourceRows 27)) (five 9 9 9 9 1) := by
  have h0 := fiveAtom4_2_1_1_1x2_2_2_2_1
  have h1 := five_join (w:=[7,4,1,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,4,4,3,1,1,1]) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,1,1,1]) h2 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x10 : Both (rowsShape (finiteSourceRows 27)) (five 10 7 7 7 6) := by
  have h0 := fiveAtom3_2_2_1x4_1_1_1_1
  have h1 := five_join (w:=[7,6,3,1]) h0 ⟨true,fiveAtom4_3_2x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,3,3,2,1]) h1 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,3,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath37x11 : Both (rowsShape (finiteSourceRows 27)) (five 10 10 8 8 1) := by
  have h0 := fiveAtom4_2_1_1_1x3_3_1_1_1
  have h1 := five_join (w:=[7,4,1,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,4,4,3,1,1,1]) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,3,1,1,1]) h2 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 27)) h3 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath38x0 : Both (rowsShape (finiteSourceRows 28)) (five 8 8 8 7 7) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,3,2,1,1]) h0 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,3,2,1]) h1 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 28)) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath38x1 : Both (rowsShape (finiteSourceRows 28)) (five 8 8 8 8 6) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[6,5,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,3,2,1]) h1 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,4,2]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 28)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath38x2 : Both (rowsShape (finiteSourceRows 28)) (five 9 8 7 7 7) := by
  have h0 := fiveAtom3_3_2x3_2_1_1_1
  have h1 := five_join (w:=[6,4,3]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,4,1,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,4,2]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 28)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath38x3 : Both (rowsShape (finiteSourceRows 28)) (five 9 8 8 7 6) := by
  have h0 := fiveAtom3_2_2_2x3_2_2_1_1
  have h1 := five_join (w:=[6,6,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,4,1,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,4,2]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 28)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath38x4 : Both (rowsShape (finiteSourceRows 28)) (five 9 8 8 8 5) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,6,5,2]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,5,4,2]) h1 fiveAtom5_4x3_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,4,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 28)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath38x5 : Both (rowsShape (finiteSourceRows 28)) (five 9 9 9 9 2) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,5,4,2]) h0 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,5,2,1]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,4,2]) h2 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 28)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath38x6 : Both (rowsShape (finiteSourceRows 28)) (five 10 7 7 7 7) := by
  have h0 := fiveAtom3_3_2x4_1_1_1_1
  have h1 := five_join (w:=[6,4,3]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,4,1,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,4,2]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 28)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath39x0 : Both (rowsShape (finiteSourceRows 29)) (five 8 8 8 8 7) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[6,4,4,3,2]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,6,5,1,1]) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 29)) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath39x1 : Both (rowsShape (finiteSourceRows 29)) (five 9 8 8 7 7) := by
  have h0 := fiveAtom5_2_2x3_2_2_1_1
  have h1 := five_join (w:=[5,5,4,2,2,1]) h0 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,5,3]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 29)) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath39x2 : Both (rowsShape (finiteSourceRows 29)) (five 9 8 8 8 6) := by
  have h0 := fiveAtom5_4_1x3_2_2_2_1
  have h1 := five_join (w:=[5,5,4,2,2,1]) h0 fiveAtom5_2_2x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,5,3]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 29)) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath39x3 : Both (rowsShape (finiteSourceRows 29)) (five 9 9 9 6 6) := by
  have h0 := fiveAtom5_4_2x3_3_3_1_1
  have h1 := five_join (w:=[5,5,4,2,2,1]) h0 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[9,7,5,5,3]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 29)) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h3

theorem fivePath39x4 : Both (rowsShape (finiteSourceRows 29)) (five 9 9 9 9 3) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,5,4,2]) h0 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,5,2,1]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,5,2]) h2 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 29)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath39x5 : Both (rowsShape (finiteSourceRows 29)) (five 10 8 8 8 5) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,6,5,2]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,5,5,2]) h1 fiveAtom5_5x4_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,5,2]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 29)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath39x6 : Both (rowsShape (finiteSourceRows 29)) (five 10 9 9 9 2) := by
  have h0 := fiveAtom4_3_3x3_2_2_2_1
  have h1 := five_join (w:=[6,5,5,2]) h0 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,5,3,1]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,5,2]) h2 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 29)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath39x7 : Both (rowsShape (finiteSourceRows 29)) (five 10 10 9 9 1) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[6,5,3,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,5,5,4,2,1]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,3,1]) h2 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 29)) h3 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath39x8 : Both (rowsShape (finiteSourceRows 29)) (five 11 7 7 7 7) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[6,4,4]) h0 ⟨true,fiveAtom3_3_1x3_1_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[6,6,5,5,1,1]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[9,7,6,5,5,2]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 29)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath40x0 : Both (rowsShape (finiteSourceRows 30)) (five 8 8 8 8 8) := by
  have h0 := fiveAtom4_3_2_1x2_2_2_2_2
  have h1 := five_join (w:=[7,6,5,2]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,5,4,2,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,4,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 30)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath40x1 : Both (rowsShape (finiteSourceRows 30)) (five 9 8 8 8 7) := by
  have h0 := fiveAtom4_3_3x3_2_2_2_1
  have h1 := five_join (w:=[7,6,5,2]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,5,4,2,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,4,2,1]) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 30)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath40x2 : Both (rowsShape (finiteSourceRows 30)) (five 9 9 9 9 4) := by
  have h0 := fiveAtom4_3_1_1x2_2_2_2_1
  have h1 := five_join (w:=[4,4,3,3,1,1,1]) h0 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,7,6,2]) h1 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,4,2,1]) h2 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 30)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x0 : Both (rowsShape (finiteSourceRows 31)) (five 9 8 8 8 8) := by
  have h0 := fiveAtom3_2_1x2_1_1_1_1
  have h1 := five_join (w:=[6,5,4,1]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,5,3,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,5,2,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x1 : Both (rowsShape (finiteSourceRows 31)) (five 9 9 8 8 7) := by
  have h0 := fiveAtom4_3_2x2_2_2_2_1
  have h1 := five_join (w:=[6,5,4,1]) h0 fiveAtom3_3_1x2_2_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,5,3,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,5,2,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x2 : Both (rowsShape (finiteSourceRows 31)) (five 9 9 9 7 7) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,5,3,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,5,2,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x3 : Both (rowsShape (finiteSourceRows 31)) (five 9 9 9 8 6) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[6,5,4,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,5,3,1]) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,5,2,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x4 : Both (rowsShape (finiteSourceRows 31)) (five 9 9 9 9 5) := by
  have h0 := fiveAtom4_3_1_1x2_2_2_2_1
  have h1 := five_join (w:=[7,4,4,2]) h0 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,5,5,1,1,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,5,2,1]) h2 fiveAtom5_3_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x5 : Both (rowsShape (finiteSourceRows 31)) (five 10 9 9 9 4) := by
  have h0 := fiveAtom5_3_1x2_2_2_2_1
  have h1 := five_join (w:=[6,5,5,1,1]) h0 fiveAtom3_3_3x3_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,5,3,1]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,5,2,1]) h2 fiveAtom6_2_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x6 : Both (rowsShape (finiteSourceRows 31)) (five 10 10 10 10 1) := by
  have h0 := fiveAtom4_3_1_1x2_2_2_2_1
  have h1 := five_join (w:=[7,5,4,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,4,2,1,1]) h1 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,3,1,1]) h2 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x7 : Both (rowsShape (finiteSourceRows 31)) (five 11 11 9 9 1) := by
  have h0 := fiveAtom4_3_1_1x3_3_1_1_1
  have h1 := five_join (w:=[7,5,4,1]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,5,4,2,1,1]) h1 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,7,6,5,3,1,1]) h2 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 31)) h3 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h4

theorem fivePath41x8 : Both (rowsShape (finiteSourceRows 31)) (five 11 11 11 4 4) := by
  have h0 := fiveAtom3_3_3_1_1x3_3_3_1_1
  have h1 := five_join (w:=[10,7,5]) h0 fiveAtom3_3_2_2_1x3_3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,7,6,5,3,1,1]) h1 ⟨true,fiveAtom6_3_1_1x3_3_3_1_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 31)) h2 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath42x0 : Both (rowsShape (finiteSourceRows 32)) (five 9 9 8 8 8) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[4,4,3,2,2,1,1]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,4]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,4,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 32)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath42x1 : Both (rowsShape (finiteSourceRows 32)) (five 9 9 9 8 7) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[4,4,4,3,1,1]) h0 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,4]) h1 fiveAtom4_2_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,4,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 32)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath42x2 : Both (rowsShape (finiteSourceRows 32)) (five 9 9 9 9 6) := by
  have h0 := fiveAtom4_3_1_1x2_2_2_2_1
  have h1 := five_join (w:=[4,4,4,3,1,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,4]) h1 fiveAtom4_2_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,4,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 32)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath42x3 : Both (rowsShape (finiteSourceRows 32)) (five 10 8 8 8 8) := by
  have h0 := fiveAtom3_2_2x3_1_1_1_1
  have h1 := five_join (w:=[4,4,3,2,2,2]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,4]) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,4,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 32)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath43x0 : Both (rowsShape (finiteSourceRows 33)) (five 9 9 9 8 8) := by
  have h0 := fiveAtom4_2_1_1x2_2_2_1_1
  have h1 := five_join (w:=[4,4,4,2,2,1,1]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,5]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,5,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 33)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath43x1 : Both (rowsShape (finiteSourceRows 33)) (five 9 9 9 9 7) := by
  have h0 := fiveAtom4_2_2_1x2_2_2_2_1
  have h1 := five_join (w:=[4,4,4,2,2,1,1]) h0 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,5]) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,5,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 33)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath43x2 : Both (rowsShape (finiteSourceRows 33)) (five 10 9 9 9 6) := by
  have h0 := fiveAtom4_4_1_1x3_2_2_2_1
  have h1 := five_join (w:=[4,4,4,4,1,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,5]) h1 fiveAtom4_2_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,5,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 33)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath43x3 : Both (rowsShape (finiteSourceRows 33)) (five 10 10 10 10 3) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,4]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[5,5,5,5,2,2,1]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,5]) h2 ⟨true,fiveAtom5_3_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,8,6,5,5,2,2]) h3 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 33)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath43x4 : Both (rowsShape (finiteSourceRows 33)) (five 11 8 8 8 8) := by
  have h0 := fiveAtom4_2_2x4_1_1_1_1
  have h1 := five_join (w:=[4,4,4,2,2,2]) h0 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[10,8,5,5]) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,5,2,2]) h2 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 33)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

theorem fivePath43x5 : Both (rowsShape (finiteSourceRows 33)) (five 11 9 9 9 5) := by
  have h0 := fiveAtom4_2_1x3_1_1_1_1
  have h1 := five_join (w:=[4,4,4,2,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[4,4,4,4,4,2,1,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,5,5]) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,8,6,5,5,2,2]) h3 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 33)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath43x6 : Both (rowsShape (finiteSourceRows 33)) (five 11 10 10 10 2) := by
  have h0 := fiveAtom4_3_3x3_2_2_2_1
  have h1 := five_join (w:=[5,5,5,3]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[5,5,5,5,3,2,1]) h1 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,5]) h2 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,8,6,5,5,2,2]) h3 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 33)) h4 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath43x7 : Both (rowsShape (finiteSourceRows 33)) (five 11 11 10 10 1) := by
  have h0 := fiveAtom5_2_1_1x2_2_2_2_1
  have h1 := five_join (w:=[5,4,4,2,1,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,6,5,5,1]) h1 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[8,6,6,5,5,3,1,1]) h2 fiveAtom6_3_1x3_3_2_2 (by decide) (by decide +kernel)
  have h4 := five_join (w:=[10,8,6,5,5,3,1,1]) h3 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h5 := five_join (w:=(finiteSourceRows 33)) h4 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  exact h5

theorem fivePath43x8 : Both (rowsShape (finiteSourceRows 33)) (five 11 11 11 5 5) := by
  have h0 := fiveAtom4_3_2_2x3_3_3_1_1
  have h1 := five_join (w:=[7,7,5,3]) h0 fiveAtom4_4_3x3_3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,7,5,5,3,2,1]) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=[10,8,6,5,5,2,2]) h2 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h4 := five_join (w:=(finiteSourceRows 33)) h3 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h4

#print axioms fivePath37x0
end
end KiwiLean.S0047.FiniteCore
