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

theorem fivePath23x0 : Both (rowsShape (finiteSourceRows 13)) (five 5 5 5 4 4) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x1 : Both (rowsShape (finiteSourceRows 13)) (five 5 5 5 5 3) := by
  have h0 := fiveAtom3_3_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x2 : Both (rowsShape (finiteSourceRows 13)) (five 6 5 4 4 4) := by
  have h0 := fiveAtom4_3_1x3_2_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x3 : Both (rowsShape (finiteSourceRows 13)) (five 6 5 5 4 3) := by
  have h0 := fiveAtom3_3_2_1x3_2_2_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x4 : Both (rowsShape (finiteSourceRows 13)) (five 6 5 5 5 2) := by
  have h0 := fiveAtom4_4_1_1x3_2_2_2_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x5 : Both (rowsShape (finiteSourceRows 13)) (five 6 6 4 4 3) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x6 : Both (rowsShape (finiteSourceRows 13)) (five 6 6 5 3 3) := by
  have h0 := fiveAtom4_4_1_1x3_3_2_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x7 : Both (rowsShape (finiteSourceRows 13)) (five 6 6 5 4 2) := by
  have h0 := fiveAtom4_4_1_1x3_3_2_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x8 : Both (rowsShape (finiteSourceRows 13)) (five 6 6 6 3 2) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[4,4,3,3,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,4,2]) h1 fiveAtom2_1x1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 13)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath23x9 : Both (rowsShape (finiteSourceRows 13)) (five 7 4 4 4 4) := by
  have h0 := fiveAtom4_3_1x4_1_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 ⟨true,fiveAtom4_3_2_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x10 : Both (rowsShape (finiteSourceRows 13)) (five 7 5 4 4 3) := by
  have h0 := fiveAtom3_3_2_1x4_2_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x11 : Both (rowsShape (finiteSourceRows 13)) (five 7 5 5 3 3) := by
  have h0 := fiveAtom4_4_1_1x4_2_2_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x12 : Both (rowsShape (finiteSourceRows 13)) (five 7 5 5 4 2) := by
  have h0 := fiveAtom4_4_1_1x4_2_2_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x13 : Both (rowsShape (finiteSourceRows 13)) (five 7 6 4 3 3) := by
  have h0 := fiveAtom4_4_1_1x4_3_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x14 : Both (rowsShape (finiteSourceRows 13)) (five 7 6 4 4 2) := by
  have h0 := fiveAtom4_4_1_1x4_3_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x15 : Both (rowsShape (finiteSourceRows 13)) (five 7 6 5 3 2) := by
  have h0 := fiveAtom4_3_1x3_2_1_1_1
  have h1 := five_join (w:=[4,4,3,3,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,4,2]) h1 fiveAtom2_1x1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 13)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath23x16 : Both (rowsShape (finiteSourceRows 13)) (five 7 7 3 3 3) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x17 : Both (rowsShape (finiteSourceRows 13)) (five 7 7 4 3 2) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x3_3_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x18 : Both (rowsShape (finiteSourceRows 13)) (five 8 4 4 4 3) := by
  have h0 := fiveAtom3_3_2_1x5_1_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x19 : Both (rowsShape (finiteSourceRows 13)) (five 8 5 4 3 3) := by
  have h0 := fiveAtom4_4_1_1x5_2_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x20 : Both (rowsShape (finiteSourceRows 13)) (five 8 5 4 4 2) := by
  have h0 := fiveAtom4_4_1_1x5_2_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x21 : Both (rowsShape (finiteSourceRows 13)) (five 8 5 5 3 2) := by
  have h0 := fiveAtom4_3_1x4_1_1_1_1
  have h1 := five_join (w:=[4,4,3,3,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,4,2]) h1 fiveAtom2_1x1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 13)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath23x22 : Both (rowsShape (finiteSourceRows 13)) (five 8 6 3 3 3) := by
  have h0 := fiveAtom3_3_2_1x4_2_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x23 : Both (rowsShape (finiteSourceRows 13)) (five 8 6 4 3 2) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[4,4,3,3,1]) h0 fiveAtom4_4x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,4,2]) h1 fiveAtom2_1x1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 13)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath23x24 : Both (rowsShape (finiteSourceRows 13)) (five 8 7 3 3 2) := by
  have h0 := fiveAtom4_4_1_1x4_3_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x25 : Both (rowsShape (finiteSourceRows 13)) (five 9 4 4 3 3) := by
  have h0 := fiveAtom4_4_1_1x6_1_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x26 : Both (rowsShape (finiteSourceRows 13)) (five 9 4 4 4 2) := by
  have h0 := fiveAtom4_4_1_1x6_1_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x27 : Both (rowsShape (finiteSourceRows 13)) (five 9 5 3 3 3) := by
  have h0 := fiveAtom3_3_2_1x5_1_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x28 : Both (rowsShape (finiteSourceRows 13)) (five 9 5 4 3 2) := by
  have h0 := fiveAtom4_3_1x4_1_1_1_1
  have h1 := five_join (w:=[4,4,3,3,1]) h0 fiveAtom4_3x3_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,5,4,2]) h1 fiveAtom2_1x1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 13)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath23x29 : Both (rowsShape (finiteSourceRows 13)) (five 9 6 3 3 2) := by
  have h0 := fiveAtom4_4_1_1x5_2_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath23x30 : Both (rowsShape (finiteSourceRows 13)) (five 10 5 3 3 2) := by
  have h0 := fiveAtom4_4_1_1x6_1_1_1_1
  have h1 := five_join (w:=[7,5,4,2]) h0 fiveAtom3_3_2x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 13)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x0 : Both (rowsShape (finiteSourceRows 14)) (five 5 5 5 5 4) := by
  have h0 := fiveAtom4_2_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,4,2,1]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_4_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x1 : Both (rowsShape (finiteSourceRows 14)) (five 6 5 5 4 4) := by
  have h0 := fiveAtom3_2_2_2x3_2_2_1_1
  have h1 := five_join (w:=[7,5,2]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x2 : Both (rowsShape (finiteSourceRows 14)) (five 6 5 5 5 3) := by
  have h0 := fiveAtom3_3_2_1_1x3_2_2_2_1
  have h1 := five_join (w:=[7,5,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x3 : Both (rowsShape (finiteSourceRows 14)) (five 6 6 4 4 4) := by
  have h0 := fiveAtom3_2_2_2x3_3_1_1_1
  have h1 := five_join (w:=[7,5,2]) h0 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x4 : Both (rowsShape (finiteSourceRows 14)) (five 6 6 5 4 3) := by
  have h0 := fiveAtom3_3_2_1_1x3_3_2_1_1
  have h1 := five_join (w:=[7,5,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x5 : Both (rowsShape (finiteSourceRows 14)) (five 6 6 5 5 2) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[7,5,2,1]) h0 fiveAtom3_2_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x6 : Both (rowsShape (finiteSourceRows 14)) (five 6 6 6 3 3) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom3_3_1_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x7 : Both (rowsShape (finiteSourceRows 14)) (five 6 6 6 4 2) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[7,5,2,1]) h0 fiveAtom4_2_1x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x8 : Both (rowsShape (finiteSourceRows 14)) (five 6 6 6 5 1) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom3_3_1_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x9 : Both (rowsShape (finiteSourceRows 14)) (five 7 6 4 4 3) := by
  have h0 := fiveAtom3_3_2_1_1x4_3_1_1_1
  have h1 := five_join (w:=[7,5,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1_1x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x10 : Both (rowsShape (finiteSourceRows 14)) (five 7 6 5 3 3) := by
  have h0 := fiveAtom3_3_1_1x3_2_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x11 : Both (rowsShape (finiteSourceRows 14)) (five 7 6 5 4 2) := by
  have h0 := fiveAtom3_2_2_1x3_2_1_1_1
  have h1 := five_join (w:=[7,5,2,1]) h0 fiveAtom4_2_1x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x12 : Both (rowsShape (finiteSourceRows 14)) (five 7 6 6 3 2) := by
  have h0 := fiveAtom3_3_1_1_1x3_2_2_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x13 : Both (rowsShape (finiteSourceRows 14)) (five 7 7 4 3 3) := by
  have h0 := fiveAtom3_3_3x3_3_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 ⟨true,fiveAtom4_1_1_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x14 : Both (rowsShape (finiteSourceRows 14)) (five 7 7 4 4 2) := by
  have h0 := fiveAtom4_2_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,5,2,1]) h0 fiveAtom3_2_1x2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x15 : Both (rowsShape (finiteSourceRows 14)) (five 7 7 5 3 2) := by
  have h0 := fiveAtom3_3_1_1_1x3_3_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x16 : Both (rowsShape (finiteSourceRows 14)) (five 7 7 6 2 2) := by
  have h0 := fiveAtom7_4_1_1x4_4_3_1_1
  have h1 := five_join (w:=(finiteSourceRows 14)) h0 ⟨true,fiveAtom5_4_2x3_3_3_1_1 true⟩ (by decide) (by decide +kernel)
  exact h1

theorem fivePath24x17 : Both (rowsShape (finiteSourceRows 14)) (five 8 7 3 3 3) := by
  have h0 := fiveAtom3_3_3_1x4_3_1_1_1
  have h1 := five_join (w:=[7,5,4,1]) h0 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x18 : Both (rowsShape (finiteSourceRows 14)) (five 8 7 4 3 2) := by
  have h0 := fiveAtom3_3_3_1x4_3_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_1_1x2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x19 : Both (rowsShape (finiteSourceRows 14)) (five 8 7 5 2 2) := by
  have h0 := fiveAtom5_4_2_1x4_3_3_1_1
  have h1 := five_join (w:=(finiteSourceRows 14)) h0 fiveAtom7_4_1x4_4_2_1_1 (by decide) (by decide +kernel)
  exact h1

theorem fivePath24x20 : Both (rowsShape (finiteSourceRows 14)) (five 8 8 3 3 2) := by
  have h0 := fiveAtom4_3_1_1x3_3_1_1_1
  have h1 := five_join (w:=[7,5,4,1]) h0 fiveAtom3_3_2x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 14)) h1 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath24x21 : Both (rowsShape (finiteSourceRows 14)) (five 8 8 4 2 2) := by
  have h0 := fiveAtom5_4_2_1x4_4_2_1_1
  have h1 := five_join (w:=(finiteSourceRows 14)) h0 fiveAtom7_4_1x4_4_2_1_1 (by decide) (by decide +kernel)
  exact h1

theorem fivePath25x0 : Both (rowsShape (finiteSourceRows 15)) (five 5 5 5 5 5) := by
  have h0 := fiveAtom5_2_1_1_1x2_2_2_2_2
  have h1 := five_join (w:=[8,5,4,2,1]) h0 fiveAtom4_3_3x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x1 : Both (rowsShape (finiteSourceRows 15)) (five 6 5 5 5 4) := by
  have h0 := fiveAtom4_3_3x3_2_2_2_1
  have h1 := five_join (w:=[8,5,4,2,1]) h0 ⟨true,fiveAtom5_2_1_1_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x2 : Both (rowsShape (finiteSourceRows 15)) (five 6 6 5 4 4) := by
  have h0 := fiveAtom4_3_3x3_3_2_1_1
  have h1 := five_join (w:=[8,5,4,2,1]) h0 ⟨true,fiveAtom5_2_1_1_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x3 : Both (rowsShape (finiteSourceRows 15)) (five 6 6 5 5 3) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[5,4,1,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,5,4,2,1]) h1 ⟨true,fiveAtom3_3_2_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 15)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath25x4 : Both (rowsShape (finiteSourceRows 15)) (five 6 6 6 4 3) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[5,4,2,1]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,5,4,2,1]) h1 fiveAtom3_3_1_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 15)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath25x5 : Both (rowsShape (finiteSourceRows 15)) (five 6 6 6 6 1) := by
  have h0 := fiveAtom3_2_2_1_1x2_2_2_2_1
  have h1 := five_join (w:=[8,5,2,1,1]) h0 fiveAtom5_2_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x6 : Both (rowsShape (finiteSourceRows 15)) (five 7 6 4 4 4) := by
  have h0 := fiveAtom4_3_3x4_3_1_1_1
  have h1 := five_join (w:=[8,5,4,2,1]) h0 ⟨true,fiveAtom5_2_1_1_1x2_2_2_2_2 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x7 : Both (rowsShape (finiteSourceRows 15)) (five 7 6 5 4 3) := by
  have h0 := fiveAtom5_2_1x3_2_1_1_1
  have h1 := five_join (w:=[5,4,3,2,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,5,4,2,1]) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 15)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath25x8 : Both (rowsShape (finiteSourceRows 15)) (five 7 6 6 3 3) := by
  have h0 := fiveAtom3_2_2_1_1x3_2_2_1_1
  have h1 := five_join (w:=[8,5,2,1,1]) h0 fiveAtom5_2_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x9 : Both (rowsShape (finiteSourceRows 15)) (five 7 7 4 4 3) := by
  have h0 := fiveAtom4_2_1x2_2_1_1_1
  have h1 := five_join (w:=[5,4,3,2,1]) h0 fiveAtom5_3x3_3_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[8,5,4,2,1]) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 15)) h2 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath25x10 : Both (rowsShape (finiteSourceRows 15)) (five 7 7 5 3 3) := by
  have h0 := fiveAtom4_3_3x3_3_2_1_1
  have h1 := five_join (w:=[8,5,4,2,1]) h0 fiveAtom5_2_1_1_1x3_3_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x11 : Both (rowsShape (finiteSourceRows 15)) (five 8 7 4 3 3) := by
  have h0 := fiveAtom4_3_3x4_3_1_1_1
  have h1 := five_join (w:=[8,5,4,2,1]) h0 fiveAtom5_2_1_1_1x3_3_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 fiveAtom3_1_1x1_1_1_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath25x12 : Both (rowsShape (finiteSourceRows 15)) (five 8 8 3 3 3) := by
  have h0 := fiveAtom5_2_2x3_3_1_1_1
  have h1 := five_join (w:=[8,5,3,1,1]) h0 ⟨true,fiveAtom3_3_1_1_1x3_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 15)) h1 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x0 : Both (rowsShape (finiteSourceRows 16)) (five 6 5 5 5 5) := by
  have h0 := fiveAtom3_2_1x2_1_1_1_1
  have h1 := five_join (w:=[7,6,2,1]) h0 fiveAtom4_2_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_4_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x1 : Both (rowsShape (finiteSourceRows 16)) (five 6 6 5 5 4) := by
  have h0 := fiveAtom4_3_1_1x2_2_2_2_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom3_3_1x2_2_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x2 : Both (rowsShape (finiteSourceRows 16)) (five 6 6 6 4 4) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom3_3_1_1x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x3 : Both (rowsShape (finiteSourceRows 16)) (five 6 6 6 5 3) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom3_3_1_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x4 : Both (rowsShape (finiteSourceRows 16)) (five 6 6 6 6 2) := by
  have h0 := fiveAtom4_2_2_1x2_2_2_2_1
  have h1 := five_join (w:=[7,6,2,2]) h0 fiveAtom4_2_2x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x5 : Both (rowsShape (finiteSourceRows 16)) (five 7 5 5 5 4) := by
  have h0 := fiveAtom3_3_1x3_1_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 ⟨true,fiveAtom4_3_1_1x2_2_2_2_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x6 : Both (rowsShape (finiteSourceRows 16)) (five 7 6 5 4 4) := by
  have h0 := fiveAtom3_3_1_1x3_2_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x7 : Both (rowsShape (finiteSourceRows 16)) (five 7 6 5 5 3) := by
  have h0 := fiveAtom3_3_1_1x3_2_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x8 : Both (rowsShape (finiteSourceRows 16)) (five 7 6 6 4 3) := by
  have h0 := fiveAtom3_3_1_1_1x3_2_2_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x9 : Both (rowsShape (finiteSourceRows 16)) (five 7 6 6 5 2) := by
  have h0 := fiveAtom4_4_1x3_2_2_1_1
  have h1 := five_join (w:=[5,4,2,2]) h0 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,1]) h1 fiveAtom4_4_1x2_2_2_2_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 16)) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath26x10 : Both (rowsShape (finiteSourceRows 16)) (five 7 6 6 6 1) := by
  have h0 := fiveAtom5_4_1x3_2_2_2_1
  have h1 := five_join (w:=[5,4,4,4,1]) h0 fiveAtom4_4x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,1]) h1 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 16)) h2 fiveAtom2_2x1_1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath26x11 : Both (rowsShape (finiteSourceRows 16)) (five 7 7 4 4 4) := by
  have h0 := fiveAtom3_3_3x3_3_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 ⟨true,fiveAtom4_1_1_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x12 : Both (rowsShape (finiteSourceRows 16)) (five 7 7 5 4 3) := by
  have h0 := fiveAtom3_3_1_1_1x3_3_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x13 : Both (rowsShape (finiteSourceRows 16)) (five 7 7 6 3 3) := by
  have h0 := fiveAtom4_3_2_1x3_3_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x14 : Both (rowsShape (finiteSourceRows 16)) (five 7 7 7 3 2) := by
  have h0 := fiveAtom4_3_1x2_2_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2_2x3_3_3_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x15 : Both (rowsShape (finiteSourceRows 16)) (five 8 5 5 4 4) := by
  have h0 := fiveAtom3_3_1_1x4_1_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 ⟨true,fiveAtom4_3_1x2_2_2_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x16 : Both (rowsShape (finiteSourceRows 16)) (five 8 5 5 5 3) := by
  have h0 := fiveAtom3_3_1_1x4_1_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_3_1x2_2_2_2 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x17 : Both (rowsShape (finiteSourceRows 16)) (five 8 6 4 4 4) := by
  have h0 := fiveAtom4_3_1_1x4_2_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom3_3_1x2_2_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x18 : Both (rowsShape (finiteSourceRows 16)) (five 8 6 5 4 3) := by
  have h0 := fiveAtom3_3_1_1_1x4_2_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_3x2_2_2_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x19 : Both (rowsShape (finiteSourceRows 16)) (five 8 6 6 3 3) := by
  have h0 := fiveAtom4_3_2_1x4_2_2_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x20 : Both (rowsShape (finiteSourceRows 16)) (five 8 7 4 4 3) := by
  have h0 := fiveAtom3_3_3_1x4_3_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_1_1x2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x21 : Both (rowsShape (finiteSourceRows 16)) (five 8 7 5 3 3) := by
  have h0 := fiveAtom4_3_2_1x4_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x22 : Both (rowsShape (finiteSourceRows 16)) (five 8 7 7 2 2) := by
  have h0 := fiveAtom7_4_1x4_3_3_1_1
  have h1 := five_join (w:=(finiteSourceRows 16)) h0 fiveAtom6_4_2_2x4_4_4_1_1 (by decide) (by decide +kernel)
  exact h1

theorem fivePath26x23 : Both (rowsShape (finiteSourceRows 16)) (five 8 8 4 3 3) := by
  have h0 := fiveAtom3_3_2_1x3_3_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x3_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x24 : Both (rowsShape (finiteSourceRows 16)) (five 8 8 8 1 1) := by
  have h0 := fiveAtom3_2_2_1x2_2_2_1_1
  have h1 := five_join (w:=[7,6,4]) h0 fiveAtom3_3_3x3_3_3 (by decide) (by decide +kernel)
  have h2 := five_join (w:=[7,6,4,4,2]) h1 fiveAtom4_2x2_2_2 (by decide) (by decide +kernel)
  have h3 := five_join (w:=(finiteSourceRows 16)) h2 fiveAtom2_1x1_1_1 (by decide) (by decide +kernel)
  exact h3

theorem fivePath26x25 : Both (rowsShape (finiteSourceRows 16)) (five 9 6 4 4 3) := by
  have h0 := fiveAtom3_3_3_1x5_2_1_1_1
  have h1 := five_join (w:=[7,4,4,1]) h0 fiveAtom4_1_1x2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom6_2_2x2_2_2_2_2 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x26 : Both (rowsShape (finiteSourceRows 16)) (five 9 6 5 3 3) := by
  have h0 := fiveAtom4_3_2_1x5_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 fiveAtom3_3_2x2_2_2_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x27 : Both (rowsShape (finiteSourceRows 16)) (five 9 7 4 3 3) := by
  have h0 := fiveAtom3_3_2_1x4_2_1_1_1
  have h1 := five_join (w:=[7,6,4,1]) h0 ⟨true,fiveAtom4_3_2x3_3_1_1_1 true⟩ (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 fiveAtom4_2_2x2_2_2_1_1 (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x28 : Both (rowsShape (finiteSourceRows 16)) (five 9 8 3 3 3) := by
  have h0 := fiveAtom3_3_2_2x4_3_1_1_1
  have h1 := five_join (w:=[7,6,4,2]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

theorem fivePath26x29 : Both (rowsShape (finiteSourceRows 16)) (five 10 7 3 3 3) := by
  have h0 := fiveAtom3_3_2_2x5_2_1_1_1
  have h1 := five_join (w:=[7,6,4,2]) h0 fiveAtom4_4_1x3_3_1_1_1 (by decide) (by decide +kernel)
  have h2 := five_join (w:=(finiteSourceRows 16)) h1 ⟨true,fiveAtom4_2_1x2_2_1_1_1 true⟩ (by decide) (by decide +kernel)
  exact h2

#print axioms fivePath23x0
end
end KiwiLean.S0047.FiniteCore
