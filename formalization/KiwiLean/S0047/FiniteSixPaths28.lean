import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion26
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 28. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion28x0 : ([4,3,2,1]++[4,4,4]).Perm [7,6,5,4] ∨ ConjugateTable ([4,3,2,1]++[4,4,4]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x0 : Both (rowsShape [7,6,5,4]) (six 4 4 4 4 3 3) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion28x0
  exact E

private theorem sixMotion28x1 : ([7,6,5,4]++[3,2,1]).Perm (finiteSourceRows 18) ∨ ConjugateTable ([7,6,5,4]++[3,2,1]) (finiteSourceRows 18) :=
  by decide +kernel

private theorem sixPath28x0 : Both (rowsShape (finiteSourceRows 18)) (six 5 5 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x0 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x2 : ([4,4,2,1]++[4,4,3]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,2,1]++[4,4,3]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x1 : Both (rowsShape [7,6,5,4]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x1 : Both (rowsShape (finiteSourceRows 18)) (six 5 5 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x2 : Both (rowsShape [7,6,5,4]) (six 5 4 4 3 3 3) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion28x0
  exact E

private theorem sixPath28x2 : Both (rowsShape (finiteSourceRows 18)) (six 6 5 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x3 : Both (rowsShape [7,6,5,4]) (six 5 4 4 4 3 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x3_2_2_2_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x3 : Both (rowsShape (finiteSourceRows 18)) (six 6 5 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x4 : Both (rowsShape [7,6,5,4]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x3_2_2_2_2 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x4 : Both (rowsShape (finiteSourceRows 18)) (six 6 5 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x5 : Both (rowsShape [7,6,5,4]) (six 5 5 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion28x0
  exact E

private theorem sixPath28x5 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x6 : Both (rowsShape [7,6,5,4]) (six 5 5 4 3 3 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x3_3_2_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x6 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x3 : ([3,3,2]++[4,3,2,1]).Perm [7,6,4,1] ∨ ConjugateTable ([3,3,2]++[4,3,2,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x7 : Both (rowsShape [7,6,4,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x3
  exact E

private theorem sixMotion28x4 : ([7,6,4,1]++[5,3,2]).Perm (finiteSourceRows 18) ∨ ConjugateTable ([7,6,4,1]++[5,3,2]) (finiteSourceRows 18) :=
  by decide +kernel

private theorem sixPath28x7 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x7 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x8 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x7 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x8 : Both (rowsShape [7,6,4,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion28x3
  exact E

private theorem sixPath28x9 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x8 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x5 : ([3,3,2,1]++[4,3,2]).Perm [7,6,4,1] ∨ ConjugateTable ([3,3,2,1]++[4,3,2]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x9 : Both (rowsShape [7,6,4,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom3_3_2_1x2_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x5
  exact E

private theorem sixPath28x10 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x9 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x11 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x9 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x10 : Both (rowsShape [7,6,4,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x5
  exact E

private theorem sixPath28x12 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x10 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x13 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x10 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x6 : ([4,3,2,1]++[3,3,2]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,2]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x11 : Both (rowsShape [7,6,4,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x14 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 6 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x11 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x15 : Both (rowsShape (finiteSourceRows 18)) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x11 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x12 : Both (rowsShape [7,6,5,4]) (six 6 4 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_3_2_1x4_2_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion28x0
  exact E

private theorem sixPath28x16 : Both (rowsShape (finiteSourceRows 18)) (six 7 5 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x13 : Both (rowsShape [7,6,5,4]) (six 6 4 4 3 3 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x4_2_2_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x17 : Both (rowsShape (finiteSourceRows 18)) (six 7 5 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x14 : Both (rowsShape [7,6,4,1]) (six 5 3 3 3 2 2) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_2x3_1_1_1_1_1 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x18 : Both (rowsShape (finiteSourceRows 18)) (six 7 5 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x14 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x19 : Both (rowsShape (finiteSourceRows 18)) (six 7 5 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x14 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x7 : ([4,3,2,2]++[3,3,1]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,2,2]++[3,3,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x15 : Both (rowsShape [7,6,4,1]) (six 5 3 3 3 3 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_2x2_2_2_2_2_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion28x7
  exact E

private theorem sixPath28x20 : Both (rowsShape (finiteSourceRows 18)) (six 7 5 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x15 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x16 : Both (rowsShape [7,6,5,4]) (six 6 5 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x4_3_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x21 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x17 : Both (rowsShape [7,6,4,1]) (six 5 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom3_3_2_1x3_2_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x5
  exact E

private theorem sixPath28x22 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x17 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x23 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x17 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x18 : Both (rowsShape [7,6,4,1]) (six 5 4 3 3 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x5
  exact E

private theorem sixPath28x24 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x18 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x25 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x18 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x8 : ([3,3,3,1]++[4,3,2]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,3,1]++[4,3,2]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x19 : Both (rowsShape [7,6,5,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x8
  exact E

private theorem sixMotion28x9 : ([7,6,5,1]++[4,3,2]).Perm (finiteSourceRows 18) ∨ ConjugateTable ([7,6,5,1]++[4,3,2]) (finiteSourceRows 18) :=
  by decide +kernel

private theorem sixPath28x26 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x19 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixNode28x20 : Both (rowsShape [7,6,4,1]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x27 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x20 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x28 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 6 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x20 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x21 : Both (rowsShape [7,6,4,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x29 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 6 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x21 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x30 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 6 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x21 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x10 : ([4,3,2,1]++[3,3,3]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,3]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x22 : Both (rowsShape [7,6,5,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion28x10
  exact E

private theorem sixPath28x31 : Both (rowsShape (finiteSourceRows 18)) (six 7 6 6 6 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x22 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixNode28x23 : Both (rowsShape [7,6,4,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x3_3_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion28x6
  exact E

private theorem sixPath28x32 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x23 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x33 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x23 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x24 : Both (rowsShape [7,6,5,1]) (six 5 5 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x8
  exact E

private theorem sixPath28x34 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x24 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixNode28x25 : Both (rowsShape [7,6,4,1]) (six 5 5 3 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x35 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x25 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x36 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x25 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x26 : Both (rowsShape [7,6,4,1]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x37 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x26 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x38 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x26 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x11 : ([3,3,2,1]++[4,3,3]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,2,1]++[4,3,3]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x27 : Both (rowsShape [7,6,5,1]) (six 5 5 4 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x3_3_2_1_1 (by decide) sixMotion28x11
  exact E

private theorem sixPath28x39 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x27 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x12 : ([4,3,1]++[4,2]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,3,1]++[4,2]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x28 : Both (rowsShape [4,4,3,2,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion28x12
  exact E

private theorem sixMotion28x13 : ([4,4,3,2,1]++[4,4]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,3,2,1]++[4,4]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x29 : Both (rowsShape [7,6,5,4]) (six 6 6 5 3 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x28 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x13
  exact E

private theorem sixPath28x40 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 6 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x14 : ([4,3,1]++[3,3]).Perm [4,3,3,3,1] ∨ ConjugateTable ([4,3,1]++[3,3]) [4,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x30 : Both (rowsShape [4,3,3,3,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion28x14
  exact E

private theorem sixMotion28x15 : ([4,3,3,3,1]++[2,2]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,3,3,1]++[2,2]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x31 : Both (rowsShape [7,6,4,1]) (six 5 5 4 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x30 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x41 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 6 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x31 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x32 : Both (rowsShape [7,6,5,1]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x3_3_2_2 (by decide) sixMotion28x11
  exact E

private theorem sixPath28x42 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 6 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x32 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x16 : ([4,3,2,1]++[4,3,3]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,3]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x33 : Both (rowsShape [7,6,5,2]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_2_2 (by decide) sixMotion28x16
  exact E

private theorem sixMotion28x17 : ([7,6,5,2]++[4,3,1]).Perm (finiteSourceRows 18) ∨ ConjugateTable ([7,6,5,2]++[4,3,1]) (finiteSourceRows 18) :=
  by decide +kernel

private theorem sixPath28x43 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 6 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x33 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixMotion28x18 : ([4,3,2]++[3,3]).Perm [4,3,3,3,2] ∨ ConjugateTable ([4,3,2]++[3,3]) [4,3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x34 : Both (rowsShape [4,3,3,3,2]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion28x18
  exact E

private theorem sixMotion28x19 : ([4,3,3,3,2]++[2,1]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,3,3,2]++[2,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x35 : Both (rowsShape [7,6,4,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x34 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x44 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 7 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x35 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x45 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 7 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x35 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x36 : Both (rowsShape [7,6,5,1]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x3_3_3_1 (by decide) sixMotion28x11
  exact E

private theorem sixPath28x46 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 7 4 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x36 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixNode28x37 : Both (rowsShape [7,6,5,2]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_3_1 (by decide) sixMotion28x16
  exact E

private theorem sixPath28x47 : Both (rowsShape (finiteSourceRows 18)) (six 7 7 7 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x37 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixNode28x38 : Both (rowsShape [7,6,5,4]) (six 7 3 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_3_2_1x5_1_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion28x0
  exact E

private theorem sixPath28x48 : Both (rowsShape (finiteSourceRows 18)) (six 8 4 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x39 : Both (rowsShape [7,6,5,4]) (six 7 4 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x5_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x49 : Both (rowsShape (finiteSourceRows 18)) (six 8 5 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x20 : ([4,3,3]++[2]).Perm [4,4,3,1] ∨ ConjugateTable ([4,3,3]++[2]) [4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x40 : Both (rowsShape [4,4,3,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion28x20
  exact E

private theorem sixMotion28x21 : ([4,4,3,1]++[4,4,2]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,3,1]++[4,4,2]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x41 : Both (rowsShape [7,6,5,4]) (six 7 4 4 3 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x40 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x50 : Both (rowsShape (finiteSourceRows 18)) (six 8 5 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x42 : Both (rowsShape [7,6,5,4]) (six 7 4 4 3 3 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x40 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x51 : Both (rowsShape (finiteSourceRows 18)) (six 8 5 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x43 : Both (rowsShape [7,6,4,1]) (six 6 3 3 3 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x5
  exact E

private theorem sixPath28x52 : Both (rowsShape (finiteSourceRows 18)) (six 8 5 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x43 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x53 : Both (rowsShape (finiteSourceRows 18)) (six 8 5 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x43 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x44 : Both (rowsShape [4,4,3,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion28x20
  exact E

private theorem sixNode28x45 : Both (rowsShape [7,6,5,4]) (six 7 5 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x44 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x54 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x46 : Both (rowsShape [7,6,5,4]) (six 7 5 3 3 3 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x44 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x55 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x47 : Both (rowsShape [7,6,5,1]) (six 6 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x4_2_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x8
  exact E

private theorem sixPath28x56 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x47 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixNode28x48 : Both (rowsShape [7,6,4,1]) (six 6 4 3 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x4_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x57 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x48 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x58 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x48 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x49 : Both (rowsShape [4,4,3,2,1]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2x3_1_1_1 (by decide) sixMotion28x12
  exact E

private theorem sixNode28x50 : Both (rowsShape [7,6,5,4]) (six 7 5 4 4 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x49 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x13
  exact E

private theorem sixPath28x59 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x51 : Both (rowsShape [4,3,3,3,1]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion28x14
  exact E

private theorem sixNode28x52 : Both (rowsShape [7,6,4,1]) (six 6 4 3 3 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x51 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x60 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x52 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x22 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x53 : Both (rowsShape [4,3,3,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion28x22
  exact E

private theorem sixMotion28x23 : ([4,3,3,1]++[3,3,2]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,2]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x54 : Both (rowsShape [7,6,5,1]) (six 6 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x53 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion28x23
  exact E

private theorem sixPath28x61 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x54 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x24 : ([4,4,2]++[3,1]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,4,2]++[3,1]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x55 : Both (rowsShape [4,4,3,2,1]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion28x24
  exact E

private theorem sixNode28x56 : Both (rowsShape [7,6,5,4]) (six 7 5 5 3 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x55 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x13
  exact E

private theorem sixPath28x62 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 6 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x25 : ([4,3,3]++[3,1]).Perm [4,3,3,3,1] ∨ ConjugateTable ([4,3,3]++[3,1]) [4,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x57 : Both (rowsShape [4,3,3,3,1]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion28x25
  exact E

private theorem sixNode28x58 : Both (rowsShape [7,6,4,1]) (six 6 4 4 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x57 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x63 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 6 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x58 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x59 : Both (rowsShape [7,6,5,1]) (six 6 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x53 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x23
  exact E

private theorem sixPath28x64 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 6 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x59 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixNode28x60 : Both (rowsShape [7,6,5,2]) (six 6 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x4_2_2_2 (by decide) sixMotion28x16
  exact E

private theorem sixPath28x65 : Both (rowsShape (finiteSourceRows 18)) (six 8 6 6 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x60 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixNode28x61 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion28x22
  exact E

private theorem sixNode28x62 : Both (rowsShape [7,6,5,1]) (six 6 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x61 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion28x23
  exact E

private theorem sixPath28x66 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x62 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x26 : ([4,3,3,1]++[3,2,2]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,2]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x63 : Both (rowsShape [7,6,4,1]) (six 6 5 2 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x61 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion28x26
  exact E

private theorem sixPath28x67 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x63 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x68 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x63 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x64 : Both (rowsShape [7,6,5,1]) (six 6 5 3 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x61 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion28x23
  exact E

private theorem sixPath28x69 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x64 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixNode28x65 : Both (rowsShape [4,4,3,2,1]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion28x24
  exact E

private theorem sixNode28x66 : Both (rowsShape [7,6,5,4]) (six 7 6 4 3 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x65 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x13
  exact E

private theorem sixPath28x70 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 5 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x67 : Both (rowsShape [4,3,3,3,1]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion28x25
  exact E

private theorem sixNode28x68 : Both (rowsShape [7,6,4,1]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x67 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x71 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x68 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x69 : Both (rowsShape [7,6,5,1]) (six 6 5 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x61 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x23
  exact E

private theorem sixPath28x72 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 5 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x69 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixNode28x70 : Both (rowsShape [4,3,3,3,2]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion28x18
  exact E

private theorem sixNode28x71 : Both (rowsShape [7,6,4,1]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x70 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x73 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 6 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x71 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x74 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 6 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x71 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x27 : ([3,3,2]++[3,1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x72 : Both (rowsShape [3,3,3,2,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion28x27
  exact E

private theorem sixMotion28x28 : ([3,3,3,2,1]++[4,3]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,3,2,1]++[4,3]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x73 : Both (rowsShape [7,6,5,1]) (six 6 5 4 2 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x72 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x28
  exact E

private theorem sixPath28x75 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 6 4 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x73 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x29 : ([3,3,3,2,1]++[4,4]).Perm [7,6,5,2] ∨ ConjugateTable ([3,3,3,2,1]++[4,4]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x74 : Both (rowsShape [7,6,5,2]) (six 6 5 4 3 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x72 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x29
  exact E

private theorem sixPath28x76 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 6 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x74 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixMotion28x30 : ([4,3,3]++[3,3]).Perm [5,5,5,1] ∨ ConjugateTable ([4,3,3]++[3,3]) [5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x75 : Both (rowsShape [5,5,5,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion28x30
  exact E

private theorem sixMotion28x31 : ([5,5,5,1]++[4,3,2]).Perm [7,6,5,4,3] ∨ ConjugateTable ([5,5,5,1]++[4,3,2]) [7,6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x76 : Both (rowsShape [7,6,5,4,3]) (six 7 6 6 2 2 2) := by
  have E := six_join (w:=[7,6,5,4,3]) sixNode28x75 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x31
  exact E

private theorem sixMotion28x32 : ([7,6,5,4,3]++[2,1]).Perm (finiteSourceRows 18) ∨ ConjugateTable ([7,6,5,4,3]++[2,1]) (finiteSourceRows 18) :=
  by decide +kernel

private theorem sixPath28x77 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 7 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x76 sixAtom2_1x1_1_1 (by decide) sixMotion28x32
  exact E

private theorem sixMotion28x33 : ([4,3,3]++[3,3]).Perm [4,3,3,3,3] ∨ ConjugateTable ([4,3,3]++[3,3]) [4,3,3,3,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x77 : Both (rowsShape [4,3,3,3,3]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion28x33
  exact E

private theorem sixMotion28x34 : ([4,3,3,3,3]++[2,1]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,3,3,3]++[2,1]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x78 : Both (rowsShape [7,6,5,1]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x77 sixAtom2_1x1_1_1 (by decide) sixMotion28x34
  exact E

private theorem sixPath28x78 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 7 3 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x78 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x35 : ([4,3,3]++[4,3]).Perm [4,4,3,3,3] ∨ ConjugateTable ([4,3,3]++[4,3]) [4,4,3,3,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x79 : Both (rowsShape [4,4,3,3,3]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x35
  exact E

private theorem sixMotion28x36 : ([4,4,3,3,3]++[2,1]).Perm [7,6,5,2] ∨ ConjugateTable ([4,4,3,3,3]++[2,1]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x80 : Both (rowsShape [7,6,5,2]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x79 sixAtom2_1x1_1_1 (by decide) sixMotion28x36
  exact E

private theorem sixPath28x79 : Both (rowsShape (finiteSourceRows 18)) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x80 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixMotion28x37 : ([4,3,3]++[4,3,2,1]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,3]++[4,3,2,1]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x81 : Both (rowsShape [7,6,5,2]) (six 6 6 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x3_3_1_1_1_1 ⟨true,sixAtom4_3_2_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion28x37
  exact E

private theorem sixPath28x80 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x81 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion28x17
  exact E

private theorem sixNode28x82 : Both (rowsShape [7,6,5,1]) (six 6 6 2 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom4_3_2x3_3_1_1_1 (by decide) sixMotion28x8
  exact E

private theorem sixPath28x81 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x82 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x9
  exact E

private theorem sixNode28x83 : Both (rowsShape [4,3,3,3,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion28x25
  exact E

private theorem sixNode28x84 : Both (rowsShape [7,6,4,1]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x83 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x82 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 4 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x84 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x83 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 4 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x84 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x38 : ([4,3,1]++[4,4]).Perm [4,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[4,4]) [4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x85 : Both (rowsShape [4,4,4,3,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion28x38
  exact E

private theorem sixMotion28x39 : ([4,4,4,3,1]++[4,2]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,4,3,1]++[4,2]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x86 : Both (rowsShape [7,6,5,4]) (six 7 7 4 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x85 sixAtom4_2x2_2_2 (by decide) sixMotion28x39
  exact E

private theorem sixPath28x84 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 5 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x40 : ([4,3,3]++[3,2]).Perm [4,3,3,3,2] ∨ ConjugateTable ([4,3,3]++[3,2]) [4,3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x87 : Both (rowsShape [4,3,3,3,2]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion28x40
  exact E

private theorem sixNode28x88 : Both (rowsShape [7,6,4,1]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x87 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x85 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 5 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x88 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x89 : Both (rowsShape [3,3,3,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion28x27
  exact E

private theorem sixNode28x90 : Both (rowsShape [7,6,5,1]) (six 6 6 3 2 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x89 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x28
  exact E

private theorem sixPath28x86 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 5 4 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x90 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixNode28x91 : Both (rowsShape [7,6,5,2]) (six 6 6 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x89 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x29
  exact E

private theorem sixPath28x87 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 5 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x91 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixNode28x92 : Both (rowsShape [5,5,5,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[5,5,5,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion28x30
  exact E

private theorem sixNode28x93 : Both (rowsShape [7,6,5,4,3]) (six 7 7 5 2 2 2) := by
  have E := six_join (w:=[7,6,5,4,3]) sixNode28x92 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x31
  exact E

private theorem sixPath28x88 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 6 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x93 sixAtom2_1x1_1_1 (by decide) sixMotion28x32
  exact E

private theorem sixNode28x94 : Both (rowsShape [4,4,3,3,3]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x35
  exact E

private theorem sixNode28x95 : Both (rowsShape [7,6,5,2]) (six 6 6 4 2 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x94 sixAtom2_1x1_1_1 (by decide) sixMotion28x36
  exact E

private theorem sixPath28x89 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 6 4 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x95 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixMotion28x41 : ([4,3,3,3,1]++[4,2]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,3,3,1]++[4,2]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x96 : Both (rowsShape [7,6,5,2]) (six 6 6 5 1 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x30 sixAtom4_2x2_2_2 (by decide) sixMotion28x41
  exact E

private theorem sixPath28x90 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 7 3 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x96 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixMotion28x42 : ([3,3,2,1]++[3,3,3]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x97 : Both (rowsShape [7,6,5]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion28x42
  exact E

private theorem sixMotion28x43 : ([7,6,5]++[4,3]).Perm [7,6,5,4,3] ∨ ConjugateTable ([7,6,5]++[4,3]) [7,6,5,4,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x98 : Both (rowsShape [7,6,5,4,3]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[7,6,5,4,3]) sixNode28x97 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x43
  exact E

private theorem sixPath28x91 : Both (rowsShape (finiteSourceRows 18)) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x98 sixAtom2_1x1_1_1 (by decide) sixMotion28x32
  exact E

private theorem sixNode28x99 : Both (rowsShape [7,6,5,4]) (six 8 3 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x6_1_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion28x2
  exact E

private theorem sixPath28x92 : Both (rowsShape (finiteSourceRows 18)) (six 9 4 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x44 : ([3,3,2]++[3]).Perm [4,4,3] ∨ ConjugateTable ([3,3,2]++[3]) [4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x100 : Both (rowsShape [4,4,3]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion28x44
  exact E

private theorem sixMotion28x45 : ([4,4,3]++[1]).Perm [4,4,3,1] ∨ ConjugateTable ([4,4,3]++[1]) [4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x101 : Both (rowsShape [4,4,3,1]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixNode28x100 sixAtom1x1 (by decide) sixMotion28x45
  exact E

private theorem sixNode28x102 : Both (rowsShape [7,6,5,4]) (six 8 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x101 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x93 : Both (rowsShape (finiteSourceRows 18)) (six 9 5 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x103 : Both (rowsShape [7,6,5,4]) (six 8 4 3 3 3 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x101 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x94 : Both (rowsShape (finiteSourceRows 18)) (six 9 5 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x46 : ([4,4,2]++[3]).Perm [4,4,3,2] ∨ ConjugateTable ([4,4,2]++[3]) [4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x104 : Both (rowsShape [4,4,3,2]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion28x46
  exact E

private theorem sixMotion28x47 : ([4,4,3,2]++[4,4,1]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,3,2]++[4,4,1]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x105 : Both (rowsShape [7,6,5,4]) (six 8 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x104 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion28x47
  exact E

private theorem sixPath28x95 : Both (rowsShape (finiteSourceRows 18)) (six 9 5 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x105 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x106 : Both (rowsShape [7,6,5,4]) (six 8 4 4 3 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x104 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion28x47
  exact E

private theorem sixPath28x96 : Both (rowsShape (finiteSourceRows 18)) (six 9 5 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x107 : Both (rowsShape [7,6,4,1]) (six 7 3 3 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x5_1_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x97 : Both (rowsShape (finiteSourceRows 18)) (six 9 5 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x107 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x48 : ([4,3,2,1]++[4]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[4]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x108 : Both (rowsShape [4,4,3,2,1]) (six 6 2 2 2 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4x4 (by decide) sixMotion28x48
  exact E

private theorem sixNode28x109 : Both (rowsShape [7,6,5,4]) (six 8 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x108 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x13
  exact E

private theorem sixPath28x98 : Both (rowsShape (finiteSourceRows 18)) (six 9 5 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x110 : Both (rowsShape [7,6,4,1]) (six 7 3 3 3 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x5_1_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x6
  exact E

private theorem sixPath28x99 : Both (rowsShape (finiteSourceRows 18)) (six 9 5 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x110 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x49 : ([4,3,3]++[3]).Perm [4,4,4,1] ∨ ConjugateTable ([4,3,3]++[3]) [4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x111 : Both (rowsShape [4,4,4,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion28x49
  exact E

private theorem sixMotion28x50 : ([4,4,4,1]++[4,3,2]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,4,1]++[4,3,2]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x112 : Both (rowsShape [7,6,5,4]) (six 8 5 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x111 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion28x50
  exact E

private theorem sixPath28x100 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x113 : Both (rowsShape [7,6,5,4]) (six 8 5 3 3 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x111 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x50
  exact E

private theorem sixPath28x101 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x51 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x114 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion28x51
  exact E

private theorem sixMotion28x52 : ([3,3,3,2]++[4,2,1]).Perm [7,6,4,1] ∨ ConjugateTable ([3,3,3,2]++[4,2,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x115 : Both (rowsShape [7,6,4,1]) (six 7 4 2 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x114 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion28x52
  exact E

private theorem sixPath28x102 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x115 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x116 : Both (rowsShape [7,6,5,4]) (six 8 5 4 2 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x40 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x103 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x53 : ([4,4,3]++[2,1]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,4,3]++[2,1]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x117 : Both (rowsShape [4,4,3,2,1]) (six 6 3 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixNode28x100 sixAtom2_1x1_1_1 (by decide) sixMotion28x53
  exact E

private theorem sixNode28x118 : Both (rowsShape [7,6,5,4]) (six 8 5 4 3 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x117 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x13
  exact E

private theorem sixPath28x104 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 5 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x118 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x119 : Both (rowsShape [4,3,3,3,1]) (six 6 3 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion28x25
  exact E

private theorem sixNode28x120 : Both (rowsShape [7,6,4,1]) (six 7 4 3 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x119 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x105 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x120 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x121 : Both (rowsShape [4,3,3,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion28x22
  exact E

private theorem sixNode28x122 : Both (rowsShape [7,6,5,1]) (six 7 4 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x121 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x23
  exact E

private theorem sixPath28x106 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 5 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x122 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x54 : ([4,4,2]++[4,1]).Perm [4,4,4,2,1] ∨ ConjugateTable ([4,4,2]++[4,1]) [4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x123 : Both (rowsShape [4,4,4,2,1]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_1x3_1_1 (by decide) sixMotion28x54
  exact E

private theorem sixMotion28x55 : ([4,4,4,2,1]++[4,3]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,4,2,1]++[4,3]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x124 : Both (rowsShape [7,6,5,4]) (six 8 5 5 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x123 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x55
  exact E

private theorem sixPath28x107 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 6 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x124 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x125 : Both (rowsShape [4,3,3,3,2]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion28x18
  exact E

private theorem sixNode28x126 : Both (rowsShape [7,6,4,1]) (six 7 4 4 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x125 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x108 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 6 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x126 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x56 : ([4,4,3,1]++[3,3,2]).Perm [7,6,5,2] ∨ ConjugateTable ([4,4,3,1]++[3,3,2]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x127 : Both (rowsShape [7,6,5,2]) (six 7 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x40 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x56
  exact E

private theorem sixPath28x109 : Both (rowsShape (finiteSourceRows 18)) (six 9 6 6 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x127 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixNode28x128 : Both (rowsShape [7,6,5,4]) (six 8 6 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x44 sixAtom4_4_2x3_3_1_1_1_1 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x110 : Both (rowsShape (finiteSourceRows 18)) (six 9 7 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x128 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x129 : Both (rowsShape [7,6,5,4]) (six 8 6 3 2 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x44 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion28x21
  exact E

private theorem sixPath28x111 : Both (rowsShape (finiteSourceRows 18)) (six 9 7 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x129 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x130 : Both (rowsShape [4,4,3,2,1]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion28x24
  exact E

private theorem sixNode28x131 : Both (rowsShape [7,6,5,4]) (six 8 6 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x130 sixAtom4_4x2_2_2_2 (by decide) sixMotion28x13
  exact E

private theorem sixPath28x112 : Both (rowsShape (finiteSourceRows 18)) (six 9 7 4 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x132 : Both (rowsShape [4,3,3,3,1]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion28x25
  exact E

private theorem sixNode28x133 : Both (rowsShape [7,6,4,1]) (six 7 5 2 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x132 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x113 : Both (rowsShape (finiteSourceRows 18)) (six 9 7 4 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x133 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x134 : Both (rowsShape [4,4,4,2,1]) (six 6 4 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_1x3_2 (by decide) sixMotion28x54
  exact E

private theorem sixNode28x135 : Both (rowsShape [7,6,5,4]) (six 8 6 4 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x134 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x55
  exact E

private theorem sixPath28x114 : Both (rowsShape (finiteSourceRows 18)) (six 9 7 5 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x136 : Both (rowsShape [4,3,3,3,2]) (six 6 4 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion28x40
  exact E

private theorem sixNode28x137 : Both (rowsShape [7,6,4,1]) (six 7 5 3 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x136 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x115 : Both (rowsShape (finiteSourceRows 18)) (six 9 7 5 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x137 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x138 : Both (rowsShape [7,6,5,2]) (six 7 5 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x44 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x56
  exact E

private theorem sixPath28x116 : Both (rowsShape (finiteSourceRows 18)) (six 9 7 5 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x138 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixMotion28x57 : ([4,3,3,1]++[4,3,2]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,3,1]++[4,3,2]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x139 : Both (rowsShape [7,6,5,2]) (six 7 6 2 2 2 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x61 sixAtom4_3_2x3_3_1_1_1 (by decide) sixMotion28x57
  exact E

private theorem sixPath28x117 : Both (rowsShape (finiteSourceRows 18)) (six 9 8 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x139 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion28x17
  exact E

private theorem sixMotion28x58 : ([4,4,2]++[4,4]).Perm [4,4,4,4,2] ∨ ConjugateTable ([4,4,2]++[4,4]) [4,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x140 : Both (rowsShape [4,4,4,4,2]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion28x58
  exact E

private theorem sixMotion28x59 : ([4,4,4,4,2]++[3,1]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,4,4,2]++[3,1]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x141 : Both (rowsShape [7,6,5,4]) (six 8 7 3 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x140 sixAtom3_1x2_2 (by decide) sixMotion28x59
  exact E

private theorem sixPath28x118 : Both (rowsShape (finiteSourceRows 18)) (six 9 8 4 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x142 : Both (rowsShape [4,3,3,3,2]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion28x40
  exact E

private theorem sixNode28x143 : Both (rowsShape [7,6,4,1]) (six 7 6 2 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x142 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x119 : Both (rowsShape (finiteSourceRows 18)) (six 9 8 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x143 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x60 : ([4,3,3]++[2,2]).Perm [4,3,3,2,2] ∨ ConjugateTable ([4,3,3]++[2,2]) [4,3,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x144 : Both (rowsShape [4,3,3,2,2]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion28x60
  exact E

private theorem sixMotion28x61 : ([4,3,3,2,2]++[3,1]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,3,2,2]++[3,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x145 : Both (rowsShape [7,6,4,1]) (six 7 7 1 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x144 sixAtom3_1x2_2 (by decide) sixMotion28x61
  exact E

private theorem sixPath28x120 : Both (rowsShape (finiteSourceRows 18)) (six 9 9 3 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x145 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion28x4
  exact E

private theorem sixPath28x121 : Both (rowsShape (finiteSourceRows 18)) (six 9 9 3 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x145 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x62 : ([4,4,3]++[2]).Perm [4,4,3,2] ∨ ConjugateTable ([4,4,3]++[2]) [4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x146 : Both (rowsShape [4,4,3,2]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,2]) sixNode28x100 sixAtom2x2 (by decide) sixMotion28x62
  exact E

private theorem sixNode28x147 : Both (rowsShape [7,6,5,4]) (six 9 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x146 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion28x47
  exact E

private theorem sixPath28x122 : Both (rowsShape (finiteSourceRows 18)) (six 10 5 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x148 : Both (rowsShape [7,6,5,4]) (six 9 4 3 3 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x146 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion28x47
  exact E

private theorem sixPath28x123 : Both (rowsShape (finiteSourceRows 18)) (six 10 5 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x63 : ([4,3,2]++[2]).Perm [4,3,2,2] ∨ ConjugateTable ([4,3,2]++[2]) [4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x149 : Both (rowsShape [4,3,2,2]) (six 6 1 1 1 1 1) := by
  have E := six_join (w:=[4,3,2,2]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom2x2 (by decide) sixMotion28x63
  exact E

private theorem sixNode28x150 : Both (rowsShape [7,6,4,1]) (six 8 3 2 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x149 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion28x7
  exact E

private theorem sixPath28x124 : Both (rowsShape (finiteSourceRows 18)) (six 10 5 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x150 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixMotion28x64 : ([4,4,2]++[4]).Perm [4,4,4,2] ∨ ConjugateTable ([4,4,2]++[4]) [4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x151 : Both (rowsShape [4,4,4,2]) (six 7 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4x4 (by decide) sixMotion28x64
  exact E

private theorem sixMotion28x65 : ([4,4,4,2]++[4,3,1]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,4,2]++[4,3,1]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x152 : Both (rowsShape [7,6,5,4]) (six 9 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x151 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion28x65
  exact E

private theorem sixPath28x125 : Both (rowsShape (finiteSourceRows 18)) (six 10 5 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x153 : Both (rowsShape [7,6,5,4]) (six 9 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x151 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x65
  exact E

private theorem sixPath28x126 : Both (rowsShape (finiteSourceRows 18)) (six 10 5 5 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x153 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x66 : ([4,3,3]++[3]).Perm [4,3,3,3] ∨ ConjugateTable ([4,3,3]++[3]) [4,3,3,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x154 : Both (rowsShape [4,3,3,3]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion28x66
  exact E

private theorem sixMotion28x67 : ([4,3,3,3]++[1]).Perm [4,3,3,3,1] ∨ ConjugateTable ([4,3,3,3]++[1]) [4,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x155 : Both (rowsShape [4,3,3,3,1]) (six 7 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixNode28x154 sixAtom1x1 (by decide) sixMotion28x67
  exact E

private theorem sixNode28x156 : Both (rowsShape [7,6,4,1]) (six 8 3 3 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x155 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x127 : Both (rowsShape (finiteSourceRows 18)) (six 10 5 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x156 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x157 : Both (rowsShape [7,6,5]) (six 7 3 3 3 1 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion28x42
  exact E

private theorem sixMotion28x68 : ([7,6,5]++[1]).Perm [7,6,5,1] ∨ ConjugateTable ([7,6,5]++[1]) [7,6,5,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x158 : Both (rowsShape [7,6,5,1]) (six 8 3 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode28x157 sixAtom1x1 (by decide) sixMotion28x68
  exact E

private theorem sixPath28x128 : Both (rowsShape (finiteSourceRows 18)) (six 10 5 5 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x158 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion28x9
  exact E

private theorem sixMotion28x69 : ([4,3,3]++[4]).Perm [4,4,4,2] ∨ ConjugateTable ([4,3,3]++[4]) [4,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x159 : Both (rowsShape [4,4,4,2]) (six 7 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4x4 (by decide) sixMotion28x69
  exact E

private theorem sixNode28x160 : Both (rowsShape [7,6,5,4]) (six 9 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x159 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion28x65
  exact E

private theorem sixPath28x129 : Both (rowsShape (finiteSourceRows 18)) (six 10 6 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x160 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x161 : Both (rowsShape [7,6,5,4]) (six 9 5 3 2 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x159 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion28x65
  exact E

private theorem sixPath28x130 : Both (rowsShape (finiteSourceRows 18)) (six 10 6 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x162 : Both (rowsShape [7,6,5,4]) (six 9 5 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x159 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x65
  exact E

private theorem sixPath28x131 : Both (rowsShape (finiteSourceRows 18)) (six 10 6 4 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x163 : Both (rowsShape [4,3,3,3]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion28x66
  exact E

private theorem sixNode28x164 : Both (rowsShape [4,3,3,3,1]) (six 7 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixNode28x163 sixAtom1x1 (by decide) sixMotion28x67
  exact E

private theorem sixNode28x165 : Both (rowsShape [7,6,4,1]) (six 8 4 2 2 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x164 sixAtom2_2x1_1_1_1 (by decide) sixMotion28x15
  exact E

private theorem sixPath28x132 : Both (rowsShape (finiteSourceRows 18)) (six 10 6 4 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x165 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x166 : Both (rowsShape [4,4,4,2,1]) (six 7 3 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_1x3_1_1 (by decide) sixMotion28x54
  exact E

private theorem sixNode28x167 : Both (rowsShape [7,6,5,4]) (six 9 5 4 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x166 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x55
  exact E

private theorem sixPath28x133 : Both (rowsShape (finiteSourceRows 18)) (six 10 6 5 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x167 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x168 : Both (rowsShape [4,3,3,3,2]) (six 7 3 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_2x3_1_1 (by decide) sixMotion28x40
  exact E

private theorem sixNode28x169 : Both (rowsShape [7,6,4,1]) (six 8 4 3 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x168 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x134 : Both (rowsShape (finiteSourceRows 18)) (six 10 6 5 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x169 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x170 : Both (rowsShape [7,6,5,2]) (six 8 4 3 3 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixNode28x101 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion28x56
  exact E

private theorem sixPath28x135 : Both (rowsShape (finiteSourceRows 18)) (six 10 6 5 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x170 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion28x17
  exact E

private theorem sixNode28x171 : Both (rowsShape [7,6,5,4]) (six 9 6 2 2 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x111 sixAtom4_3_2x3_3_1_1_1 (by decide) sixMotion28x50
  exact E

private theorem sixPath28x136 : Both (rowsShape (finiteSourceRows 18)) (six 10 7 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x70 : ([4,4,3]++[4,4]).Perm [4,4,4,4,3] ∨ ConjugateTable ([4,4,3]++[4,4]) [4,4,4,4,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x172 : Both (rowsShape [4,4,4,4,3]) (six 8 5 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,4,3]) sixNode28x100 sixAtom4_4x3_3_1_1 (by decide) sixMotion28x70
  exact E

private theorem sixMotion28x71 : ([4,4,4,4,3]++[2,1]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,4,4,3]++[2,1]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x173 : Both (rowsShape [7,6,5,4]) (six 9 6 3 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x172 sixAtom2_1x1_1_1 (by decide) sixMotion28x71
  exact E

private theorem sixPath28x137 : Both (rowsShape (finiteSourceRows 18)) (six 10 7 4 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x173 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x72 : ([3,3,2]++[3,3]).Perm [5,5,4] ∨ ConjugateTable ([3,3,2]++[3,3]) [5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x174 : Both (rowsShape [5,5,4]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[5,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x4_2 (by decide) sixMotion28x72
  exact E

private theorem sixMotion28x73 : ([5,5,4]++[1]).Perm [4,3,3,3,2] ∨ ConjugateTable ([5,5,4]++[1]) [4,3,3,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x175 : Both (rowsShape [4,3,3,3,2]) (six 7 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixNode28x174 sixAtom1x1 (by decide) sixMotion28x73
  exact E

private theorem sixNode28x176 : Both (rowsShape [7,6,4,1]) (six 8 5 2 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x175 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x138 : Both (rowsShape (finiteSourceRows 18)) (six 10 7 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x176 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x177 : Both (rowsShape [4,4,4,4,2]) (six 7 5 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,4,2]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion28x58
  exact E

private theorem sixNode28x178 : Both (rowsShape [7,6,5,4]) (six 9 7 2 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x177 sixAtom3_1x2_2 (by decide) sixMotion28x59
  exact E

private theorem sixPath28x139 : Both (rowsShape (finiteSourceRows 18)) (six 10 8 3 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x178 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixNode28x179 : Both (rowsShape [4,3,3,2,2]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,2]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion28x60
  exact E

private theorem sixNode28x180 : Both (rowsShape [7,6,4,1]) (six 8 6 1 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x179 sixAtom3_1x2_2 (by decide) sixMotion28x61
  exact E

private theorem sixPath28x140 : Both (rowsShape (finiteSourceRows 18)) (six 10 8 3 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x180 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x181 : Both (rowsShape [7,6,5,4]) (six 10 5 2 2 2 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x146 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion28x47
  exact E

private theorem sixPath28x141 : Both (rowsShape (finiteSourceRows 18)) (six 11 6 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x74 : ([4,4,4,2]++[1]).Perm [4,4,4,2,1] ∨ ConjugateTable ([4,4,4,2]++[1]) [4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x182 : Both (rowsShape [4,4,4,2,1]) (six 8 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixNode28x159 sixAtom1x1 (by decide) sixMotion28x74
  exact E

private theorem sixNode28x183 : Both (rowsShape [7,6,5,4]) (six 10 5 3 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x182 sixAtom4_3x2_2_2_1 (by decide) sixMotion28x55
  exact E

private theorem sixPath28x142 : Both (rowsShape (finiteSourceRows 18)) (six 11 6 4 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x183 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x75 : ([4,3,3,3]++[2]).Perm [4,3,3,3,2] ∨ ConjugateTable ([4,3,3,3]++[2]) [4,3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode28x184 : Both (rowsShape [4,3,3,3,2]) (six 8 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixNode28x163 sixAtom2x2 (by decide) sixMotion28x75
  exact E

private theorem sixNode28x185 : Both (rowsShape [7,6,4,1]) (six 9 4 2 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x184 sixAtom2_1x1_1_1 (by decide) sixMotion28x19
  exact E

private theorem sixPath28x143 : Both (rowsShape (finiteSourceRows 18)) (six 11 6 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x185 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

private theorem sixNode28x186 : Both (rowsShape [7,6,5,4]) (six 10 6 2 2 1 1) := by
  have E := six_join (w:=[7,6,5,4]) sixNode28x159 sixAtom4_3_1x3_3_1_1 (by decide) sixMotion28x65
  exact E

private theorem sixPath28x144 : Both (rowsShape (finiteSourceRows 18)) (six 11 7 3 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x186 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion28x1
  exact E

private theorem sixMotion28x76 : ([3,3,2]++[3,2]).Perm [5,5,3] ∨ ConjugateTable ([3,3,2]++[3,2]) [5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x187 : Both (rowsShape [5,5,3]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x4_1 (by decide) sixMotion28x76
  exact E

private theorem sixMotion28x77 : ([5,5,3]++[1]).Perm [4,3,3,2,2] ∨ ConjugateTable ([5,5,3]++[1]) [4,3,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode28x188 : Both (rowsShape [4,3,3,2,2]) (six 7 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,2]) sixNode28x187 sixAtom1x1 (by decide) sixMotion28x77
  exact E

private theorem sixNode28x189 : Both (rowsShape [7,6,4,1]) (six 9 5 1 1 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode28x188 sixAtom3_1x2_2 (by decide) sixMotion28x61
  exact E

private theorem sixPath28x145 : Both (rowsShape (finiteSourceRows 18)) (six 11 7 3 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 18)) sixNode28x189 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion28x4
  exact E

theorem sixEx28_valid : ∀ x ∈ sixEx28, SixLabel.valid 18 x := by
  simp only [sixEx28,List.forall_mem_cons]
  exact ⟨sixPath28x0,
    sixPath28x1,
    sixPath28x2,
    sixPath28x3,
    sixPath28x4,
    sixPath28x5,
    sixPath28x6,
    sixPath28x7,
    sixPath28x8,
    sixPath28x9,
    sixPath28x10,
    sixPath28x11,
    sixPath28x12,
    sixPath28x13,
    sixPath28x14,
    sixPath28x15,
    sixPath28x16,
    sixPath28x17,
    sixPath28x18,
    sixPath28x19,
    sixPath28x20,
    sixPath28x21,
    sixPath28x22,
    sixPath28x23,
    sixPath28x24,
    sixPath28x25,
    sixPath28x26,
    sixPath28x27,
    sixPath28x28,
    sixPath28x29,
    sixPath28x30,
    sixPath28x31,
    sixPath28x32,
    sixPath28x33,
    sixPath28x34,
    sixPath28x35,
    sixPath28x36,
    sixPath28x37,
    sixPath28x38,
    sixPath28x39,
    sixPath28x40,
    sixPath28x41,
    sixPath28x42,
    sixPath28x43,
    sixPath28x44,
    sixPath28x45,
    sixPath28x46,
    sixPath28x47,
    sixPath28x48,
    sixPath28x49,
    sixPath28x50,
    sixPath28x51,
    sixPath28x52,
    sixPath28x53,
    sixPath28x54,
    sixPath28x55,
    sixPath28x56,
    sixPath28x57,
    sixPath28x58,
    sixPath28x59,
    sixPath28x60,
    sixPath28x61,
    sixPath28x62,
    sixPath28x63,
    sixPath28x64,
    sixPath28x65,
    sixPath28x66,
    sixPath28x67,
    sixPath28x68,
    sixPath28x69,
    sixPath28x70,
    sixPath28x71,
    sixPath28x72,
    sixPath28x73,
    sixPath28x74,
    sixPath28x75,
    sixPath28x76,
    sixPath28x77,
    sixPath28x78,
    sixPath28x79,
    sixPath28x80,
    sixPath28x81,
    sixPath28x82,
    sixPath28x83,
    sixPath28x84,
    sixPath28x85,
    sixPath28x86,
    sixPath28x87,
    sixPath28x88,
    sixPath28x89,
    sixPath28x90,
    sixPath28x91,
    sixPath28x92,
    sixPath28x93,
    sixPath28x94,
    sixPath28x95,
    sixPath28x96,
    sixPath28x97,
    sixPath28x98,
    sixPath28x99,
    sixPath28x100,
    sixPath28x101,
    sixPath28x102,
    sixPath28x103,
    sixPath28x104,
    sixPath28x105,
    sixPath28x106,
    sixPath28x107,
    sixPath28x108,
    sixPath28x109,
    sixPath28x110,
    sixPath28x111,
    sixPath28x112,
    sixPath28x113,
    sixPath28x114,
    sixPath28x115,
    sixPath28x116,
    sixPath28x117,
    sixPath28x118,
    sixPath28x119,
    sixPath28x120,
    sixPath28x121,
    sixPath28x122,
    sixPath28x123,
    sixPath28x124,
    sixPath28x125,
    sixPath28x126,
    sixPath28x127,
    sixPath28x128,
    sixPath28x129,
    sixPath28x130,
    sixPath28x131,
    sixPath28x132,
    sixPath28x133,
    sixPath28x134,
    sixPath28x135,
    sixPath28x136,
    sixPath28x137,
    sixPath28x138,
    sixPath28x139,
    sixPath28x140,
    sixPath28x141,
    sixPath28x142,
    sixPath28x143,
    sixPath28x144,
    sixPath28x145,by simp⟩

#print axioms sixEx28_valid
end
end KiwiLean.S0047.FiniteCore
