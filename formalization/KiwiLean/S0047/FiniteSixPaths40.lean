import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion40
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 40. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion40x0 : ([3,3,2,1,1]++[3,3,3,2,1]).Perm [10,7,5] ∨ ConjugateTable ([3,3,2,1,1]++[3,3,3,2,1]) [10,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x0 : Both (rowsShape [10,7,5]) (six 4 4 4 4 3 3) := by
  have E := six_join (w:=[10,7,5]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_3_2_1x2_2_2_2_2_2 (by decide) sixMotion40x0
  exact E

private theorem sixMotion40x1 : ([10,7,5]++[6,4,1,1]).Perm [10,7,6,5,4,1,1] ∨ ConjugateTable ([10,7,5]++[6,4,1,1]) [10,7,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x1 : Both (rowsShape [10,7,6,5,4,1,1]) (six 6 6 6 6 5 5) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x0 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion40x1
  exact E

private theorem sixMotion40x2 : ([10,7,6,5,4,1,1]++[3,2,1]).Perm (finiteSourceRows 30) ∨ ConjugateTable ([10,7,6,5,4,1,1]++[3,2,1]) (finiteSourceRows 30) :=
  by decide +kernel

private theorem sixPath40x0 : Both (rowsShape (finiteSourceRows 30)) (six 7 7 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x3 : ([3,3,2,2,1]++[3,3,3,1,1]).Perm [10,7,5] ∨ ConjugateTable ([3,3,2,2,1]++[3,3,3,1,1]) [10,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x2 : Both (rowsShape [10,7,5]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[10,7,5]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion40x3
  exact E

private theorem sixNode40x3 : Both (rowsShape [10,7,6,5,4,1,1]) (six 6 6 6 6 6 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x2 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion40x1
  exact E

private theorem sixPath40x1 : Both (rowsShape (finiteSourceRows 30)) (six 7 7 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x4 : ([3,3,3,1]++[3,2,1]).Perm [7,5,4] ∨ ConjugateTable ([3,3,3,1]++[3,2,1]) [7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x4 : Both (rowsShape [7,5,4]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x4
  exact E

private theorem sixMotion40x5 : ([7,5,4]++[5,5,1,1]).Perm [7,5,5,5,4,1,1] ∨ ConjugateTable ([7,5,4]++[5,5,1,1]) [7,5,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x5 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 5 5 4 4 4) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x4 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion40x5
  exact E

private theorem sixMotion40x6 : ([7,5,5,5,4,1,1]++[3,2,1]).Perm [10,7,6,5,4,1,1] ∨ ConjugateTable ([7,5,5,5,4,1,1]++[3,2,1]) [10,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x6 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 6 6 5 5 5) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x2 : Both (rowsShape (finiteSourceRows 30)) (six 8 7 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x7 : ([4,3,3,1]++[3,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x7 : Both (rowsShape [7,5,5,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion40x7
  exact E

private theorem sixMotion40x8 : ([7,5,5,1]++[5,4,1]).Perm [7,5,5,5,4,1,1] ∨ ConjugateTable ([7,5,5,1]++[5,4,1]) [7,5,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x8 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 5 5 5 4 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x7 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x9 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 6 6 6 5 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x3 : Both (rowsShape (finiteSourceRows 30)) (six 8 7 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x10 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 5 5 5 5 2) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x7 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x11 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 6 6 6 6 3) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x4 : Both (rowsShape (finiteSourceRows 30)) (six 8 7 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x12 : Both (rowsShape [7,5,4]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x4
  exact E

private theorem sixNode40x13 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 4 4 4 4) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x12 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion40x5
  exact E

private theorem sixNode40x14 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 5 5 5 5) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x5 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x9 : ([3,3,1,1]++[3,3,3]).Perm [7,5,5] ∨ ConjugateTable ([3,3,1,1]++[3,3,3]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x15 : Both (rowsShape [7,5,5]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion40x9
  exact E

private theorem sixMotion40x10 : ([7,5,5]++[5,4,1,1]).Perm [7,5,5,5,4,1,1] ∨ ConjugateTable ([7,5,5]++[5,4,1,1]) [7,5,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x16 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 5 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x15 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion40x10
  exact E

private theorem sixNode40x17 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 6 5 5 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x6 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x11 : ([3,3,1,1]++[4,3,3]).Perm [7,5,5,1] ∨ ConjugateTable ([3,3,1,1]++[4,3,3]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x18 : Both (rowsShape [7,5,5,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion40x11
  exact E

private theorem sixNode40x19 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 5 5 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x18 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x20 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 6 6 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x7 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x21 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 5 5 4 2) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x18 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x22 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 6 6 5 3) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x8 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x23 : Both (rowsShape [7,5,5,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion40x11
  exact E

private theorem sixNode40x24 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x23 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x25 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 6 6 6 2) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x9 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x12 : ([4,3,1,1]++[3,3,3]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,3]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x26 : Both (rowsShape [7,5,5,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion40x12
  exact E

private theorem sixNode40x27 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x26 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x28 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 5 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x10 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x29 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x26 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x30 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 5 5 3) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x11 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x13 : ([4,3,1,1]++[4,3,3]).Perm [7,5,5,2] ∨ ConjugateTable ([4,3,1,1]++[4,3,3]) [7,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x31 : Both (rowsShape [7,5,5,2]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[7,5,5,2]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion40x13
  exact E

private theorem sixMotion40x14 : ([7,5,5,2]++[5,4,1]).Perm [7,5,5,5,4,2,1] ∨ ConjugateTable ([7,5,5,2]++[5,4,1]) [7,5,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x32 : Both (rowsShape [7,5,5,5,4,2,1]) (six 6 6 6 5 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,2,1]) sixNode40x31 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x14
  exact E

private theorem sixMotion40x15 : ([7,5,5,5,4,2,1]++[3,1,1]).Perm [10,7,6,5,4,1,1] ∨ ConjugateTable ([7,5,5,5,4,2,1]++[3,1,1]) [10,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x33 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 6 4 3) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x32 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x15
  exact E

private theorem sixPath40x12 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x34 : Both (rowsShape [7,5,5,5,4,2,1]) (six 6 6 6 5 4 2) := by
  have E := six_join (w:=[7,5,5,5,4,2,1]) sixNode40x31 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x14
  exact E

private theorem sixNode40x35 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 6 5 2) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x34 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x15
  exact E

private theorem sixPath40x13 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x36 : Both (rowsShape [7,5,5,2]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[7,5,5,2]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion40x13
  exact E

private theorem sixNode40x37 : Both (rowsShape [7,5,5,5,4,2,1]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[7,5,5,5,4,2,1]) sixNode40x36 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x14
  exact E

private theorem sixNode40x38 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 6 6 1) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x37 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x15
  exact E

private theorem sixPath40x14 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x16 : ([4,2,2,1,1]++[2,2]).Perm [7,5,1,1] ∨ ConjugateTable ([4,2,2,1,1]++[2,2]) [7,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x39 : Both (rowsShape [7,5,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,1,1]) sixAtom4_2_2_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion40x16
  exact E

private theorem sixMotion40x17 : ([7,5,1,1]++[5,4,1]).Perm [7,5,5,4,1,1,1] ∨ ConjugateTable ([7,5,1,1]++[5,4,1]) [7,5,5,4,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x40 : Both (rowsShape [7,5,5,4,1,1,1]) (six 5 5 5 5 2 2) := by
  have E := six_join (w:=[7,5,5,4,1,1,1]) sixNode40x39 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x17
  exact E

private theorem sixMotion40x18 : ([7,5,5,4,1,1,1]++[5,3,2]).Perm [10,7,6,5,4,1,1] ∨ ConjugateTable ([7,5,5,4,1,1,1]++[5,3,2]) [10,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x41 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 7 3 3) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x40 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion40x18
  exact E

private theorem sixPath40x15 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 8 4 4) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x42 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 7 4 2) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x40 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion40x18
  exact E

private theorem sixPath40x16 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 8 5 3) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x43 : Both (rowsShape [7,5,5,4,1,1,1]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[7,5,5,4,1,1,1]) sixNode40x39 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x17
  exact E

private theorem sixNode40x44 : Both (rowsShape [10,7,6,5,4,1,1]) (six 7 7 7 7 5 1) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x43 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion40x18
  exact E

private theorem sixPath40x17 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 8 6 2) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x19 : ([4,3,2,1]++[4,3,3]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,3]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x45 : Both (rowsShape [7,6,5,2]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion40x19
  exact E

private theorem sixMotion40x20 : ([7,6,5,2]++[5,4,1]).Perm [7,6,5,5,4,2,1] ∨ ConjugateTable ([7,6,5,2]++[5,4,1]) [7,6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x46 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode40x45 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x20
  exact E

private theorem sixMotion40x21 : ([7,6,5,5,4,2,1]++[3,1,1]).Perm [10,7,6,5,4,2,1] ∨ ConjugateTable ([7,6,5,5,4,2,1]++[3,1,1]) [10,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x47 : Both (rowsShape [10,7,6,5,4,2,1]) (six 7 7 7 7 6 1) := by
  have E := six_join (w:=[10,7,6,5,4,2,1]) sixNode40x46 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x21
  exact E

private theorem sixMotion40x22 : ([10,7,6,5,4,2,1]++[3,1,1]).Perm (finiteSourceRows 30) ∨ ConjugateTable ([10,7,6,5,4,2,1]++[3,1,1]) (finiteSourceRows 30) :=
  by decide +kernel

private theorem sixPath40x18 : Both (rowsShape (finiteSourceRows 30)) (six 8 8 8 8 7 1) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x47 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x22
  exact E

private theorem sixMotion40x23 : ([3,3,3,1]++[3,3,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x48 : Both (rowsShape [7,5,5]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion40x23
  exact E

private theorem sixNode40x49 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 6 4 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x48 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion40x10
  exact E

private theorem sixNode40x50 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 7 5 5 5 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x19 : Both (rowsShape (finiteSourceRows 30)) (six 9 8 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x51 : Both (rowsShape [7,5,5,1]) (six 5 4 3 2 2 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_1_1x3_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion40x12
  exact E

private theorem sixNode40x52 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 6 5 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x51 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x53 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 7 6 5 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x20 : Both (rowsShape (finiteSourceRows 30)) (six 9 8 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x54 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x26 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion40x8
  exact E

private theorem sixNode40x55 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 7 7 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x21 : Both (rowsShape (finiteSourceRows 30)) (six 9 8 8 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x24 : ([3,3,3,1]++[4,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([3,3,3,1]++[4,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x56 : Both (rowsShape [7,5,5,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion40x24
  exact E

private theorem sixNode40x57 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 6 6 5 2 2) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x56 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x58 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 7 7 6 3 3) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x22 : Both (rowsShape (finiteSourceRows 30)) (six 9 8 8 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x59 : Both (rowsShape [7,5,5,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion40x24
  exact E

private theorem sixNode40x60 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 7 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x59 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x61 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 8 5 5 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x23 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x62 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 7 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x59 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x63 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 8 5 5 5 3) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x24 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x64 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 7 5 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x26 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x65 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 8 6 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x25 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x66 : Both (rowsShape [7,5,5,1]) (six 5 5 3 2 2 1) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion40x24
  exact E

private theorem sixNode40x67 : Both (rowsShape [7,5,5,5,4,1,1]) (six 7 7 5 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x66 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x68 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 8 6 5 5 2) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x26 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x25 : ([4,3,3]++[4,3,2,1]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,3]++[4,3,2,1]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x69 : Both (rowsShape [7,6,5,2]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion40x25
  exact E

private theorem sixNode40x70 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 5 5 5 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode40x69 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x20
  exact E

private theorem sixNode40x71 : Both (rowsShape [10,7,6,5,4,2,1]) (six 8 8 6 6 6 1) := by
  have E := six_join (w:=[10,7,6,5,4,2,1]) sixNode40x70 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x21
  exact E

private theorem sixPath40x27 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 7 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x71 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x22
  exact E

private theorem sixMotion40x26 : ([5,3,2]++[3,3,1]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,2]++[3,3,1]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x72 : Both (rowsShape [6,5,4,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion40x26
  exact E

private theorem sixMotion40x27 : ([6,5,4,1,1]++[4,4]).Perm [7,5,5,5,2,1] ∨ ConjugateTable ([6,5,4,1,1]++[4,4]) [7,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x73 : Both (rowsShape [7,5,5,5,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[7,5,5,5,2,1]) sixNode40x72 sixAtom4_4x2_2_2_2 (by decide) sixMotion40x27
  exact E

private theorem sixMotion40x28 : ([7,5,5,5,2,1]++[4,3,1,1]).Perm [10,7,6,5,4,1,1] ∨ ConjugateTable ([7,5,5,5,2,1]++[4,3,1,1]) [10,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x74 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 8 8 7 2 1) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x73 sixAtom4_3_1_1x2_2_2_2_1 (by decide) sixMotion40x28
  exact E

private theorem sixPath40x28 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 9 8 3 2) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x29 : ([4,3,1,1]++[4,3,1]).Perm [4,4,3,3,1,1,1] ∨ ConjugateTable ([4,3,1,1]++[4,3,1]) [4,4,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x75 : Both (rowsShape [4,4,3,3,1,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,3,3,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion40x29
  exact E

private theorem sixMotion40x30 : ([4,4,3,3,1,1,1]++[3,3,2]).Perm [10,7,6,2] ∨ ConjugateTable ([4,4,3,3,1,1,1]++[3,3,2]) [10,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x76 : Both (rowsShape [10,7,6,2]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[10,7,6,2]) sixNode40x75 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion40x30
  exact E

private theorem sixMotion40x31 : ([10,7,6,2]++[5,4,1]).Perm [10,7,6,5,4,2,1] ∨ ConjugateTable ([10,7,6,2]++[5,4,1]) [10,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode40x77 : Both (rowsShape [10,7,6,5,4,2,1]) (six 8 8 8 7 3 1) := by
  have E := six_join (w:=[10,7,6,5,4,2,1]) sixNode40x76 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion40x31
  exact E

private theorem sixPath40x29 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 9 8 4 1) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x77 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x22
  exact E

private theorem sixMotion40x32 : ([5,3,1,1]++[3,3,2]).Perm [7,5,4,1,1] ∨ ConjugateTable ([5,3,1,1]++[3,3,2]) [7,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x78 : Both (rowsShape [7,5,4,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,5,4,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion40x32
  exact E

private theorem sixMotion40x33 : ([7,5,4,1,1]++[4,4]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1,1]++[4,4]) [7,5,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x79 : Both (rowsShape [7,5,5,5,2,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode40x78 sixAtom4_4x2_2_2_2 (by decide) sixMotion40x33
  exact E

private theorem sixMotion40x34 : ([7,5,5,5,2,1,1]++[4,3,1]).Perm [10,7,6,5,4,1,1] ∨ ConjugateTable ([7,5,5,5,2,1,1]++[4,3,1]) [10,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x80 : Both (rowsShape [10,7,6,5,4,1,1]) (six 8 8 8 8 1 1) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x79 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion40x34
  exact E

private theorem sixPath40x30 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 9 9 2 2) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixMotion40x35 : ([4,3,2,1]++[4,4]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x81 : Both (rowsShape [6,5,4,3]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion40x35
  exact E

private theorem sixMotion40x36 : ([6,5,4,3]++[5,2,1]).Perm [7,6,5,4,3,1] ∨ ConjugateTable ([6,5,4,3]++[5,2,1]) [7,6,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x82 : Both (rowsShape [7,6,5,4,3,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,5,4,3,1]) sixNode40x81 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion40x36
  exact E

private theorem sixMotion40x37 : ([7,6,5,4,3,1]++[5,2,1,1]).Perm [10,7,6,5,4,2,1] ∨ ConjugateTable ([7,6,5,4,3,1]++[5,2,1,1]) [10,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode40x83 : Both (rowsShape [10,7,6,5,4,2,1]) (six 8 8 8 8 2 1) := by
  have E := six_join (w:=[10,7,6,5,4,2,1]) sixNode40x82 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion40x37
  exact E

private theorem sixPath40x31 : Both (rowsShape (finiteSourceRows 30)) (six 9 9 9 9 3 1) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x83 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion40x22
  exact E

private theorem sixNode40x84 : Both (rowsShape [7,5,5,5,4,1,1]) (six 8 7 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x51 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x85 : Both (rowsShape [10,7,6,5,4,1,1]) (six 9 8 5 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x32 : Both (rowsShape (finiteSourceRows 30)) (six 10 9 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

private theorem sixNode40x86 : Both (rowsShape [7,5,5,5,4,1,1]) (six 8 8 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode40x59 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion40x8
  exact E

private theorem sixNode40x87 : Both (rowsShape [10,7,6,5,4,1,1]) (six 9 9 4 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,4,1,1]) sixNode40x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x6
  exact E

private theorem sixPath40x33 : Both (rowsShape (finiteSourceRows 30)) (six 10 10 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 30)) sixNode40x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion40x2
  exact E

theorem sixEx40_valid : ∀ x ∈ sixEx40, SixLabel.valid 30 x := by
  simp only [sixEx40,List.forall_mem_cons]
  exact ⟨sixPath40x0,
    sixPath40x1,
    sixPath40x2,
    sixPath40x3,
    sixPath40x4,
    sixPath40x5,
    sixPath40x6,
    sixPath40x7,
    sixPath40x8,
    sixPath40x9,
    sixPath40x10,
    sixPath40x11,
    sixPath40x12,
    sixPath40x13,
    sixPath40x14,
    sixPath40x15,
    sixPath40x16,
    sixPath40x17,
    sixPath40x18,
    sixPath40x19,
    sixPath40x20,
    sixPath40x21,
    sixPath40x22,
    sixPath40x23,
    sixPath40x24,
    sixPath40x25,
    sixPath40x26,
    sixPath40x27,
    sixPath40x28,
    sixPath40x29,
    sixPath40x30,
    sixPath40x31,
    sixPath40x32,
    sixPath40x33,by simp⟩

#print axioms sixEx40_valid
end
end KiwiLean.S0047.FiniteCore
