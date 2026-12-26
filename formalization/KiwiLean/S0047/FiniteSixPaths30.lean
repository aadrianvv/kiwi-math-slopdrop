import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion30
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 30. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion30x0 : ([4,4,2,1,1]++[5,4,3]).Perm [8,6,5,4,1] ∨ ConjugateTable ([4,4,2,1,1]++[5,4,3]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x0 : Both (rowsShape [8,6,5,4,1]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[8,6,5,4,1]) sixAtom4_4_2_1_1x2_2_2_2_2_2 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion30x0
  exact E

private theorem sixMotion30x1 : ([8,6,5,4,1]++[3,2,1]).Perm (finiteSourceRows 20) ∨ ConjugateTable ([8,6,5,4,1]++[3,2,1]) (finiteSourceRows 20) :=
  by decide +kernel

private theorem sixPath30x0 : Both (rowsShape (finiteSourceRows 20)) (six 5 5 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x0 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x2 : ([5,4,3]++[4,4,2,1,1]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,3]++[4,4,2,1,1]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x1 : Both (rowsShape [8,6,5,4,1]) (six 5 4 4 4 4 3) := by
  have E := six_join (w:=[8,6,5,4,1]) sixAtom5_4_3x3_2_2_2_2_1 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion30x2
  exact E

private theorem sixPath30x1 : Both (rowsShape (finiteSourceRows 20)) (six 6 5 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x2 : Both (rowsShape [8,6,5,4,1]) (six 5 5 4 4 3 3) := by
  have E := six_join (w:=[8,6,5,4,1]) sixAtom5_4_3x3_3_2_2_1_1 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion30x2
  exact E

private theorem sixPath30x2 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x3 : ([3,2,2,1]++[5,3,2,1]).Perm [8,6,3,1,1] ∨ ConjugateTable ([3,2,2,1]++[5,3,2,1]) [8,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x3 : Both (rowsShape [8,6,3,1,1]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[8,6,3,1,1]) sixAtom3_2_2_1x2_2_1_1_1_1 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion30x3
  exact E

private theorem sixMotion30x4 : ([8,6,3,1,1]++[5,4,2]).Perm (finiteSourceRows 20) ∨ ConjugateTable ([8,6,3,1,1]++[5,4,2]) (finiteSourceRows 20) :=
  by decide +kernel

private theorem sixPath30x3 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x3 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion30x4
  exact E

private theorem sixNode30x4 : Both (rowsShape [8,6,5,4,1]) (six 5 5 5 3 3 3) := by
  have E := six_join (w:=[8,6,5,4,1]) sixAtom5_4_3x3_3_3_1_1_1 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion30x2
  exact E

private theorem sixPath30x4 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x5 : ([5,3,2]++[2,1]).Perm [5,4,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,1]) [5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x5 : Both (rowsShape [5,4,2,1,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion30x5
  exact E

private theorem sixMotion30x6 : ([5,4,2,1,1]++[4,4,3]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,2,1,1]++[4,4,3]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x6 : Both (rowsShape [8,6,5,4,1]) (six 5 5 5 4 3 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x5 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion30x6
  exact E

private theorem sixPath30x5 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x7 : ([3,3,2,1]++[5,2,2,1]).Perm [8,6,3,1,1] ∨ ConjugateTable ([3,3,2,1]++[5,2,2,1]) [8,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x7 : Both (rowsShape [8,6,3,1,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[8,6,3,1,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion30x7
  exact E

private theorem sixPath30x6 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x7 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion30x4
  exact E

private theorem sixMotion30x8 : ([4,3,2,1]++[4,4,1,1]).Perm [8,5,4,3] ∨ ConjugateTable ([4,3,2,1]++[4,4,1,1]) [8,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x8 : Both (rowsShape [8,5,4,3]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[8,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion30x8
  exact E

private theorem sixMotion30x9 : ([8,5,4,3]++[6,2,1,1]).Perm (finiteSourceRows 20) ∨ ConjugateTable ([8,5,4,3]++[6,2,1,1]) (finiteSourceRows 20) :=
  by decide +kernel

private theorem sixPath30x7 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x8 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion30x9
  exact E

private theorem sixPath30x8 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x8 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion30x9
  exact E

private theorem sixNode30x9 : Both (rowsShape [8,5,4,3]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[8,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion30x8
  exact E

private theorem sixPath30x9 : Both (rowsShape (finiteSourceRows 20)) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x9 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion30x9
  exact E

private theorem sixNode30x10 : Both (rowsShape [8,6,5,4,1]) (six 6 5 4 3 3 3) := by
  have E := six_join (w:=[8,6,5,4,1]) sixAtom5_4_3x4_3_2_1_1_1 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion30x2
  exact E

private theorem sixPath30x10 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x10 : ([5,3,1]++[2,2]).Perm [5,4,2,1,1] ∨ ConjugateTable ([5,3,1]++[2,2]) [5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x11 : Both (rowsShape [5,4,2,1,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion30x10
  exact E

private theorem sixNode30x12 : Both (rowsShape [8,6,5,4,1]) (six 6 5 4 4 3 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x11 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion30x6
  exact E

private theorem sixPath30x11 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x11 : ([3,2,2,1,1]++[5,3,2]).Perm [8,6,3,1,1] ∨ ConjugateTable ([3,2,2,1,1]++[5,3,2]) [8,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x13 : Both (rowsShape [8,6,3,1,1]) (six 5 4 3 3 3 1) := by
  have E := six_join (w:=[8,6,3,1,1]) sixAtom3_2_2_1_1x3_2_1_1_1_1 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion30x11
  exact E

private theorem sixPath30x12 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x13 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion30x4
  exact E

private theorem sixMotion30x12 : ([5,4,1]++[2,1]).Perm [5,4,2,1,1] ∨ ConjugateTable ([5,4,1]++[2,1]) [5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x14 : Both (rowsShape [5,4,2,1,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion30x12
  exact E

private theorem sixNode30x15 : Both (rowsShape [8,6,5,4,1]) (six 6 5 5 3 3 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x14 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion30x6
  exact E

private theorem sixPath30x13 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x13 : ([5,4,1]++[4,4]).Perm [5,4,4,4,1] ∨ ConjugateTable ([5,4,1]++[4,4]) [5,4,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x16 : Both (rowsShape [5,4,4,4,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x13
  exact E

private theorem sixMotion30x14 : ([5,4,4,4,1]++[3,2,1]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,4,4,1]++[3,2,1]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x17 : Both (rowsShape [8,6,5,4,1]) (six 6 5 5 4 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x14
  exact E

private theorem sixPath30x14 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x15 : ([5,3,2]++[3,1]).Perm [5,4,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,1]) [5,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x18 : Both (rowsShape [5,4,3,1,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion30x15
  exact E

private theorem sixMotion30x16 : ([5,4,3,1,1]++[4,4,2]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,3,1,1]++[4,4,2]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x19 : Both (rowsShape [8,6,5,4,1]) (six 6 5 5 4 3 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x18 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion30x16
  exact E

private theorem sixPath30x15 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x17 : ([4,4,1,1]++[4,3,2,1]).Perm [8,5,4,3] ∨ ConjugateTable ([4,4,1,1]++[4,3,2,1]) [8,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x20 : Both (rowsShape [8,5,4,3]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[8,5,4,3]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion30x17
  exact E

private theorem sixPath30x16 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x20 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion30x9
  exact E

private theorem sixMotion30x18 : ([5,3,2]++[4,1,1]).Perm [5,4,3,2,1,1] ∨ ConjugateTable ([5,3,2]++[4,1,1]) [5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x21 : Both (rowsShape [5,4,3,2,1,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[5,4,3,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion30x18
  exact E

private theorem sixMotion30x19 : ([5,4,3,2,1,1]++[4,4]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,3,2,1,1]++[4,4]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x22 : Both (rowsShape [8,6,5,4,1]) (six 6 5 5 5 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x21 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x19
  exact E

private theorem sixPath30x17 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x20 : ([5,3,2]++[3,2]).Perm [5,5,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,2]) [5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x23 : Both (rowsShape [5,5,3,1,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion30x20
  exact E

private theorem sixMotion30x21 : ([5,5,3,1,1]++[4,4,2]).Perm [8,6,5,4,2] ∨ ConjugateTable ([5,5,3,1,1]++[4,4,2]) [8,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x24 : Both (rowsShape [8,6,5,4,2]) (six 6 5 5 5 3 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x23 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion30x21
  exact E

private theorem sixMotion30x22 : ([8,6,5,4,2]++[3,1,1]).Perm (finiteSourceRows 20) ∨ ConjugateTable ([8,6,5,4,2]++[3,1,1]) (finiteSourceRows 20) :=
  by decide +kernel

private theorem sixPath30x18 : Both (rowsShape (finiteSourceRows 20)) (six 7 6 6 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x24 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixNode30x25 : Both (rowsShape [8,6,5,4,1]) (six 6 6 3 3 3 3) := by
  have E := six_join (w:=[8,6,5,4,1]) sixAtom5_4_3x4_4_1_1_1_1 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion30x2
  exact E

private theorem sixPath30x19 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x26 : Both (rowsShape [5,4,2,1,1]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion30x5
  exact E

private theorem sixNode30x27 : Both (rowsShape [8,6,5,4,1]) (six 6 6 4 3 3 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x26 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion30x6
  exact E

private theorem sixPath30x20 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x28 : Both (rowsShape [5,4,3,1,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_2 (by decide) sixMotion30x15
  exact E

private theorem sixNode30x29 : Both (rowsShape [8,6,5,4,1]) (six 6 6 4 4 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x28 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion30x16
  exact E

private theorem sixPath30x21 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x30 : Both (rowsShape [8,6,5,4,1]) (six 6 6 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x28 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion30x16
  exact E

private theorem sixPath30x22 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x31 : Both (rowsShape [8,5,4,3]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[8,5,4,3]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion30x17
  exact E

private theorem sixPath30x23 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x31 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion30x9
  exact E

private theorem sixMotion30x23 : ([4,3,1]++[4,2]).Perm [5,4,3,2] ∨ ConjugateTable ([4,3,1]++[4,2]) [5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x32 : Both (rowsShape [5,4,3,2]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion30x23
  exact E

private theorem sixMotion30x24 : ([5,4,3,2]++[4,4,1,1]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,3,2]++[4,4,1,1]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x33 : Both (rowsShape [8,6,5,4,1]) (six 6 6 5 3 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x32 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion30x24
  exact E

private theorem sixPath30x24 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x34 : Both (rowsShape [8,6,5,4,1]) (six 6 6 5 3 3 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x32 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion30x24
  exact E

private theorem sixPath30x25 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x25 : ([3,3,2]++[2,1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2]++[2,1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x35 : Both (rowsShape [5,4,2]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion30x25
  exact E

private theorem sixMotion30x26 : ([5,4,2]++[4,4]).Perm [5,4,4,4,2] ∨ ConjugateTable ([5,4,2]++[4,4]) [5,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x36 : Both (rowsShape [5,4,4,4,2]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixNode30x35 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x26
  exact E

private theorem sixMotion30x27 : ([5,4,4,4,2]++[3,1,1]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,4,4,2]++[3,1,1]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x37 : Both (rowsShape [8,6,5,4,1]) (six 6 6 5 4 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x36 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x26 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x28 : ([4,2,2]++[4,3]).Perm [5,5,3,2] ∨ ConjugateTable ([4,2,2]++[4,3]) [5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x38 : Both (rowsShape [5,5,3,2]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[5,5,3,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion30x28
  exact E

private theorem sixMotion30x29 : ([5,5,3,2]++[4,4,1,1]).Perm [8,6,5,4,2] ∨ ConjugateTable ([5,5,3,2]++[4,4,1,1]) [8,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x39 : Both (rowsShape [8,6,5,4,2]) (six 6 6 5 4 3 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x38 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion30x29
  exact E

private theorem sixPath30x27 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 6 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x39 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixMotion30x30 : ([4,3,1]++[4,4]).Perm [4,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[4,4]) [4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x40 : Both (rowsShape [4,4,4,3,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x30
  exact E

private theorem sixMotion30x31 : ([4,4,4,3,1]++[5,2,1]).Perm [8,6,5,4,1] ∨ ConjugateTable ([4,4,4,3,1]++[5,2,1]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x41 : Both (rowsShape [8,6,5,4,1]) (six 6 6 5 5 1 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x40 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion30x31
  exact E

private theorem sixPath30x28 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 6 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x32 : ([3,3,2]++[2,2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2]++[2,2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x42 : Both (rowsShape [5,5,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion30x32
  exact E

private theorem sixMotion30x33 : ([5,5,2]++[4,4]).Perm [5,5,4,4,2] ∨ ConjugateTable ([5,5,2]++[4,4]) [5,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x43 : Both (rowsShape [5,5,4,4,2]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,4,2]) sixNode30x42 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x33
  exact E

private theorem sixMotion30x34 : ([5,5,4,4,2]++[3,1,1]).Perm [8,6,5,4,2] ∨ ConjugateTable ([5,5,4,4,2]++[3,1,1]) [8,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x44 : Both (rowsShape [8,6,5,4,2]) (six 6 6 5 5 2 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x43 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x34
  exact E

private theorem sixPath30x29 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 6 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x44 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixMotion30x35 : ([3,3,2,1]++[3,3,2,1]).Perm [8,6,4] ∨ ConjugateTable ([3,3,2,1]++[3,3,2,1]) [8,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x45 : Both (rowsShape [8,6,4]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[8,6,4]) sixAtom3_3_2_1x2_2_2_1_1_1 ⟨true,sixAtom3_3_2_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion30x35
  exact E

private theorem sixMotion30x36 : ([8,6,4]++[5,3,1]).Perm [8,6,5,4,3,1] ∨ ConjugateTable ([8,6,4]++[5,3,1]) [8,6,5,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x46 : Both (rowsShape [8,6,5,4,3,1]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[8,6,5,4,3,1]) sixNode30x45 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion30x36
  exact E

private theorem sixMotion30x37 : ([8,6,5,4,3,1]++[2,1]).Perm (finiteSourceRows 20) ∨ ConjugateTable ([8,6,5,4,3,1]++[2,1]) (finiteSourceRows 20) :=
  by decide +kernel

private theorem sixPath30x30 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x46 sixAtom2_1x1_1_1 (by decide) sixMotion30x37
  exact E

private theorem sixMotion30x38 : ([4,3,2]++[4,2]).Perm [5,5,3,2] ∨ ConjugateTable ([4,3,2]++[4,2]) [5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x47 : Both (rowsShape [5,5,3,2]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion30x38
  exact E

private theorem sixNode30x48 : Both (rowsShape [8,6,5,4,2]) (six 6 6 6 3 2 2) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x47 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion30x29
  exact E

private theorem sixPath30x31 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 7 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x48 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixNode30x49 : Both (rowsShape [8,6,5,4,2]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x47 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion30x29
  exact E

private theorem sixPath30x32 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 7 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x49 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixMotion30x39 : ([5,2,1,1]++[4,3]).Perm [5,4,3,2,1,1] ∨ ConjugateTable ([5,2,1,1]++[4,3]) [5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x50 : Both (rowsShape [5,4,3,2,1,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,1,1]) sixAtom5_2_1_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion30x39
  exact E

private theorem sixNode30x51 : Both (rowsShape [8,6,5,4,1]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x50 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x19
  exact E

private theorem sixPath30x33 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 7 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x40 : ([4,3,2]++[4,3]).Perm [5,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3]) [5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x52 : Both (rowsShape [5,5,4,2]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion30x40
  exact E

private theorem sixMotion30x41 : ([5,5,4,2]++[4,3,1,1]).Perm [8,6,5,4,2] ∨ ConjugateTable ([5,5,4,2]++[4,3,1,1]) [8,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x53 : Both (rowsShape [8,6,5,4,2]) (six 6 6 6 4 2 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x52 sixAtom4_3_1_1x2_2_2_2_1 (by decide) sixMotion30x41
  exact E

private theorem sixPath30x34 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 7 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixMotion30x42 : ([5,3,2]++[4,3]).Perm [5,5,4,2,1] ∨ ConjugateTable ([5,3,2]++[4,3]) [5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x54 : Both (rowsShape [5,5,4,2,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[5,5,4,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion30x42
  exact E

private theorem sixMotion30x43 : ([5,5,4,2,1]++[4,3,1]).Perm [8,6,5,4,2] ∨ ConjugateTable ([5,5,4,2,1]++[4,3,1]) [8,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x55 : Both (rowsShape [8,6,5,4,2]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x54 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion30x43
  exact E

private theorem sixPath30x35 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 7 6 2 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x55 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixMotion30x44 : ([5,3,1,1]++[4,4]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x56 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x44
  exact E

private theorem sixMotion30x45 : ([5,4,4,3,1,1]++[2,2]).Perm [8,6,4,3,1] ∨ ConjugateTable ([5,4,4,3,1,1]++[2,2]) [8,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x57 : Both (rowsShape [8,6,4,3,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[8,6,4,3,1]) sixNode30x56 sixAtom2_2x1_1_1_1 (by decide) sixMotion30x45
  exact E

private theorem sixMotion30x46 : ([8,6,4,3,1]++[5,2,1]).Perm (finiteSourceRows 20) ∨ ConjugateTable ([8,6,4,3,1]++[5,2,1]) (finiteSourceRows 20) :=
  by decide +kernel

private theorem sixPath30x36 : Both (rowsShape (finiteSourceRows 20)) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x57 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion30x46
  exact E

private theorem sixMotion30x47 : ([4,3,1]++[4,1]).Perm [4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[4,1]) [4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x58 : Both (rowsShape [4,4,3,1,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_1x3_2 (by decide) sixMotion30x47
  exact E

private theorem sixMotion30x48 : ([4,4,3,1,1]++[5,4,2]).Perm [8,6,5,4,1] ∨ ConjugateTable ([4,4,3,1,1]++[5,4,2]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x59 : Both (rowsShape [8,6,5,4,1]) (six 7 6 3 3 3 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x58 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion30x48
  exact E

private theorem sixPath30x37 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x60 : Both (rowsShape [5,4,4,4,1]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion30x13
  exact E

private theorem sixNode30x61 : Both (rowsShape [8,6,5,4,1]) (six 7 6 4 3 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x14
  exact E

private theorem sixPath30x38 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x49 : ([4,4,2]++[3,1]).Perm [5,4,3,2] ∨ ConjugateTable ([4,4,2]++[3,1]) [5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x62 : Both (rowsShape [5,4,3,2]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion30x49
  exact E

private theorem sixNode30x63 : Both (rowsShape [8,6,5,4,1]) (six 7 6 4 3 3 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x62 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion30x24
  exact E

private theorem sixPath30x39 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x64 : Both (rowsShape [5,4,2]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion30x25
  exact E

private theorem sixNode30x65 : Both (rowsShape [5,4,4,4,2]) (six 6 5 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixNode30x64 sixAtom4_4x2_2_2_2 (by decide) sixMotion30x26
  exact E

private theorem sixNode30x66 : Both (rowsShape [8,6,5,4,1]) (six 7 6 4 4 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x65 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x40 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x67 : Both (rowsShape [5,5,3,2]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[5,5,3,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_3x3_2_1_1 (by decide) sixMotion30x28
  exact E

private theorem sixNode30x68 : Both (rowsShape [8,6,5,4,2]) (six 7 6 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x67 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion30x29
  exact E

private theorem sixPath30x41 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x68 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixMotion30x50 : ([3,3,2]++[3,1]).Perm [5,4,3] ∨ ConjugateTable ([3,3,2]++[3,1]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x69 : Both (rowsShape [5,4,3]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion30x50
  exact E

private theorem sixMotion30x51 : ([5,4,3]++[4,4,1]).Perm [5,4,4,4,3,1] ∨ ConjugateTable ([5,4,3]++[4,4,1]) [5,4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x70 : Both (rowsShape [5,4,4,4,3,1]) (six 6 5 4 2 2 2) := by
  have E := six_join (w:=[5,4,4,4,3,1]) sixNode30x69 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion30x51
  exact E

private theorem sixMotion30x52 : ([5,4,4,4,3,1]++[2,1]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,4,4,3,1]++[2,1]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x71 : Both (rowsShape [8,6,5,4,1]) (six 7 6 5 2 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x70 sixAtom2_1x1_1_1 (by decide) sixMotion30x52
  exact E

private theorem sixPath30x42 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x53 : ([4,4,2]++[5,4]).Perm [5,4,4,4,2] ∨ ConjugateTable ([4,4,2]++[5,4]) [5,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x72 : Both (rowsShape [5,4,4,4,2]) (six 6 5 4 2 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom5_4x3_3_2_1 (by decide) sixMotion30x53
  exact E

private theorem sixNode30x73 : Both (rowsShape [8,6,5,4,1]) (six 7 6 5 3 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x72 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x43 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x73 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x54 : ([5,3,1]++[4,3]).Perm [5,4,4,2,1] ∨ ConjugateTable ([5,3,1]++[4,3]) [5,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x74 : Both (rowsShape [5,4,4,2,1]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,2,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion30x54
  exact E

private theorem sixMotion30x55 : ([5,4,4,2,1]++[4,3,1]).Perm [8,6,5,4,1] ∨ ConjugateTable ([5,4,4,2,1]++[4,3,1]) [8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x75 : Both (rowsShape [8,6,5,4,1]) (six 7 6 5 4 1 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x74 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion30x55
  exact E

private theorem sixPath30x44 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 6 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x76 : Both (rowsShape [5,4,4,4,2]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom5_4x3_3_3 (by decide) sixMotion30x53
  exact E

private theorem sixNode30x77 : Both (rowsShape [8,6,5,4,1]) (six 7 6 6 2 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x76 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x45 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 7 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x77 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x56 : ([5,4,1]++[4,2]).Perm [5,4,4,2,1] ∨ ConjugateTable ([5,4,1]++[4,2]) [5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x78 : Both (rowsShape [5,4,4,2,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[5,4,4,2,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion30x56
  exact E

private theorem sixNode30x79 : Both (rowsShape [8,6,5,4,1]) (six 7 6 6 3 1 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x78 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion30x55
  exact E

private theorem sixPath30x46 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 7 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x57 : ([4,4,2]++[5,5]).Perm [5,5,4,4,2] ∨ ConjugateTable ([4,4,2]++[5,5]) [5,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x80 : Both (rowsShape [5,5,4,4,2]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[5,5,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion30x57
  exact E

private theorem sixNode30x81 : Both (rowsShape [8,6,5,4,2]) (six 7 6 6 3 2 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x80 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x34
  exact E

private theorem sixPath30x47 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 7 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x81 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixNode30x82 : Both (rowsShape [5,5,4,2,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,2,1]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion30x42
  exact E

private theorem sixNode30x83 : Both (rowsShape [8,6,5,4,2]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[8,6,5,4,2]) sixNode30x82 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion30x43
  exact E

private theorem sixPath30x48 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 7 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x83 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x22
  exact E

private theorem sixMotion30x58 : ([5,4,3,1,1]++[3,3,2]).Perm [8,6,5,2,1] ∨ ConjugateTable ([5,4,3,1,1]++[3,3,2]) [8,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x84 : Both (rowsShape [8,6,5,2,1]) (six 6 5 5 4 1 1) := by
  have E := six_join (w:=[8,6,5,2,1]) sixNode30x18 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion30x58
  exact E

private theorem sixMotion30x59 : ([8,6,5,2,1]++[4,3,1]).Perm (finiteSourceRows 20) ∨ ConjugateTable ([8,6,5,2,1]++[4,3,1]) (finiteSourceRows 20) :=
  by decide +kernel

private theorem sixPath30x49 : Both (rowsShape (finiteSourceRows 20)) (six 8 7 7 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x84 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion30x59
  exact E

private theorem sixNode30x85 : Both (rowsShape [5,4,3,1,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion30x15
  exact E

private theorem sixNode30x86 : Both (rowsShape [8,6,5,4,1]) (six 7 7 3 3 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x85 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion30x16
  exact E

private theorem sixPath30x50 : Both (rowsShape (finiteSourceRows 20)) (six 8 8 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x87 : Both (rowsShape [8,6,5,4,1]) (six 7 7 3 3 3 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x85 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion30x16
  exact E

private theorem sixPath30x51 : Both (rowsShape (finiteSourceRows 20)) (six 8 8 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x88 : Both (rowsShape [5,4,3]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion30x50
  exact E

private theorem sixNode30x89 : Both (rowsShape [5,4,4,4,3,1]) (six 6 6 3 2 2 2) := by
  have E := six_join (w:=[5,4,4,4,3,1]) sixNode30x88 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion30x51
  exact E

private theorem sixNode30x90 : Both (rowsShape [8,6,5,4,1]) (six 7 7 4 2 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x89 sixAtom2_1x1_1_1 (by decide) sixMotion30x52
  exact E

private theorem sixPath30x52 : Both (rowsShape (finiteSourceRows 20)) (six 8 8 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x91 : Both (rowsShape [5,4,4,4,2]) (six 6 6 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixNode30x35 sixAtom4_4x3_3_1_1 (by decide) sixMotion30x26
  exact E

private theorem sixNode30x92 : Both (rowsShape [8,6,5,4,1]) (six 7 7 4 3 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x91 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x53 : Both (rowsShape (finiteSourceRows 20)) (six 8 8 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x60 : ([4,3,1]++[5,3]).Perm [5,4,4,2,1] ∨ ConjugateTable ([4,3,1]++[5,3]) [5,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x93 : Both (rowsShape [5,4,4,2,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_3x3_3_1_1 (by decide) sixMotion30x60
  exact E

private theorem sixNode30x94 : Both (rowsShape [8,6,5,4,1]) (six 7 7 4 4 1 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x93 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion30x55
  exact E

private theorem sixPath30x54 : Both (rowsShape (finiteSourceRows 20)) (six 8 8 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x95 : Both (rowsShape [5,4,4,2,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_3x3_3_2 (by decide) sixMotion30x60
  exact E

private theorem sixNode30x96 : Both (rowsShape [8,6,5,4,1]) (six 7 7 5 2 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x95 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion30x55
  exact E

private theorem sixPath30x55 : Both (rowsShape (finiteSourceRows 20)) (six 8 8 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x61 : ([3,3,2,1]++[3,3,3,1]).Perm [8,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3,1]) [8,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x97 : Both (rowsShape [8,6,5]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[8,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3_1x3_3_3_1 (by decide) sixMotion30x61
  exact E

private theorem sixMotion30x62 : ([8,6,5]++[2,1]).Perm [8,6,5,2,1] ∨ ConjugateTable ([8,6,5]++[2,1]) [8,6,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode30x98 : Both (rowsShape [8,6,5,2,1]) (six 6 6 6 2 1 1) := by
  have E := six_join (w:=[8,6,5,2,1]) sixNode30x97 sixAtom2_1x1_1_1 (by decide) sixMotion30x62
  exact E

private theorem sixPath30x56 : Both (rowsShape (finiteSourceRows 20)) (six 8 8 8 4 1 1) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x98 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion30x59
  exact E

private theorem sixNode30x99 : Both (rowsShape [5,4,4,4,1]) (six 7 6 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4x4_4 (by decide) sixMotion30x13
  exact E

private theorem sixNode30x100 : Both (rowsShape [8,6,5,4,1]) (six 8 7 3 2 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x14
  exact E

private theorem sixPath30x57 : Both (rowsShape (finiteSourceRows 20)) (six 9 8 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x101 : Both (rowsShape [5,4,4,4,2]) (six 7 6 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixNode30x64 sixAtom4_4x3_3_1_1 (by decide) sixMotion30x26
  exact E

private theorem sixNode30x102 : Both (rowsShape [8,6,5,4,1]) (six 8 7 3 3 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x101 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x58 : Both (rowsShape (finiteSourceRows 20)) (six 9 8 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x103 : Both (rowsShape [5,4,4,4,2]) (six 7 6 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom5_4x4_4_1 (by decide) sixMotion30x53
  exact E

private theorem sixNode30x104 : Both (rowsShape [8,6,5,4,1]) (six 8 7 4 2 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x103 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x59 : Both (rowsShape (finiteSourceRows 20)) (six 9 8 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixMotion30x63 : ([5,4,3]++[3,1]).Perm [5,4,4,2,1] ∨ ConjugateTable ([5,4,3]++[3,1]) [5,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode30x105 : Both (rowsShape [5,4,4,2,1]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,2,1]) sixNode30x88 sixAtom3_1x2_2 (by decide) sixMotion30x63
  exact E

private theorem sixNode30x106 : Both (rowsShape [8,6,5,4,1]) (six 8 8 2 2 2 2) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x105 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion30x55
  exact E

private theorem sixPath30x60 : Both (rowsShape (finiteSourceRows 20)) (six 9 9 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x107 : Both (rowsShape [5,4,4,4,2]) (six 7 7 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixNode30x35 sixAtom4_4x4_4 (by decide) sixMotion30x26
  exact E

private theorem sixNode30x108 : Both (rowsShape [8,6,5,4,1]) (six 8 8 3 2 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x107 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x61 : Both (rowsShape (finiteSourceRows 20)) (six 9 9 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

private theorem sixNode30x109 : Both (rowsShape [5,4,4,4,2]) (six 8 7 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixNode30x64 sixAtom4_4x4_4 (by decide) sixMotion30x26
  exact E

private theorem sixNode30x110 : Both (rowsShape [8,6,5,4,1]) (six 9 8 2 2 2 1) := by
  have E := six_join (w:=[8,6,5,4,1]) sixNode30x109 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion30x27
  exact E

private theorem sixPath30x62 : Both (rowsShape (finiteSourceRows 20)) (six 10 9 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 20)) sixNode30x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion30x1
  exact E

theorem sixEx30_valid : ∀ x ∈ sixEx30, SixLabel.valid 20 x := by
  simp only [sixEx30,List.forall_mem_cons]
  exact ⟨sixPath30x0,
    sixPath30x1,
    sixPath30x2,
    sixPath30x3,
    sixPath30x4,
    sixPath30x5,
    sixPath30x6,
    sixPath30x7,
    sixPath30x8,
    sixPath30x9,
    sixPath30x10,
    sixPath30x11,
    sixPath30x12,
    sixPath30x13,
    sixPath30x14,
    sixPath30x15,
    sixPath30x16,
    sixPath30x17,
    sixPath30x18,
    sixPath30x19,
    sixPath30x20,
    sixPath30x21,
    sixPath30x22,
    sixPath30x23,
    sixPath30x24,
    sixPath30x25,
    sixPath30x26,
    sixPath30x27,
    sixPath30x28,
    sixPath30x29,
    sixPath30x30,
    sixPath30x31,
    sixPath30x32,
    sixPath30x33,
    sixPath30x34,
    sixPath30x35,
    sixPath30x36,
    sixPath30x37,
    sixPath30x38,
    sixPath30x39,
    sixPath30x40,
    sixPath30x41,
    sixPath30x42,
    sixPath30x43,
    sixPath30x44,
    sixPath30x45,
    sixPath30x46,
    sixPath30x47,
    sixPath30x48,
    sixPath30x49,
    sixPath30x50,
    sixPath30x51,
    sixPath30x52,
    sixPath30x53,
    sixPath30x54,
    sixPath30x55,
    sixPath30x56,
    sixPath30x57,
    sixPath30x58,
    sixPath30x59,
    sixPath30x60,
    sixPath30x61,
    sixPath30x62,by simp⟩

#print axioms sixEx30_valid
end
end KiwiLean.S0047.FiniteCore
