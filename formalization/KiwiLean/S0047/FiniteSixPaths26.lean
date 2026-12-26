import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion26
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 26. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion26x0 : ([4,2,1,1]++[3,2,1]).Perm [7,4,2,1] ∨ ConjugateTable ([4,2,1,1]++[3,2,1]) [7,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x0 : Both (rowsShape [7,4,2,1]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[7,4,2,1]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion26x0
  exact E

private theorem sixMotion26x1 : ([7,4,2,1]++[6,4,2]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,4,2,1]++[6,4,2]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x0 : Both (rowsShape (finiteSourceRows 16)) (six 5 5 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x0 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion26x1
  exact E

private theorem sixMotion26x2 : ([4,2,2,1]++[3,1,1]).Perm [7,4,2,1] ∨ ConjugateTable ([4,2,2,1]++[3,1,1]) [7,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x1 : Both (rowsShape [7,4,2,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[7,4,2,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion26x2
  exact E

private theorem sixPath26x1 : Both (rowsShape (finiteSourceRows 16)) (six 5 5 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x1 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion26x1
  exact E

private theorem sixMotion26x3 : ([4,3,1,1,1]++[2,2]).Perm [7,4,2,1] ∨ ConjugateTable ([4,3,1,1,1]++[2,2]) [7,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x2 : Both (rowsShape [7,4,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[7,4,2,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x3
  exact E

private theorem sixPath26x2 : Both (rowsShape (finiteSourceRows 16)) (six 5 5 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x2 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion26x1
  exact E

private theorem sixMotion26x4 : ([3,3,2,2,1]++[2,2]).Perm [7,6,2] ∨ ConjugateTable ([3,3,2,2,1]++[2,2]) [7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x3 : Both (rowsShape [7,6,2]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[7,6,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x4
  exact E

private theorem sixMotion26x5 : ([7,6,2]++[4,4,2,1]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,6,2]++[4,4,2,1]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x3 : Both (rowsShape (finiteSourceRows 16)) (six 5 5 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x3 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion26x5
  exact E

private theorem sixMotion26x6 : ([4,3,3,1]++[3,1,1]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,1,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x4 : Both (rowsShape [7,4,4,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion26x6
  exact E

private theorem sixMotion26x7 : ([7,4,4,1]++[6,2,2]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,4,4,1]++[6,2,2]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x4 : Both (rowsShape (finiteSourceRows 16)) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x4 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x5 : Both (rowsShape [7,4,2,1]) (six 4 2 2 2 2 2) := by
  have E := six_join (w:=[7,4,2,1]) sixAtom4_2_1_1x3_1_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion26x0
  exact E

private theorem sixPath26x5 : Both (rowsShape (finiteSourceRows 16)) (six 6 4 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x5 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion26x1
  exact E

private theorem sixMotion26x8 : ([3,3,1,1]++[3,3,1]).Perm [7,4,4] ∨ ConjugateTable ([3,3,1,1]++[3,3,1]) [7,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x6 : Both (rowsShape [7,4,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[7,4,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion26x8
  exact E

private theorem sixMotion26x9 : ([7,4,4]++[6,2,2,1]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,4,4]++[6,2,2,1]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x6 : Both (rowsShape (finiteSourceRows 16)) (six 6 5 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x6 ⟨true,sixAtom6_2_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion26x9
  exact E

private theorem sixMotion26x10 : ([4,2,2,2]++[3,2,1]).Perm [7,6,2,1] ∨ ConjugateTable ([4,2,2,2]++[3,2,1]) [7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x7 : Both (rowsShape [7,6,2,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[7,6,2,1]) sixAtom4_2_2_2x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion26x10
  exact E

private theorem sixMotion26x11 : ([7,6,2,1]++[4,4,2]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,6,2,1]++[4,4,2]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x7 : Both (rowsShape (finiteSourceRows 16)) (six 6 5 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x7 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x11
  exact E

private theorem sixMotion26x12 : ([4,3,1,1]++[3,3,1]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x8 : Both (rowsShape [7,4,4,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion26x12
  exact E

private theorem sixPath26x8 : Both (rowsShape (finiteSourceRows 16)) (six 6 5 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x8 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x13 : ([4,3,2,1]++[4,3,2]).Perm [7,6,4,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,2]) [7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x9 : Both (rowsShape [7,6,4,2]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[7,6,4,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion26x13
  exact E

private theorem sixMotion26x14 : ([7,6,4,2]++[4,2,1]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,6,4,2]++[4,2,1]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x9 : Both (rowsShape (finiteSourceRows 16)) (six 6 5 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x9 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion26x14
  exact E

private theorem sixNode26x10 : Both (rowsShape [7,4,4,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_3_1x3_2_2_2_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion26x6
  exact E

private theorem sixPath26x10 : Both (rowsShape (finiteSourceRows 16)) (six 6 5 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x10 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x11 : Both (rowsShape [7,6,2,1]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,2,1]) sixAtom4_2_2_2x3_3_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion26x10
  exact E

private theorem sixPath26x11 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x11 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x11
  exact E

private theorem sixMotion26x15 : ([3,3,1,1]++[4,3,1]).Perm [7,4,4,1] ∨ ConjugateTable ([3,3,1,1]++[4,3,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x12 : Both (rowsShape [7,4,4,1]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_1_1x2_2_1_1_1_1 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x15
  exact E

private theorem sixPath26x12 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x12 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x16 : ([4,2,2]++[4,2,2,1]).Perm [7,6,2,2] ∨ ConjugateTable ([4,2,2]++[4,2,2,1]) [7,6,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x13 : Both (rowsShape [7,6,2,2]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2x2_2_1_1_1_1 ⟨true,sixAtom4_2_2_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion26x16
  exact E

private theorem sixMotion26x17 : ([7,6,2,2]++[4,4,1]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,6,2,2]++[4,4,1]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x13 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x13 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixMotion26x18 : ([4,2,2]++[3,2,2,1]).Perm [7,6,2,1] ∨ ConjugateTable ([4,2,2]++[3,2,2,1]) [7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x14 : Both (rowsShape [7,6,2,1]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[7,6,2,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom3_2_2_1x2_2_2_1_1 (by decide) sixMotion26x18
  exact E

private theorem sixPath26x14 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x14 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x11
  exact E

private theorem sixNode26x15 : Both (rowsShape [7,4,4,1]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion26x15
  exact E

private theorem sixPath26x15 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x15 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x19 : ([4,3,1]++[2,2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,1]++[2,2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x16 : Both (rowsShape [5,4,2,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x19
  exact E

private theorem sixMotion26x20 : ([5,4,2,1]++[4,4,2]).Perm [7,6,4,4,1] ∨ ConjugateTable ([5,4,2,1]++[4,4,2]) [7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x17 : Both (rowsShape [7,6,4,4,1]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x16 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x20
  exact E

private theorem sixMotion26x21 : ([7,6,4,4,1]++[2,2]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,6,4,4,1]++[2,2]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x16 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x17 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x18 : Both (rowsShape [7,4,4,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion26x15
  exact E

private theorem sixPath26x17 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x18 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x22 : ([4,2,2,1]++[4,2,2]).Perm [7,6,2,2] ∨ ConjugateTable ([4,2,2,1]++[4,2,2]) [7,6,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x19 : Both (rowsShape [7,6,2,2]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion26x22
  exact E

private theorem sixPath26x18 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x19 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixMotion26x23 : ([4,3,2]++[2,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2]++[2,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x20 : Both (rowsShape [5,4,2,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion26x23
  exact E

private theorem sixNode26x21 : Both (rowsShape [7,6,4,4,1]) (six 5 5 5 3 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x20 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x20
  exact E

private theorem sixPath26x19 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 6 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x21 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x22 : Both (rowsShape [7,4,4,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion26x12
  exact E

private theorem sixPath26x20 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 6 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x22 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x23 : Both (rowsShape [7,6,2,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_2_2x2_2_2_2 (by decide) sixMotion26x22
  exact E

private theorem sixPath26x21 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 6 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x23 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion26x17
  exact E

private theorem sixMotion26x24 : ([4,3,2,1]++[3,3,2]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,2]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x24 : Both (rowsShape [7,6,4,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion26x24
  exact E

private theorem sixMotion26x25 : ([7,6,4,1]++[4,2,2]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,6,4,1]++[4,2,2]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x22 : Both (rowsShape (finiteSourceRows 16)) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x24 sixAtom4_2_2x2_2_2_2 (by decide) sixMotion26x25
  exact E

private theorem sixMotion26x26 : ([4,4,2,1]++[3,3,2]).Perm [7,6,4,2] ∨ ConjugateTable ([4,4,2,1]++[3,3,2]) [7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x25 : Both (rowsShape [7,6,4,2]) (six 5 3 3 3 3 2) := by
  have E := six_join (w:=[7,6,4,2]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom3_3_2x3_1_1_1_1_1 (by decide) sixMotion26x26
  exact E

private theorem sixPath26x23 : Both (rowsShape (finiteSourceRows 16)) (six 7 4 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x25 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion26x14
  exact E

private theorem sixNode26x26 : Both (rowsShape [7,6,2,1]) (six 5 3 2 2 2 2) := by
  have E := six_join (w:=[7,6,2,1]) sixAtom4_2_2_2x4_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion26x10
  exact E

private theorem sixPath26x24 : Both (rowsShape (finiteSourceRows 16)) (six 7 5 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x26 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x11
  exact E

private theorem sixMotion26x27 : ([7,4,4]++[1]).Perm [7,4,4,1] ∨ ConjugateTable ([7,4,4]++[1]) [7,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x27 : Both (rowsShape [7,4,4,1]) (six 5 3 2 2 2 2) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x6 sixAtom1x1 (by decide) sixMotion26x27
  exact E

private theorem sixPath26x25 : Both (rowsShape (finiteSourceRows 16)) (six 7 5 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x27 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x28 : ([4,2,2,2]++[4,2,1]).Perm [7,6,2,2] ∨ ConjugateTable ([4,2,2,2]++[4,2,1]) [7,6,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x28 : Both (rowsShape [7,6,2,2]) (six 5 3 3 2 2 2) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_2x3_2_2_1_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion26x28
  exact E

private theorem sixPath26x26 : Both (rowsShape (finiteSourceRows 16)) (six 7 5 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x28 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixNode26x29 : Both (rowsShape [7,6,2,1]) (six 5 3 3 2 2 1) := by
  have E := six_join (w:=[7,6,2,1]) sixAtom4_2_2_2x3_2_2_1_1_1 sixAtom3_2_1x2_1_1_1_1 (by decide) sixMotion26x10
  exact E

private theorem sixPath26x27 : Both (rowsShape (finiteSourceRows 16)) (six 7 5 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x29 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x11
  exact E

private theorem sixMotion26x29 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x30 : Both (rowsShape [4,3,3,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion26x29
  exact E

private theorem sixNode26x31 : Both (rowsShape [7,4,4,1]) (six 5 3 3 2 2 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x30 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion26x6
  exact E

private theorem sixPath26x28 : Both (rowsShape (finiteSourceRows 16)) (six 7 5 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x31 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x30 : ([4,3,2,1]++[2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2,1]++[2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x32 : Both (rowsShape [5,4,2,1]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2x2 (by decide) sixMotion26x30
  exact E

private theorem sixNode26x33 : Both (rowsShape [7,6,4,4,1]) (six 6 4 4 4 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x32 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x20
  exact E

private theorem sixPath26x29 : Both (rowsShape (finiteSourceRows 16)) (six 7 5 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x33 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixMotion26x31 : ([4,3,1,1,1]++[3,3]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,1,1,1]++[3,3]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x34 : Both (rowsShape [7,4,4,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion26x31
  exact E

private theorem sixPath26x30 : Both (rowsShape (finiteSourceRows 16)) (six 7 5 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x34 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x35 : Both (rowsShape [7,6,2,2]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_1x3_2_1_1_1_1 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x22
  exact E

private theorem sixPath26x31 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x35 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixMotion26x32 : ([4,2,2,1]++[3,2,2]).Perm [7,6,2,1] ∨ ConjugateTable ([4,2,2,1]++[3,2,2]) [7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x36 : Both (rowsShape [7,6,2,1]) (six 5 4 2 2 2 1) := by
  have E := six_join (w:=[7,6,2,1]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion26x32
  exact E

private theorem sixPath26x32 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x36 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x11
  exact E

private theorem sixNode26x37 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion26x29
  exact E

private theorem sixNode26x38 : Both (rowsShape [7,4,4,1]) (six 5 4 2 2 2 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x37 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion26x6
  exact E

private theorem sixPath26x33 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x38 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x39 : Both (rowsShape [7,6,2,2]) (six 5 4 3 2 2 1) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion26x22
  exact E

private theorem sixPath26x34 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x39 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixNode26x40 : Both (rowsShape [5,4,2,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion26x23
  exact E

private theorem sixNode26x41 : Both (rowsShape [7,6,4,4,1]) (six 6 5 4 3 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x40 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x20
  exact E

private theorem sixPath26x35 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 5 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x41 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixMotion26x33 : ([3,3,1,1,1]++[4,3]).Perm [7,4,4,1] ∨ ConjugateTable ([3,3,1,1,1]++[4,3]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x42 : Both (rowsShape [7,4,4,1]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_1_1_1x3_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion26x33
  exact E

private theorem sixPath26x36 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x42 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x34 : ([4,4,2]++[2,1]).Perm [5,4,2,2] ∨ ConjugateTable ([4,4,2]++[2,1]) [5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x43 : Both (rowsShape [5,4,2,2]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion26x34
  exact E

private theorem sixMotion26x35 : ([5,4,2,2]++[4,4,1]).Perm [7,6,4,4,1] ∨ ConjugateTable ([5,4,2,2]++[4,4,1]) [7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x44 : Both (rowsShape [7,6,4,4,1]) (six 6 5 5 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x43 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x35
  exact E

private theorem sixPath26x37 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 6 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x44 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x45 : Both (rowsShape [7,4,4,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1_1x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion26x31
  exact E

private theorem sixPath26x38 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 6 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x45 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x36 : ([5,4,1]++[4,4]).Perm [5,4,4,4,1] ∨ ConjugateTable ([5,4,1]++[4,4]) [5,4,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x46 : Both (rowsShape [5,4,4,4,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion26x36
  exact E

private theorem sixMotion26x37 : ([5,4,4,4,1]++[2,2]).Perm [7,6,4,4,1] ∨ ConjugateTable ([5,4,4,4,1]++[2,2]) [7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x47 : Both (rowsShape [7,6,4,4,1]) (six 6 5 5 4 1 1) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x46 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x37
  exact E

private theorem sixPath26x39 : Both (rowsShape (finiteSourceRows 16)) (six 7 6 6 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x47 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x48 : Both (rowsShape [7,6,4,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_2_1x3_3_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x24
  exact E

private theorem sixPath26x40 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x48 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x25
  exact E

private theorem sixNode26x49 : Both (rowsShape [7,6,2,2]) (six 5 5 2 2 2 1) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_2x3_3_1_1_1_1 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion26x28
  exact E

private theorem sixPath26x41 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x49 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixMotion26x38 : ([4,2,2]++[3,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,2,2]++[3,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x50 : Both (rowsShape [5,4,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion26x38
  exact E

private theorem sixNode26x51 : Both (rowsShape [7,6,4,4,1]) (six 6 6 3 3 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x50 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x20
  exact E

private theorem sixPath26x42 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 4 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x51 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixMotion26x39 : ([3,3,3,1]++[4,1,1]).Perm [7,4,4,1] ∨ ConjugateTable ([3,3,3,1]++[4,1,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x52 : Both (rowsShape [7,4,4,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion26x39
  exact E

private theorem sixPath26x43 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 4 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x52 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x40 : ([4,3,1]++[3,3]).Perm [5,4,4,1] ∨ ConjugateTable ([4,3,1]++[3,3]) [5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x53 : Both (rowsShape [5,4,4,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion26x40
  exact E

private theorem sixMotion26x41 : ([5,4,4,1]++[4,2,2]).Perm [7,6,4,4,1] ∨ ConjugateTable ([5,4,4,1]++[4,2,2]) [7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x54 : Both (rowsShape [7,6,4,4,1]) (six 6 6 4 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x53 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x41
  exact E

private theorem sixPath26x44 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 5 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x54 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x55 : Both (rowsShape [7,4,4,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1_1x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion26x31
  exact E

private theorem sixPath26x45 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 5 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x55 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x42 : ([4,3,1]++[4,3]).Perm [5,4,4,2] ∨ ConjugateTable ([4,3,1]++[4,3]) [5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x56 : Both (rowsShape [5,4,4,2]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion26x42
  exact E

private theorem sixMotion26x43 : ([5,4,4,2]++[4,2,1]).Perm [7,6,4,4,1] ∨ ConjugateTable ([5,4,4,2]++[4,2,1]) [7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x57 : Both (rowsShape [7,6,4,4,1]) (six 6 6 4 3 2 1) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x56 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion26x43
  exact E

private theorem sixPath26x46 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 5 4 2 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x57 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixMotion26x44 : ([4,2,2]++[4,2]).Perm [5,5,2,2] ∨ ConjugateTable ([4,2,2]++[4,2]) [5,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x58 : Both (rowsShape [5,5,2,2]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion26x44
  exact E

private theorem sixMotion26x45 : ([5,5,2,2]++[4,4,1]).Perm [7,6,4,4,2] ∨ ConjugateTable ([5,5,2,2]++[4,4,1]) [7,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x59 : Both (rowsShape [7,6,4,4,2]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x58 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x45
  exact E

private theorem sixMotion26x46 : ([7,6,4,4,2]++[2,1]).Perm (finiteSourceRows 16) ∨ ConjugateTable ([7,6,4,4,2]++[2,1]) (finiteSourceRows 16) :=
  by decide +kernel

private theorem sixPath26x47 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 6 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x59 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

private theorem sixNode26x60 : Both (rowsShape [7,6,4,4,1]) (six 6 6 5 2 2 1) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x53 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion26x41
  exact E

private theorem sixPath26x48 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 6 3 2 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x60 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixMotion26x47 : ([4,3,2]++[3,3]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x61 : Both (rowsShape [5,5,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion26x47
  exact E

private theorem sixMotion26x48 : ([5,5,4,1]++[4,2,2]).Perm [7,6,4,4,2] ∨ ConjugateTable ([5,5,4,1]++[4,2,2]) [7,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x62 : Both (rowsShape [7,6,4,4,2]) (six 6 6 6 2 2 1) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x61 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion26x48
  exact E

private theorem sixPath26x49 : Both (rowsShape (finiteSourceRows 16)) (six 7 7 7 2 2 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x62 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

private theorem sixNode26x63 : Both (rowsShape [7,6,2,2]) (six 6 3 2 2 2 2) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_1x4_1_1_1_1_1 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x22
  exact E

private theorem sixPath26x50 : Both (rowsShape (finiteSourceRows 16)) (six 8 5 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x63 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixNode26x64 : Both (rowsShape [7,6,2,1]) (six 6 3 2 2 2 1) := by
  have E := six_join (w:=[7,6,2,1]) sixAtom4_2_2_1x4_1_1_1_1_1 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion26x32
  exact E

private theorem sixPath26x51 : Both (rowsShape (finiteSourceRows 16)) (six 8 5 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x64 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x11
  exact E

private theorem sixNode26x65 : Both (rowsShape [4,3,3,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion26x29
  exact E

private theorem sixNode26x66 : Both (rowsShape [7,4,4,1]) (six 6 3 2 2 2 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x65 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion26x6
  exact E

private theorem sixPath26x52 : Both (rowsShape (finiteSourceRows 16)) (six 8 5 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x66 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x67 : Both (rowsShape [7,6,2,2]) (six 6 3 3 2 2 1) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_1x4_1_1_1_1_1 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion26x22
  exact E

private theorem sixPath26x53 : Both (rowsShape (finiteSourceRows 16)) (six 8 5 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x67 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixMotion26x49 : ([4,4,2]++[2]).Perm [4,4,2,2] ∨ ConjugateTable ([4,4,2]++[2]) [4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x68 : Both (rowsShape [4,4,2,2]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,2,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion26x49
  exact E

private theorem sixMotion26x50 : ([4,4,2,2]++[5,4,1]).Perm [7,6,4,4,1] ∨ ConjugateTable ([4,4,2,2]++[5,4,1]) [7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x69 : Both (rowsShape [7,6,4,4,1]) (six 7 4 4 3 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x68 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion26x50
  exact E

private theorem sixPath26x54 : Both (rowsShape (finiteSourceRows 16)) (six 8 5 5 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x69 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x70 : Both (rowsShape [7,4,4,1]) (six 6 3 3 2 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1x4_1_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion26x12
  exact E

private theorem sixPath26x55 : Both (rowsShape (finiteSourceRows 16)) (six 8 5 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x70 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x51 : ([4,3,3]++[2]).Perm [4,3,3,2] ∨ ConjugateTable ([4,3,3]++[2]) [4,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x71 : Both (rowsShape [4,3,3,2]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion26x51
  exact E

private theorem sixMotion26x52 : ([4,3,3,2]++[3,2,1]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,3,2]++[3,2,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x72 : Both (rowsShape [7,6,4,1]) (six 6 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,4,1]) sixNode26x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion26x52
  exact E

private theorem sixPath26x56 : Both (rowsShape (finiteSourceRows 16)) (six 8 6 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x72 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x25
  exact E

private theorem sixNode26x73 : Both (rowsShape [7,6,2,2]) (six 6 4 2 2 2 1) := by
  have E := six_join (w:=[7,6,2,2]) sixAtom4_2_2_2x4_2_1_1_1_1 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion26x28
  exact E

private theorem sixPath26x57 : Both (rowsShape (finiteSourceRows 16)) (six 8 6 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x73 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x17
  exact E

private theorem sixMotion26x53 : ([3,3,2]++[2,1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2]++[2,1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x74 : Both (rowsShape [5,4,2]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion26x53
  exact E

private theorem sixMotion26x54 : ([5,4,2]++[1]).Perm [5,4,2,1] ∨ ConjugateTable ([5,4,2]++[1]) [5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x75 : Both (rowsShape [5,4,2,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixNode26x74 sixAtom1x1 (by decide) sixMotion26x54
  exact E

private theorem sixNode26x76 : Both (rowsShape [7,6,4,4,1]) (six 7 5 3 3 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x75 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion26x20
  exact E

private theorem sixPath26x58 : Both (rowsShape (finiteSourceRows 16)) (six 8 6 4 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x76 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x77 : Both (rowsShape [7,4,4,1]) (six 6 4 2 2 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion26x39
  exact E

private theorem sixPath26x59 : Both (rowsShape (finiteSourceRows 16)) (six 8 6 4 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x77 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x78 : Both (rowsShape [5,4,2,2]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,2,2]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion26x34
  exact E

private theorem sixNode26x79 : Both (rowsShape [7,6,4,4,1]) (six 7 5 4 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x78 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x35
  exact E

private theorem sixPath26x60 : Both (rowsShape (finiteSourceRows 16)) (six 8 6 5 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x79 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x80 : Both (rowsShape [7,4,4,1]) (six 6 4 3 1 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1_1x4_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion26x31
  exact E

private theorem sixPath26x61 : Both (rowsShape (finiteSourceRows 16)) (six 8 6 5 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x80 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x55 : ([4,3,3]++[3,1]).Perm [5,4,4,1] ∨ ConjugateTable ([4,3,3]++[3,1]) [5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x81 : Both (rowsShape [5,4,4,1]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion26x55
  exact E

private theorem sixMotion26x56 : ([5,4,4,1]++[5,2,2]).Perm [7,6,4,4,2] ∨ ConjugateTable ([5,4,4,1]++[5,2,2]) [7,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x82 : Both (rowsShape [7,6,4,4,2]) (six 7 5 5 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x81 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion26x56
  exact E

private theorem sixPath26x62 : Both (rowsShape (finiteSourceRows 16)) (six 8 6 6 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x82 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

private theorem sixMotion26x57 : ([4,3,3,1]++[3,2,2]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,2]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x83 : Both (rowsShape [7,6,4,1]) (six 6 5 2 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode26x37 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion26x57
  exact E

private theorem sixPath26x63 : Both (rowsShape (finiteSourceRows 16)) (six 8 7 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x83 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x25
  exact E

private theorem sixMotion26x58 : ([4,2,2]++[4,1]).Perm [5,4,2,2] ∨ ConjugateTable ([4,2,2]++[4,1]) [5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x84 : Both (rowsShape [5,4,2,2]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_1x3_2 (by decide) sixMotion26x58
  exact E

private theorem sixNode26x85 : Both (rowsShape [7,6,4,4,1]) (six 7 6 3 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x84 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x35
  exact E

private theorem sixPath26x64 : Both (rowsShape (finiteSourceRows 16)) (six 8 7 4 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x85 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x86 : Both (rowsShape [7,4,4,1]) (six 6 5 2 1 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x37 sixAtom3_1_1x2_2_1 (by decide) sixMotion26x6
  exact E

private theorem sixPath26x65 : Both (rowsShape (finiteSourceRows 16)) (six 8 7 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x86 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixMotion26x59 : ([4,4,2]++[2,2]).Perm [5,5,2,2] ∨ ConjugateTable ([4,4,2]++[2,2]) [5,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x87 : Both (rowsShape [5,5,2,2]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[5,5,2,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion26x59
  exact E

private theorem sixNode26x88 : Both (rowsShape [7,6,4,4,2]) (six 7 6 4 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x87 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x45
  exact E

private theorem sixPath26x66 : Both (rowsShape (finiteSourceRows 16)) (six 8 7 5 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x88 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

private theorem sixNode26x89 : Both (rowsShape [5,4,4,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion26x55
  exact E

private theorem sixNode26x90 : Both (rowsShape [7,6,4,4,1]) (six 7 7 2 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x89 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x41
  exact E

private theorem sixPath26x67 : Both (rowsShape (finiteSourceRows 16)) (six 8 8 3 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x90 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixMotion26x60 : ([4,3,1]++[3,1]).Perm [4,3,3,1,1] ∨ ConjugateTable ([4,3,1]++[3,1]) [4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x91 : Both (rowsShape [4,3,3,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion26x60
  exact E

private theorem sixMotion26x61 : ([4,3,3,1,1]++[3,1]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,3,1,1]++[3,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x92 : Both (rowsShape [7,4,4,1]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x91 sixAtom3_1x2_2 (by decide) sixMotion26x61
  exact E

private theorem sixPath26x68 : Both (rowsShape (finiteSourceRows 16)) (six 8 8 3 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x92 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x93 : Both (rowsShape [7,6,4,4,2]) (six 7 7 3 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x89 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion26x56
  exact E

private theorem sixPath26x69 : Both (rowsShape (finiteSourceRows 16)) (six 8 8 4 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x93 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

private theorem sixNode26x94 : Both (rowsShape [7,6,4,4,1]) (six 7 7 3 2 2 1) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x89 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion26x41
  exact E

private theorem sixPath26x70 : Both (rowsShape (finiteSourceRows 16)) (six 8 8 4 3 2 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x94 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x95 : Both (rowsShape [5,4,4,2]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x3_3_1 (by decide) sixMotion26x42
  exact E

private theorem sixMotion26x62 : ([5,4,4,2]++[5,2,1]).Perm [7,6,4,4,2] ∨ ConjugateTable ([5,4,4,2]++[5,2,1]) [7,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x96 : Both (rowsShape [7,6,4,4,2]) (six 7 7 4 2 2 1) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x95 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion26x62
  exact E

private theorem sixPath26x71 : Both (rowsShape (finiteSourceRows 16)) (six 8 8 5 2 2 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x96 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

private theorem sixMotion26x63 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x97 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion26x63
  exact E

private theorem sixMotion26x64 : ([3,3,3,2]++[4,2,1]).Perm [7,6,4,1] ∨ ConjugateTable ([3,3,3,2]++[4,2,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode26x98 : Both (rowsShape [7,6,4,1]) (six 7 4 2 2 2 1) := by
  have E := six_join (w:=[7,6,4,1]) sixNode26x97 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion26x64
  exact E

private theorem sixPath26x72 : Both (rowsShape (finiteSourceRows 16)) (six 9 6 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x98 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x25
  exact E

private theorem sixNode26x99 : Both (rowsShape [5,4,2,2]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,2,2]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion26x34
  exact E

private theorem sixNode26x100 : Both (rowsShape [7,6,4,4,1]) (six 8 5 3 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x99 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x35
  exact E

private theorem sixPath26x73 : Both (rowsShape (finiteSourceRows 16)) (six 9 6 4 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x100 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixNode26x101 : Both (rowsShape [7,4,4,1]) (six 7 4 2 1 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x65 sixAtom3_1_1x2_2_1 (by decide) sixMotion26x6
  exact E

private theorem sixPath26x74 : Both (rowsShape (finiteSourceRows 16)) (six 9 6 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x101 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x102 : Both (rowsShape [5,5,2,2]) (six 6 3 2 1 1 1) := by
  have E := six_join (w:=[5,5,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_2x4_1_1 (by decide) sixMotion26x44
  exact E

private theorem sixNode26x103 : Both (rowsShape [7,6,4,4,2]) (six 8 5 4 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x102 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x45
  exact E

private theorem sixPath26x75 : Both (rowsShape (finiteSourceRows 16)) (six 9 6 5 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x103 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

private theorem sixNode26x104 : Both (rowsShape [5,4,4,1]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion26x55
  exact E

private theorem sixNode26x105 : Both (rowsShape [7,6,4,4,1]) (six 8 6 2 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode26x104 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion26x41
  exact E

private theorem sixPath26x76 : Both (rowsShape (finiteSourceRows 16)) (six 9 7 3 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x105 sixAtom2_2x1_1_1_1 (by decide) sixMotion26x21
  exact E

private theorem sixMotion26x65 : ([4,3,3,1]++[1]).Perm [4,3,3,1,1] ∨ ConjugateTable ([4,3,3,1]++[1]) [4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode26x106 : Both (rowsShape [4,3,3,1,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixNode26x37 sixAtom1x1 (by decide) sixMotion26x65
  exact E

private theorem sixNode26x107 : Both (rowsShape [7,4,4,1]) (six 7 5 1 1 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode26x106 sixAtom3_1x2_2 (by decide) sixMotion26x61
  exact E

private theorem sixPath26x77 : Both (rowsShape (finiteSourceRows 16)) (six 9 7 3 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x107 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion26x7
  exact E

private theorem sixNode26x108 : Both (rowsShape [5,5,2,2]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[5,5,2,2]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion26x59
  exact E

private theorem sixNode26x109 : Both (rowsShape [7,6,4,4,2]) (six 8 6 3 2 2 2) := by
  have E := six_join (w:=[7,6,4,4,2]) sixNode26x108 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion26x45
  exact E

private theorem sixPath26x78 : Both (rowsShape (finiteSourceRows 16)) (six 9 7 4 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 16)) sixNode26x109 sixAtom2_1x1_1_1 (by decide) sixMotion26x46
  exact E

theorem sixEx26_valid : ∀ x ∈ sixEx26, SixLabel.valid 16 x := by
  simp only [sixEx26,List.forall_mem_cons]
  exact ⟨sixPath26x0,
    sixPath26x1,
    sixPath26x2,
    sixPath26x3,
    sixPath26x4,
    sixPath26x5,
    sixPath26x6,
    sixPath26x7,
    sixPath26x8,
    sixPath26x9,
    sixPath26x10,
    sixPath26x11,
    sixPath26x12,
    sixPath26x13,
    sixPath26x14,
    sixPath26x15,
    sixPath26x16,
    sixPath26x17,
    sixPath26x18,
    sixPath26x19,
    sixPath26x20,
    sixPath26x21,
    sixPath26x22,
    sixPath26x23,
    sixPath26x24,
    sixPath26x25,
    sixPath26x26,
    sixPath26x27,
    sixPath26x28,
    sixPath26x29,
    sixPath26x30,
    sixPath26x31,
    sixPath26x32,
    sixPath26x33,
    sixPath26x34,
    sixPath26x35,
    sixPath26x36,
    sixPath26x37,
    sixPath26x38,
    sixPath26x39,
    sixPath26x40,
    sixPath26x41,
    sixPath26x42,
    sixPath26x43,
    sixPath26x44,
    sixPath26x45,
    sixPath26x46,
    sixPath26x47,
    sixPath26x48,
    sixPath26x49,
    sixPath26x50,
    sixPath26x51,
    sixPath26x52,
    sixPath26x53,
    sixPath26x54,
    sixPath26x55,
    sixPath26x56,
    sixPath26x57,
    sixPath26x58,
    sixPath26x59,
    sixPath26x60,
    sixPath26x61,
    sixPath26x62,
    sixPath26x63,
    sixPath26x64,
    sixPath26x65,
    sixPath26x66,
    sixPath26x67,
    sixPath26x68,
    sixPath26x69,
    sixPath26x70,
    sixPath26x71,
    sixPath26x72,
    sixPath26x73,
    sixPath26x74,
    sixPath26x75,
    sixPath26x76,
    sixPath26x77,
    sixPath26x78,by simp⟩

#print axioms sixEx26_valid
end
end KiwiLean.S0047.FiniteCore
