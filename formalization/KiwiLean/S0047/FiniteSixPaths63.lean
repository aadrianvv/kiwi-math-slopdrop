import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion62
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 63. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion63x0 : ([3,3,2,1]++[3,2,1]).Perm [7,5,3] ∨ ConjugateTable ([3,3,2,1]++[3,2,1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x0 : Both (rowsShape [7,5,3]) (six 3 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x0
  exact E

private theorem sixMotion63x1 : ([7,5,3]++[5,5,2]).Perm [6,6,5,4,4,1,1] ∨ ConjugateTable ([7,5,3]++[5,5,2]) [6,6,5,4,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x1 : Both (rowsShape [6,6,5,4,4,1,1]) (six 5 5 5 4 4 4) := by
  have E := six_join (w:=[6,6,5,4,4,1,1]) sixNode63x0 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x1
  exact E

private theorem sixMotion63x2 : ([6,6,5,4,4,1,1]++[5,5,2]).Perm [10,8,7,7,5,2] ∨ ConjugateTable ([6,6,5,4,4,1,1]++[5,5,2]) [10,8,7,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x2 : Both (rowsShape [10,8,7,7,5,2]) (six 7 7 7 6 6 6) := by
  have E := six_join (w:=[10,8,7,7,5,2]) sixNode63x1 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x2
  exact E

private theorem sixMotion63x3 : ([10,8,7,7,5,2]++[6,4,1,1]).Perm [10,8,7,7,6,5,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,5,2]++[6,4,1,1]) [10,8,7,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x3 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 9 9 9 8 8 8) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x2 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion63x3
  exact E

private theorem sixMotion63x4 : ([10,8,7,7,6,5,4,2,1,1]++[3,2,1]).Perm [13,10,8,7,6,5,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,5,4,2,1,1]++[3,2,1]) [13,10,8,7,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x4 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 10 10 10 9 9 9) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixMotion63x5 : ([13,10,8,7,6,5,4,2,1,1]++[3,2,1]).Perm (finiteSourceRows 53) ∨ ConjugateTable ([13,10,8,7,6,5,4,2,1,1]++[3,2,1]) (finiteSourceRows 53) :=
  by decide +kernel

private theorem sixPath63x0 : Both (rowsShape (finiteSourceRows 53)) (six 11 11 11 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x6 : ([4,3,3,1]++[3,2,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x5 : Both (rowsShape [7,5,4,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x6
  exact E

private theorem sixMotion63x7 : ([7,5,4,1]++[5,4,1]).Perm [7,5,5,4,4,1,1] ∨ ConjugateTable ([7,5,4,1]++[5,4,1]) [7,5,5,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x6 : Both (rowsShape [7,5,5,4,4,1,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[7,5,5,4,4,1,1]) sixNode63x5 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x7
  exact E

private theorem sixMotion63x8 : ([7,5,5,4,4,1,1]++[5,5,2]).Perm [10,8,7,7,5,1,1] ∨ ConjugateTable ([7,5,5,4,4,1,1]++[5,5,2]) [10,8,7,7,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x7 : Both (rowsShape [10,8,7,7,5,1,1]) (six 7 7 7 7 6 5) := by
  have E := six_join (w:=[10,8,7,7,5,1,1]) sixNode63x6 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x8
  exact E

private theorem sixMotion63x9 : ([10,8,7,7,5,1,1]++[6,4,2]).Perm [10,8,7,7,6,5,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,5,1,1]++[6,4,2]) [10,8,7,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x8 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 9 9 9 9 8 7) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x7 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion63x9
  exact E

private theorem sixNode63x9 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 10 10 10 10 9 8) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixPath63x1 : Both (rowsShape (finiteSourceRows 53)) (six 11 11 11 11 10 9) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixNode63x10 : Both (rowsShape [7,5,5,4,4,1,1]) (six 5 5 5 5 5 2) := by
  have E := six_join (w:=[7,5,5,4,4,1,1]) sixNode63x5 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x7
  exact E

private theorem sixNode63x11 : Both (rowsShape [10,8,7,7,5,1,1]) (six 7 7 7 7 7 4) := by
  have E := six_join (w:=[10,8,7,7,5,1,1]) sixNode63x10 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x8
  exact E

private theorem sixNode63x12 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 9 9 9 9 9 6) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x11 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion63x9
  exact E

private theorem sixNode63x13 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 10 10 10 10 10 7) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixPath63x2 : Both (rowsShape (finiteSourceRows 53)) (six 11 11 11 11 11 8) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x10 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x14 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion63x10
  exact E

private theorem sixMotion63x11 : ([6,5,4]++[5,5,1,1]).Perm [6,5,5,5,4,1,1] ∨ ConjugateTable ([6,5,4]++[5,5,1,1]) [6,5,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x15 : Both (rowsShape [6,5,5,5,4,1,1]) (six 6 5 4 4 4 4) := by
  have E := six_join (w:=[6,5,5,5,4,1,1]) sixNode63x14 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion63x11
  exact E

private theorem sixMotion63x12 : ([6,5,5,5,4,1,1]++[5,5,2]).Perm [10,8,7,7,6,1] ∨ ConjugateTable ([6,5,5,5,4,1,1]++[5,5,2]) [10,8,7,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x16 : Both (rowsShape [10,8,7,7,6,1]) (six 8 7 6 6 6 6) := by
  have E := six_join (w:=[10,8,7,7,6,1]) sixNode63x15 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x12
  exact E

private theorem sixMotion63x13 : ([10,8,7,7,6,1]++[5,4,2,1]).Perm [10,8,7,7,6,5,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,1]++[5,4,2,1]) [10,8,7,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x17 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 10 9 8 8 8 8) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x16 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion63x13
  exact E

private theorem sixNode63x18 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 10 9 9 9 9) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixPath63x3 : Both (rowsShape (finiteSourceRows 53)) (six 12 11 10 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x14 : ([3,3,3,1,1]++[2,2]).Perm [7,5,3] ∨ ConjugateTable ([3,3,3,1,1]++[2,2]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x19 : Both (rowsShape [7,5,3]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_3_1_1x3_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion63x14
  exact E

private theorem sixNode63x20 : Both (rowsShape [6,6,5,4,4,1,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[6,6,5,4,4,1,1]) sixNode63x19 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x1
  exact E

private theorem sixNode63x21 : Both (rowsShape [10,8,7,7,5,2]) (six 8 7 7 7 5 5) := by
  have E := six_join (w:=[10,8,7,7,5,2]) sixNode63x20 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x2
  exact E

private theorem sixNode63x22 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 10 9 9 9 7 7) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x21 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion63x3
  exact E

private theorem sixNode63x23 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 10 10 10 8 8) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixPath63x4 : Both (rowsShape (finiteSourceRows 53)) (six 12 11 11 11 9 9) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x15 : ([3,3,3,2]++[3,1,1]).Perm [7,5,4] ∨ ConjugateTable ([3,3,3,2]++[3,1,1]) [7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x24 : Both (rowsShape [7,5,4]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[7,5,4]) sixAtom3_3_3_2x3_2_2_2_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x15
  exact E

private theorem sixMotion63x16 : ([7,5,4]++[5,5,2]).Perm [6,6,5,5,4,1,1] ∨ ConjugateTable ([7,5,4]++[5,5,2]) [6,6,5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x25 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 5 5 5 4 3) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode63x24 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x16
  exact E

private theorem sixMotion63x17 : ([6,6,5,5,4,1,1]++[5,4,2]).Perm [10,8,7,7,5,2] ∨ ConjugateTable ([6,6,5,5,4,1,1]++[5,4,2]) [10,8,7,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x26 : Both (rowsShape [10,8,7,7,5,2]) (six 8 7 7 7 6 4) := by
  have E := six_join (w:=[10,8,7,7,5,2]) sixNode63x25 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x17
  exact E

private theorem sixNode63x27 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 10 9 9 9 8 6) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x26 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion63x3
  exact E

private theorem sixNode63x28 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 10 10 10 9 7) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixPath63x5 : Both (rowsShape (finiteSourceRows 53)) (six 12 11 11 11 10 8) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x18 : ([4,3,3,2]++[3,1,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,3,2]++[3,1,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x29 : Both (rowsShape [7,5,4,1]) (six 4 3 3 3 3 1) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_2x3_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x18
  exact E

private theorem sixNode63x30 : Both (rowsShape [7,5,5,4,4,1,1]) (six 6 5 5 5 5 1) := by
  have E := six_join (w:=[7,5,5,4,4,1,1]) sixNode63x29 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x7
  exact E

private theorem sixNode63x31 : Both (rowsShape [10,8,7,7,5,1,1]) (six 8 7 7 7 7 3) := by
  have E := six_join (w:=[10,8,7,7,5,1,1]) sixNode63x30 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x8
  exact E

private theorem sixNode63x32 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 10 9 9 9 9 5) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x31 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion63x9
  exact E

private theorem sixNode63x33 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 10 10 10 10 6) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixPath63x6 : Both (rowsShape (finiteSourceRows 53)) (six 12 11 11 11 11 7) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x19 : ([3,3,3,3]++[3,1,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,3]++[3,1,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x34 : Both (rowsShape [7,5,5]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x19
  exact E

private theorem sixMotion63x20 : ([7,5,5]++[5,4,1]).Perm [6,5,5,5,4,1,1] ∨ ConjugateTable ([7,5,5]++[5,4,1]) [6,5,5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x35 : Both (rowsShape [6,5,5,5,4,1,1]) (six 6 6 5 5 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,1,1]) sixNode63x34 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x20
  exact E

private theorem sixNode63x36 : Both (rowsShape [10,8,7,7,6,1]) (six 8 8 7 7 5 4) := by
  have E := six_join (w:=[10,8,7,7,6,1]) sixNode63x35 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion63x12
  exact E

private theorem sixNode63x37 : Both (rowsShape [10,8,7,7,6,5,4,2,1,1]) (six 10 10 9 9 7 6) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,1,1]) sixNode63x36 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion63x13
  exact E

private theorem sixNode63x38 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 10 10 8 7) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x4
  exact E

private theorem sixPath63x7 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 11 11 9 8) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x21 : ([3,2,2,1]++[3,2,1]).Perm [7,5,2] ∨ ConjugateTable ([3,2,2,1]++[3,2,1]) [7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x39 : Both (rowsShape [7,5,2]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[7,5,2]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x21
  exact E

private theorem sixMotion63x22 : ([7,5,2]++[5,4,1]).Perm [7,5,5,4,2,1] ∨ ConjugateTable ([7,5,2]++[5,4,1]) [7,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x40 : Both (rowsShape [7,5,5,4,2,1]) (six 5 5 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,4,2,1]) sixNode63x39 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x22
  exact E

private theorem sixMotion63x23 : ([7,5,5,4,2,1]++[5,4,2]).Perm [9,8,6,6,4,1,1] ∨ ConjugateTable ([7,5,5,4,2,1]++[5,4,2]) [9,8,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x41 : Both (rowsShape [9,8,6,6,4,1,1]) (six 7 7 6 6 5 4) := by
  have E := six_join (w:=[9,8,6,6,4,1,1]) sixNode63x40 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x23
  exact E

private theorem sixMotion63x24 : ([9,8,6,6,4,1,1]++[5,4,2]).Perm [10,8,7,7,5,4,2,2,1] ∨ ConjugateTable ([9,8,6,6,4,1,1]++[5,4,2]) [10,8,7,7,5,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x42 : Both (rowsShape [10,8,7,7,5,4,2,2,1]) (six 9 9 8 8 7 5) := by
  have E := six_join (w:=[10,8,7,7,5,4,2,2,1]) sixNode63x41 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x24
  exact E

private theorem sixMotion63x25 : ([10,8,7,7,5,4,2,2,1]++[6,3,1,1]).Perm [13,10,8,7,6,5,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,5,4,2,2,1]++[6,3,1,1]) [13,10,8,7,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x43 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 10 10 9 6) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x42 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x25
  exact E

private theorem sixPath63x8 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 11 11 10 7) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x26 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x44 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x26
  exact E

private theorem sixMotion63x27 : ([6,4,3]++[5,4,1,1]).Perm [7,5,5,4,2,1] ∨ ConjugateTable ([6,4,3]++[5,4,1,1]) [7,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x45 : Both (rowsShape [7,5,5,4,2,1]) (six 5 5 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,4,2,1]) sixNode63x44 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x27
  exact E

private theorem sixNode63x46 : Both (rowsShape [9,8,6,6,4,1,1]) (six 7 7 6 6 6 3) := by
  have E := six_join (w:=[9,8,6,6,4,1,1]) sixNode63x45 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x23
  exact E

private theorem sixNode63x47 : Both (rowsShape [10,8,7,7,5,4,2,2,1]) (six 9 9 8 8 8 4) := by
  have E := six_join (w:=[10,8,7,7,5,4,2,2,1]) sixNode63x46 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x24
  exact E

private theorem sixNode63x48 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 10 10 10 5) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x47 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x25
  exact E

private theorem sixPath63x9 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 11 11 11 6) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x28 : ([4,3,2,1]++[3,2,1]).Perm [7,5,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2,1]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x49 : Both (rowsShape [7,5,3,1]) (six 3 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x28
  exact E

private theorem sixMotion63x29 : ([7,5,3,1]++[4,4,2]).Perm [7,6,5,4,2,1,1] ∨ ConjugateTable ([7,5,3,1]++[4,4,2]) [7,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x50 : Both (rowsShape [7,6,5,4,2,1,1]) (six 5 5 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,4,2,1,1]) sixNode63x49 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion63x29
  exact E

private theorem sixMotion63x30 : ([7,6,5,4,2,1,1]++[5,4,1]).Perm [10,7,6,6,4,2,1] ∨ ConjugateTable ([7,6,5,4,2,1,1]++[5,4,1]) [10,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x51 : Both (rowsShape [10,7,6,6,4,2,1]) (six 7 7 7 7 4 4) := by
  have E := six_join (w:=[10,7,6,6,4,2,1]) sixNode63x50 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x30
  exact E

private theorem sixMotion63x31 : ([10,7,6,6,4,2,1]++[5,4,1]).Perm [10,8,7,7,5,4,2,1,1,1] ∨ ConjugateTable ([10,7,6,6,4,2,1]++[5,4,1]) [10,8,7,7,5,4,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x52 : Both (rowsShape [10,8,7,7,5,4,2,1,1,1]) (six 9 9 9 9 5 5) := by
  have E := six_join (w:=[10,8,7,7,5,4,2,1,1,1]) sixNode63x51 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x31
  exact E

private theorem sixMotion63x32 : ([10,8,7,7,5,4,2,1,1,1]++[6,3,2]).Perm [13,10,8,7,6,5,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,5,4,2,1,1,1]++[6,3,2]) [13,10,8,7,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x53 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 11 11 7 6) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x52 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion63x32
  exact E

private theorem sixPath63x10 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 12 12 8 7) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x33 : ([7,5,4,1]++[5,4,1]).Perm [7,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,4,1]++[5,4,1]) [7,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x54 : Both (rowsShape [7,5,5,5,3,1,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode63x5 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x33
  exact E

private theorem sixMotion63x34 : ([7,5,5,5,3,1,1]++[5,2,1]).Perm [7,5,5,5,5,3,2,1,1,1] ∨ ConjugateTable ([7,5,5,5,3,1,1]++[5,2,1]) [7,5,5,5,5,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x55 : Both (rowsShape [7,5,5,5,5,3,2,1,1,1]) (six 7 7 7 7 4 3) := by
  have E := six_join (w:=[7,5,5,5,5,3,2,1,1,1]) sixNode63x54 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion63x34
  exact E

private theorem sixMotion63x35 : ([7,5,5,5,5,3,2,1,1,1]++[5,4,2]).Perm [13,10,8,7,6,1,1] ∨ ConjugateTable ([7,5,5,5,5,3,2,1,1,1]++[5,4,2]) [13,10,8,7,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x56 : Both (rowsShape [13,10,8,7,6,1,1]) (six 9 9 9 9 6 4) := by
  have E := six_join (w:=[13,10,8,7,6,1,1]) sixNode63x55 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x35
  exact E

private theorem sixMotion63x36 : ([13,10,8,7,6,1,1]++[5,4,2]).Perm [13,10,8,7,6,5,4,2,1,1] ∨ ConjugateTable ([13,10,8,7,6,1,1]++[5,4,2]) [13,10,8,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x57 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 11 11 8 5) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x56 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion63x36
  exact E

private theorem sixPath63x11 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 12 12 9 6) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x37 : ([4,4,2,1]++[4,4,3]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,2,1]++[4,4,3]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x58 : Both (rowsShape [7,6,5,4]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion63x37
  exact E

private theorem sixMotion63x38 : ([7,6,5,4]++[5,4,1]).Perm [7,6,6,6,4,2,1] ∨ ConjugateTable ([7,6,5,4]++[5,4,1]) [7,6,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x59 : Both (rowsShape [7,6,6,6,4,2,1]) (six 6 6 6 6 5 3) := by
  have E := six_join (w:=[7,6,6,6,4,2,1]) sixNode63x58 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x38
  exact E

private theorem sixMotion63x39 : ([7,6,6,6,4,2,1]++[5,4,1]).Perm [10,8,7,7,5,4,1] ∨ ConjugateTable ([7,6,6,6,4,2,1]++[5,4,1]) [10,8,7,7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x60 : Both (rowsShape [10,8,7,7,5,4,1]) (six 8 8 8 8 6 4) := by
  have E := six_join (w:=[10,8,7,7,5,4,1]) sixNode63x59 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x39
  exact E

private theorem sixMotion63x40 : ([10,8,7,7,5,4,1]++[6,2,2]).Perm [10,8,7,7,6,5,4,2,2,1] ∨ ConjugateTable ([10,8,7,7,5,4,1]++[6,2,2]) [10,8,7,7,6,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x61 : Both (rowsShape [10,8,7,7,6,5,4,2,2,1]) (six 10 10 10 10 8 4) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,2,1]) sixNode63x60 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion63x40
  exact E

private theorem sixMotion63x41 : ([10,8,7,7,6,5,4,2,2,1]++[3,1,1]).Perm [13,10,8,7,6,5,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,5,4,2,2,1]++[3,1,1]) [13,10,8,7,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x62 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 11 11 9 4) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x61 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x41
  exact E

private theorem sixPath63x12 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 12 12 10 5) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixNode63x63 : Both (rowsShape [10,8,7,7,5,4,1]) (six 8 8 8 8 7 3) := by
  have E := six_join (w:=[10,8,7,7,5,4,1]) sixNode63x59 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x39
  exact E

private theorem sixNode63x64 : Both (rowsShape [10,8,7,7,6,5,4,2,2,1]) (six 10 10 10 10 9 3) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,2,1]) sixNode63x63 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion63x40
  exact E

private theorem sixNode63x65 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 11 11 10 3) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x64 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x41
  exact E

private theorem sixPath63x13 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 12 12 11 4) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixNode63x66 : Both (rowsShape [7,6,6,6,4,2,1]) (six 6 6 6 6 6 2) := by
  have E := six_join (w:=[7,6,6,6,4,2,1]) sixNode63x58 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x38
  exact E

private theorem sixNode63x67 : Both (rowsShape [10,8,7,7,5,4,1]) (six 8 8 8 8 8 2) := by
  have E := six_join (w:=[10,8,7,7,5,4,1]) sixNode63x66 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x39
  exact E

private theorem sixNode63x68 : Both (rowsShape [10,8,7,7,6,5,4,2,2,1]) (six 10 10 10 10 10 2) := by
  have E := six_join (w:=[10,8,7,7,6,5,4,2,2,1]) sixNode63x67 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion63x40
  exact E

private theorem sixNode63x69 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 11 11 11 11 11 2) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x68 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x41
  exact E

private theorem sixPath63x14 : Both (rowsShape (finiteSourceRows 53)) (six 12 12 12 12 12 3) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x69 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x42 : ([4,3,2,1]++[3,3,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x70 : Both (rowsShape [7,5,4,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion63x42
  exact E

private theorem sixMotion63x43 : ([7,5,4,1]++[4,4,2]).Perm [7,6,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,2]) [7,6,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x71 : Both (rowsShape [7,6,5,5,2,1,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode63x70 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion63x43
  exact E

private theorem sixMotion63x44 : ([7,6,5,5,2,1,1]++[5,3,2]).Perm [7,6,5,5,5,3,2,2,1,1] ∨ ConjugateTable ([7,6,5,5,2,1,1]++[5,3,2]) [7,6,5,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x72 : Both (rowsShape [7,6,5,5,5,3,2,2,1,1]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,3,2,2,1,1]) sixNode63x71 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion63x44
  exact E

private theorem sixMotion63x45 : ([7,6,5,5,5,3,2,2,1,1]++[5,4,1]).Perm [13,10,8,7,6,2,1] ∨ ConjugateTable ([7,6,5,5,5,3,2,2,1,1]++[5,4,1]) [13,10,8,7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x73 : Both (rowsShape [13,10,8,7,6,2,1]) (six 10 9 9 9 5 5) := by
  have E := six_join (w:=[13,10,8,7,6,2,1]) sixNode63x72 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x45
  exact E

private theorem sixMotion63x46 : ([13,10,8,7,6,2,1]++[5,4,1]).Perm [13,10,8,7,6,5,4,2,1,1] ∨ ConjugateTable ([13,10,8,7,6,2,1]++[5,4,1]) [13,10,8,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x74 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 12 11 11 11 6 6) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x73 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x46
  exact E

private theorem sixPath63x15 : Both (rowsShape (finiteSourceRows 53)) (six 13 12 12 12 7 7) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x47 : ([4,3,1]++[4,4,2]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,1]++[4,4,2]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x75 : Both (rowsShape [4,4,4,3,2,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion63x47
  exact E

private theorem sixMotion63x48 : ([4,4,4,3,2,1]++[4,4,2]).Perm [4,4,4,4,4,3,2,2,1] ∨ ConjugateTable ([4,4,4,3,2,1]++[4,4,2]) [4,4,4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x76 : Both (rowsShape [4,4,4,4,4,3,2,2,1]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[4,4,4,4,4,3,2,2,1]) sixNode63x75 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion63x48
  exact E

private theorem sixMotion63x49 : ([4,4,4,4,4,3,2,2,1]++[4,4,1,1]).Perm [13,10,8,7] ∨ ConjugateTable ([4,4,4,4,4,3,2,2,1]++[4,4,1,1]) [13,10,8,7] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x77 : Both (rowsShape [13,10,8,7]) (six 8 8 7 7 7 1) := by
  have E := six_join (w:=[13,10,8,7]) sixNode63x76 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion63x49
  exact E

private theorem sixMotion63x50 : ([13,10,8,7]++[6,2,2]).Perm [13,10,8,7,6,2,2] ∨ ConjugateTable ([13,10,8,7]++[6,2,2]) [13,10,8,7,6,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x78 : Both (rowsShape [13,10,8,7,6,2,2]) (six 10 10 9 9 9 1) := by
  have E := six_join (w:=[13,10,8,7,6,2,2]) sixNode63x77 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion63x50
  exact E

private theorem sixMotion63x51 : ([13,10,8,7,6,2,2]++[5,4,1]).Perm [13,10,8,7,6,5,4,2,2,1] ∨ ConjugateTable ([13,10,8,7,6,2,2]++[5,4,1]) [13,10,8,7,6,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x79 : Both (rowsShape [13,10,8,7,6,5,4,2,2,1]) (six 12 12 11 11 11 1) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,2,1]) sixNode63x78 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x51
  exact E

private theorem sixMotion63x52 : ([13,10,8,7,6,5,4,2,2,1]++[3,1,1]).Perm (finiteSourceRows 53) ∨ ConjugateTable ([13,10,8,7,6,5,4,2,2,1]++[3,1,1]) (finiteSourceRows 53) :=
  by decide +kernel

private theorem sixPath63x16 : Both (rowsShape (finiteSourceRows 53)) (six 13 13 12 12 12 1) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x79 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x52
  exact E

private theorem sixMotion63x53 : ([4,3,2,1]++[4,3,1]).Perm [7,5,4,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,1]) [7,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x80 : Both (rowsShape [7,5,4,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,5,4,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion63x53
  exact E

private theorem sixMotion63x54 : ([7,5,4,2]++[4,4,1]).Perm [7,6,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,2]++[4,4,1]) [7,6,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode63x81 : Both (rowsShape [7,6,5,5,2,1,1]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode63x80 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion63x54
  exact E

private theorem sixNode63x82 : Both (rowsShape [7,6,5,5,5,3,2,2,1,1]) (six 8 8 8 8 3 2) := by
  have E := six_join (w:=[7,6,5,5,5,3,2,2,1,1]) sixNode63x81 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion63x44
  exact E

private theorem sixNode63x83 : Both (rowsShape [13,10,8,7,6,2,1]) (six 10 10 10 10 4 3) := by
  have E := six_join (w:=[13,10,8,7,6,2,1]) sixNode63x82 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x45
  exact E

private theorem sixNode63x84 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 12 12 12 12 5 4) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x83 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion63x46
  exact E

private theorem sixPath63x17 : Both (rowsShape (finiteSourceRows 53)) (six 13 13 13 13 6 5) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixNode63x85 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 12 12 12 12 6 3) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x83 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x46
  exact E

private theorem sixPath63x18 : Both (rowsShape (finiteSourceRows 53)) (six 13 13 13 13 7 4) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixNode63x86 : Both (rowsShape [13,10,8,7,6,2,1]) (six 10 10 10 10 5 2) := by
  have E := six_join (w:=[13,10,8,7,6,2,1]) sixNode63x82 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x45
  exact E

private theorem sixNode63x87 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 12 12 12 12 7 2) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x86 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x46
  exact E

private theorem sixPath63x19 : Both (rowsShape (finiteSourceRows 53)) (six 13 13 13 13 8 3) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixNode63x88 : Both (rowsShape [7,6,5,5,5,3,2,2,1,1]) (six 8 8 8 8 4 1) := by
  have E := six_join (w:=[7,6,5,5,5,3,2,2,1,1]) sixNode63x81 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion63x44
  exact E

private theorem sixNode63x89 : Both (rowsShape [13,10,8,7,6,2,1]) (six 10 10 10 10 6 1) := by
  have E := six_join (w:=[13,10,8,7,6,2,1]) sixNode63x88 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x45
  exact E

private theorem sixNode63x90 : Both (rowsShape [13,10,8,7,6,5,4,2,1,1]) (six 12 12 12 12 8 1) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,1,1]) sixNode63x89 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x46
  exact E

private theorem sixPath63x20 : Both (rowsShape (finiteSourceRows 53)) (six 13 13 13 13 9 2) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion63x5
  exact E

private theorem sixMotion63x55 : ([4,3,2,1]++[4,4]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode63x91 : Both (rowsShape [4,4,4,3,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion63x55
  exact E

private theorem sixNode63x92 : Both (rowsShape [4,4,4,4,4,3,2,2,1]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[4,4,4,4,4,3,2,2,1]) sixNode63x91 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion63x48
  exact E

private theorem sixNode63x93 : Both (rowsShape [13,10,8,7]) (six 8 8 8 8 5 1) := by
  have E := six_join (w:=[13,10,8,7]) sixNode63x92 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion63x49
  exact E

private theorem sixNode63x94 : Both (rowsShape [13,10,8,7,6,2,2]) (six 10 10 10 10 7 1) := by
  have E := six_join (w:=[13,10,8,7,6,2,2]) sixNode63x93 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion63x50
  exact E

private theorem sixNode63x95 : Both (rowsShape [13,10,8,7,6,5,4,2,2,1]) (six 12 12 12 12 9 1) := by
  have E := six_join (w:=[13,10,8,7,6,5,4,2,2,1]) sixNode63x94 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion63x51
  exact E

private theorem sixPath63x21 : Both (rowsShape (finiteSourceRows 53)) (six 13 13 13 13 10 1) := by
  have E := six_join (w:=(finiteSourceRows 53)) sixNode63x95 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion63x52
  exact E

theorem sixEx63_valid : ∀ x ∈ sixEx63, SixLabel.valid 53 x := by
  simp only [sixEx63,List.forall_mem_cons]
  exact ⟨sixPath63x0,
    sixPath63x1,
    sixPath63x2,
    sixPath63x3,
    sixPath63x4,
    sixPath63x5,
    sixPath63x6,
    sixPath63x7,
    sixPath63x8,
    sixPath63x9,
    sixPath63x10,
    sixPath63x11,
    sixPath63x12,
    sixPath63x13,
    sixPath63x14,
    sixPath63x15,
    sixPath63x16,
    sixPath63x17,
    sixPath63x18,
    sixPath63x19,
    sixPath63x20,
    sixPath63x21,by simp⟩

#print axioms sixEx63_valid
end
end KiwiLean.S0047.FiniteCore
