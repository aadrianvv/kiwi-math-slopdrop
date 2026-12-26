import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion62
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixAtoms56Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 64. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion64x0 : ([5,3,2]++[5,4,3]).Perm [6,6,5,3,2] ∨ ConjugateTable ([5,3,2]++[5,4,3]) [6,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x0 : Both (rowsShape [6,6,5,3,2]) (six 4 4 4 4 3 3) := by
  have E := six_join (w:=[6,6,5,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion64x0
  exact E

private theorem sixMotion64x1 : ([6,6,5,3,2]++[5,5,1,1]).Perm [6,6,5,5,5,3,2,1,1] ∨ ConjugateTable ([6,6,5,3,2]++[5,5,1,1]) [6,6,5,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x1 : Both (rowsShape [6,6,5,5,5,3,2,1,1]) (six 6 6 6 6 5 5) := by
  have E := six_join (w:=[6,6,5,5,5,3,2,1,1]) sixNode64x0 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion64x1
  exact E

private theorem sixMotion64x2 : ([6,6,5,5,5,3,2,1,1]++[5,4,2,1]).Perm [13,10,8,7,6,2] ∨ ConjugateTable ([6,6,5,5,5,3,2,1,1]++[5,4,2,1]) [13,10,8,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x2 : Both (rowsShape [13,10,8,7,6,2]) (six 8 8 8 8 7 7) := by
  have E := six_join (w:=[13,10,8,7,6,2]) sixNode64x1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion64x2
  exact E

private theorem sixMotion64x3 : ([13,10,8,7,6,2]++[6,4,1,1]).Perm [13,10,8,7,6,6,4,2,1,1] ∨ ConjugateTable ([13,10,8,7,6,2]++[6,4,1,1]) [13,10,8,7,6,6,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x3 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 10 10 10 10 9 9) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x2 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x3
  exact E

private theorem sixMotion64x4 : ([13,10,8,7,6,6,4,2,1,1]++[3,2,1]).Perm (finiteSourceRows 54) ∨ ConjugateTable ([13,10,8,7,6,6,4,2,1,1]++[3,2,1]) (finiteSourceRows 54) :=
  by decide +kernel

private theorem sixPath64x0 : Both (rowsShape (finiteSourceRows 54)) (six 11 11 11 11 10 10) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x5 : ([5,4,2]++[5,3,3]).Perm [6,6,5,3,2] ∨ ConjugateTable ([5,4,2]++[5,3,3]) [6,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x4 : Both (rowsShape [6,6,5,3,2]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion64x5
  exact E

private theorem sixNode64x5 : Both (rowsShape [6,6,5,5,5,3,2,1,1]) (six 6 6 6 6 6 4) := by
  have E := six_join (w:=[6,6,5,5,5,3,2,1,1]) sixNode64x4 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion64x1
  exact E

private theorem sixNode64x6 : Both (rowsShape [13,10,8,7,6,2]) (six 8 8 8 8 8 6) := by
  have E := six_join (w:=[13,10,8,7,6,2]) sixNode64x5 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion64x2
  exact E

private theorem sixNode64x7 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 10 10 10 10 10 8) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x6 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x3
  exact E

private theorem sixPath64x1 : Both (rowsShape (finiteSourceRows 54)) (six 11 11 11 11 11 9) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x6 : ([3,3,3,1]++[3,2,1]).Perm [7,5,4] ∨ ConjugateTable ([3,3,3,1]++[3,2,1]) [7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x8 : Both (rowsShape [7,5,4]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x6
  exact E

private theorem sixMotion64x7 : ([7,5,4]++[5,5,2]).Perm [6,6,5,5,4,1,1] ∨ ConjugateTable ([7,5,4]++[5,5,2]) [6,6,5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x9 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 5 5 4 4 4) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x8 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x7
  exact E

private theorem sixMotion64x8 : ([6,6,5,5,4,1,1]++[5,5,2]).Perm [10,8,7,7,6,2] ∨ ConjugateTable ([6,6,5,5,4,1,1]++[5,5,2]) [10,8,7,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x10 : Both (rowsShape [10,8,7,7,6,2]) (six 8 7 7 6 6 6) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x9 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixMotion64x9 : ([10,8,7,7,6,2]++[6,4,1,1]).Perm [10,8,7,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,2]++[6,4,1,1]) [10,8,7,7,6,6,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x11 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 9 9 8 8 8) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x10 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixMotion64x10 : ([10,8,7,7,6,6,4,2,1,1]++[3,2,1]).Perm [13,10,8,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,6,4,2,1,1]++[3,2,1]) [13,10,8,7,6,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x12 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 10 10 9 9 9) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x2 : Both (rowsShape (finiteSourceRows 54)) (six 12 11 11 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x11 : ([3,3,3,2]++[3,1,1]).Perm [7,5,4] ∨ ConjugateTable ([3,3,3,2]++[3,1,1]) [7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x13 : Both (rowsShape [7,5,4]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[7,5,4]) sixAtom3_3_3_2x3_2_2_2_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x11
  exact E

private theorem sixNode64x14 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 5 5 5 4 3) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x13 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x7
  exact E

private theorem sixNode64x15 : Both (rowsShape [10,8,7,7,6,2]) (six 8 7 7 7 6 5) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x14 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x16 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 9 9 9 8 7) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x15 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x17 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 10 10 10 9 8) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x3 : Both (rowsShape (finiteSourceRows 54)) (six 12 11 11 11 10 9) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x12 : ([4,3,3,1]++[3,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x18 : Both (rowsShape [7,5,5,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion64x12
  exact E

private theorem sixMotion64x13 : ([7,5,5,1]++[5,4,1]).Perm [7,5,5,5,4,1,1] ∨ ConjugateTable ([7,5,5,1]++[5,4,1]) [7,5,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x19 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 5 5 5 5 2) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode64x18 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x13
  exact E

private theorem sixMotion64x14 : ([7,5,5,5,4,1,1]++[5,5,2]).Perm [10,8,7,7,6,1,1] ∨ ConjugateTable ([7,5,5,5,4,1,1]++[5,5,2]) [10,8,7,7,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x20 : Both (rowsShape [10,8,7,7,6,1,1]) (six 8 7 7 7 7 4) := by
  have E := six_join (w:=[10,8,7,7,6,1,1]) sixNode64x19 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x14
  exact E

private theorem sixMotion64x15 : ([10,8,7,7,6,1,1]++[6,4,2]).Perm [10,8,7,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,1,1]++[6,4,2]) [10,8,7,7,6,6,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x21 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 9 9 9 9 6) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x20 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion64x15
  exact E

private theorem sixNode64x22 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 10 10 10 10 7) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x4 : Both (rowsShape (finiteSourceRows 54)) (six 12 11 11 11 11 8) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x16 : ([3,3,2]++[3,3,2]).Perm [6,6,4] ∨ ConjugateTable ([3,3,2]++[3,3,2]) [6,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x23 : Both (rowsShape [6,6,4]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[6,6,4]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion64x16
  exact E

private theorem sixMotion64x17 : ([6,6,4]++[5,5,1,1]).Perm [6,6,5,5,4,1,1] ∨ ConjugateTable ([6,6,4]++[5,5,1,1]) [6,6,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x24 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 6 4 4 4 4) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x23 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion64x17
  exact E

private theorem sixNode64x25 : Both (rowsShape [10,8,7,7,6,2]) (six 8 8 6 6 6 6) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x24 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x26 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 8 8 8 8) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x25 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x27 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 9 9 9 9) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x5 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 10 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x28 : Both (rowsShape [6,6,4]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[6,6,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion64x16
  exact E

private theorem sixNode64x29 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 6 5 4 4 3) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x28 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion64x17
  exact E

private theorem sixNode64x30 : Both (rowsShape [10,8,7,7,6,2]) (six 8 8 7 6 6 5) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x29 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x31 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 9 8 8 7) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x30 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x32 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 10 9 9 8) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x6 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 11 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x18 : ([3,3,3,3]++[2,2]).Perm [6,6,4] ∨ ConjugateTable ([3,3,3,3]++[2,2]) [6,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x33 : Both (rowsShape [6,6,4]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[6,6,4]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion64x18
  exact E

private theorem sixNode64x34 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 6 5 5 3 3) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x33 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion64x17
  exact E

private theorem sixNode64x35 : Both (rowsShape [10,8,7,7,6,2]) (six 8 8 7 7 5 5) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x34 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x36 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 9 9 7 7) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x35 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x37 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 10 10 8 8) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x7 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 11 11 9 9) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x19 : ([3,3,3,3]++[3,1,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,3]++[3,1,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x38 : Both (rowsShape [7,5,5]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x19
  exact E

private theorem sixMotion64x20 : ([7,5,5]++[5,4,2]).Perm [6,6,5,5,4,1,1] ∨ ConjugateTable ([7,5,5]++[5,4,2]) [6,6,5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x39 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 6 5 5 4 2) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x38 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x20
  exact E

private theorem sixNode64x40 : Both (rowsShape [10,8,7,7,6,2]) (six 8 8 7 7 6 4) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x39 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x41 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 9 9 8 6) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x40 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x42 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 10 10 9 7) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x8 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 11 11 10 8) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x21 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x43 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x21
  exact E

private theorem sixMotion64x22 : ([6,5,3]++[3,2,1]).Perm [6,5,4,2,2,1] ∨ ConjugateTable ([6,5,3]++[3,2,1]) [6,5,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x44 : Both (rowsShape [6,5,4,2,2,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,2,2,1]) sixNode64x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x22
  exact E

private theorem sixMotion64x23 : ([6,5,4,2,2,1]++[4,4,3]).Perm [9,8,6,5,2,1] ∨ ConjugateTable ([6,5,4,2,2,1]++[4,4,3]) [9,8,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x45 : Both (rowsShape [9,8,6,5,2,1]) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=[9,8,6,5,2,1]) sixNode64x44 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion64x23
  exact E

private theorem sixMotion64x24 : ([9,8,6,5,2,1]++[5,4,2]).Perm [9,8,6,5,5,4,2,2,1] ∨ ConjugateTable ([9,8,6,5,2,1]++[5,4,2]) [9,8,6,5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x46 : Both (rowsShape [9,8,6,5,5,4,2,2,1]) (six 8 8 7 7 7 5) := by
  have E := six_join (w:=[9,8,6,5,5,4,2,2,1]) sixNode64x45 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x24
  exact E

private theorem sixMotion64x25 : ([9,8,6,5,5,4,2,2,1]++[6,3,1,1]).Perm [13,10,8,7,6,4,2,2,1] ∨ ConjugateTable ([9,8,6,5,5,4,2,2,1]++[6,3,1,1]) [13,10,8,7,6,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x47 : Both (rowsShape [13,10,8,7,6,4,2,2,1]) (six 10 10 9 9 9 6) := by
  have E := six_join (w:=[13,10,8,7,6,4,2,2,1]) sixNode64x46 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x25
  exact E

private theorem sixMotion64x26 : ([13,10,8,7,6,4,2,2,1]++[6,3,1,1]).Perm (finiteSourceRows 54) ∨ ConjugateTable ([13,10,8,7,6,4,2,2,1]++[6,3,1,1]) (finiteSourceRows 54) :=
  by decide +kernel

private theorem sixPath64x9 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 11 11 11 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x47 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x26
  exact E

private theorem sixMotion64x27 : ([3,3,2,1]++[3,3,1]).Perm [7,5,4] ∨ ConjugateTable ([3,3,2,1]++[3,3,1]) [7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x48 : Both (rowsShape [7,5,4]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion64x27
  exact E

private theorem sixNode64x49 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x48 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x7
  exact E

private theorem sixNode64x50 : Both (rowsShape [10,8,7,7,6,2]) (six 8 8 8 6 5 5) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x49 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x51 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 10 8 7 7) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x50 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x52 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 9 8 8) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x10 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x28 : ([4,3,2]++[3,3,3]).Perm [6,6,5,1] ∨ ConjugateTable ([4,3,2]++[3,3,3]) [6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x53 : Both (rowsShape [6,6,5,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion64x28
  exact E

private theorem sixMotion64x29 : ([6,6,5,1]++[5,4,1]).Perm [6,6,5,5,4,1,1] ∨ ConjugateTable ([6,6,5,1]++[5,4,1]) [6,6,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x54 : Both (rowsShape [6,6,5,5,4,1,1]) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x53 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x29
  exact E

private theorem sixNode64x55 : Both (rowsShape [10,8,7,7,6,2]) (six 8 8 8 6 6 4) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x54 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x56 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 10 8 8 6) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x55 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x57 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 9 9 7) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x11 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x58 : Both (rowsShape [7,5,5,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion64x12
  exact E

private theorem sixNode64x59 : Both (rowsShape [7,5,5,5,4,1,1]) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=[7,5,5,5,4,1,1]) sixNode64x58 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x13
  exact E

private theorem sixNode64x60 : Both (rowsShape [10,8,7,7,6,1,1]) (six 8 8 8 7 5 4) := by
  have E := six_join (w:=[10,8,7,7,6,1,1]) sixNode64x59 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x14
  exact E

private theorem sixNode64x61 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 10 9 7 6) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x60 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion64x15
  exact E

private theorem sixNode64x62 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 10 8 7) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x12 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 11 9 8) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x30 : ([4,3,3,1]++[3,2,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x63 : Both (rowsShape [7,5,4,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x30
  exact E

private theorem sixMotion64x31 : ([7,5,4,1]++[4,4,1]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,1]) [7,5,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x64 : Both (rowsShape [7,5,5,5,2,1,1]) (six 5 5 5 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode64x63 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion64x31
  exact E

private theorem sixMotion64x32 : ([7,5,5,5,2,1,1]++[5,4,1]).Perm [10,7,6,6,5,1,1] ∨ ConjugateTable ([7,5,5,5,2,1,1]++[5,4,1]) [10,7,6,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x65 : Both (rowsShape [10,7,6,6,5,1,1]) (six 7 7 7 6 5 4) := by
  have E := six_join (w:=[10,7,6,6,5,1,1]) sixNode64x64 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x32
  exact E

private theorem sixMotion64x33 : ([10,7,6,6,5,1,1]++[5,4,2]).Perm [10,8,7,7,6,4,2,1,1,1] ∨ ConjugateTable ([10,7,6,6,5,1,1]++[5,4,2]) [10,8,7,7,6,4,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x66 : Both (rowsShape [10,8,7,7,6,4,2,1,1,1]) (six 9 9 9 8 7 5) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,1,1,1]) sixNode64x65 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x33
  exact E

private theorem sixMotion64x34 : ([10,8,7,7,6,4,2,1,1,1]++[6,3,2]).Perm [13,10,8,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,4,2,1,1,1]++[6,3,2]) [13,10,8,7,6,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x67 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 10 9 6) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x66 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x34
  exact E

private theorem sixPath64x13 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 11 10 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x35 : ([4,3,3,1]++[3,1,1]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,1,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x68 : Both (rowsShape [7,4,4,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x35
  exact E

private theorem sixMotion64x36 : ([7,4,4,1]++[4,4,1]).Perm [7,5,5,5,1,1,1] ∨ ConjugateTable ([7,4,4,1]++[4,4,1]) [7,5,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x69 : Both (rowsShape [7,5,5,5,1,1,1]) (six 5 5 5 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode64x68 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion64x36
  exact E

private theorem sixMotion64x37 : ([7,5,5,5,1,1,1]++[5,4,2]).Perm [10,7,6,6,5,1,1] ∨ ConjugateTable ([7,5,5,5,1,1,1]++[5,4,2]) [10,7,6,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x70 : Both (rowsShape [10,7,6,6,5,1,1]) (six 7 7 7 6 6 3) := by
  have E := six_join (w:=[10,7,6,6,5,1,1]) sixNode64x69 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x37
  exact E

private theorem sixNode64x71 : Both (rowsShape [10,8,7,7,6,4,2,1,1,1]) (six 9 9 9 8 8 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,1,1,1]) sixNode64x70 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x33
  exact E

private theorem sixNode64x72 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 10 10 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x71 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x34
  exact E

private theorem sixPath64x14 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 11 11 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x38 : ([5,3,2]++[3,2,1]).Perm [6,5,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,2,1]) [6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x73 : Both (rowsShape [6,5,3,1,1]) (six 3 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x38
  exact E

private theorem sixMotion64x39 : ([6,5,3,1,1]++[5,5,2]).Perm [8,6,5,4,4,1] ∨ ConjugateTable ([6,5,3,1,1]++[5,5,2]) [8,6,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x74 : Both (rowsShape [8,6,5,4,4,1]) (six 5 5 5 5 4 4) := by
  have E := six_join (w:=[8,6,5,4,4,1]) sixNode64x73 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x39
  exact E

private theorem sixMotion64x40 : ([8,6,5,4,4,1]++[5,4,2,1]).Perm [10,8,7,7,4,2,1,1] ∨ ConjugateTable ([8,6,5,4,4,1]++[5,4,2,1]) [10,8,7,7,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x75 : Both (rowsShape [10,8,7,7,4,2,1,1]) (six 7 7 7 7 6 6) := by
  have E := six_join (w:=[10,8,7,7,4,2,1,1]) sixNode64x74 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion64x40
  exact E

private theorem sixMotion64x41 : ([10,8,7,7,4,2,1,1]++[6,6]).Perm [10,8,7,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,4,2,1,1]++[6,6]) [10,8,7,7,6,6,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x76 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 10 10 10 10 6 6) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x75 sixAtom6_6x3_3_3_3 (by decide) sixMotion64x41
  exact E

private theorem sixNode64x77 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 11 7 7) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x15 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 12 8 8) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x77 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x42 : ([7,5,4,1]++[4,4,2]).Perm [7,6,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,2]) [7,6,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x78 : Both (rowsShape [7,6,5,5,2,1,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode64x63 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion64x42
  exact E

private theorem sixMotion64x43 : ([7,6,5,5,2,1,1]++[5,4,1]).Perm [10,7,6,6,5,2,1] ∨ ConjugateTable ([7,6,5,5,2,1,1]++[5,4,1]) [10,7,6,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x79 : Both (rowsShape [10,7,6,6,5,2,1]) (six 7 7 7 7 5 4) := by
  have E := six_join (w:=[10,7,6,6,5,2,1]) sixNode64x78 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x43
  exact E

private theorem sixMotion64x44 : ([10,7,6,6,5,2,1]++[5,4,1]).Perm [10,8,7,7,6,4,2,1,1,1] ∨ ConjugateTable ([10,7,6,6,5,2,1]++[5,4,1]) [10,8,7,7,6,4,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x80 : Both (rowsShape [10,8,7,7,6,4,2,1,1,1]) (six 9 9 9 9 6 5) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,1,1,1]) sixNode64x79 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x44
  exact E

private theorem sixNode64x81 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 11 8 6) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x80 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x34
  exact E

private theorem sixPath64x16 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 12 9 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x45 : ([7,4,4,1]++[5,4,1]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,4,4,1]++[5,4,1]) [7,5,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x82 : Both (rowsShape [7,5,5,5,2,1,1]) (six 5 5 5 5 4 2) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode64x68 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x45
  exact E

private theorem sixNode64x83 : Both (rowsShape [10,7,6,6,5,1,1]) (six 7 7 7 7 5 3) := by
  have E := six_join (w:=[10,7,6,6,5,1,1]) sixNode64x82 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x32
  exact E

private theorem sixNode64x84 : Both (rowsShape [10,8,7,7,6,4,2,1,1,1]) (six 9 9 9 9 7 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,1,1,1]) sixNode64x83 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x33
  exact E

private theorem sixNode64x85 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 11 9 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x84 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x34
  exact E

private theorem sixPath64x17 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 12 10 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x86 : Both (rowsShape [7,5,5,5,1,1,1]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode64x68 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion64x36
  exact E

private theorem sixNode64x87 : Both (rowsShape [10,7,6,6,5,1,1]) (six 7 7 7 7 6 2) := by
  have E := six_join (w:=[10,7,6,6,5,1,1]) sixNode64x86 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x37
  exact E

private theorem sixNode64x88 : Both (rowsShape [10,8,7,7,6,4,2,1,1,1]) (six 9 9 9 9 8 3) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,1,1,1]) sixNode64x87 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x33
  exact E

private theorem sixNode64x89 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 11 10 4) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x88 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x34
  exact E

private theorem sixPath64x18 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 12 11 5) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x90 : Both (rowsShape [7,5,5,5,2,1,1]) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode64x68 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x45
  exact E

private theorem sixNode64x91 : Both (rowsShape [10,7,6,6,5,1,1]) (six 7 7 7 7 7 1) := by
  have E := six_join (w:=[10,7,6,6,5,1,1]) sixNode64x90 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x32
  exact E

private theorem sixNode64x92 : Both (rowsShape [10,8,7,7,6,4,2,1,1,1]) (six 9 9 9 9 9 2) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,1,1,1]) sixNode64x91 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x33
  exact E

private theorem sixNode64x93 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 11 11 11 11 11 3) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x92 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x34
  exact E

private theorem sixPath64x19 : Both (rowsShape (finiteSourceRows 54)) (six 12 12 12 12 12 4) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x46 : ([3,3,3,3]++[3,2]).Perm [6,6,5] ∨ ConjugateTable ([3,3,3,3]++[3,2]) [6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x94 : Both (rowsShape [6,6,5]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion64x46
  exact E

private theorem sixMotion64x47 : ([6,6,5]++[5,4,1,1]).Perm [6,6,5,5,4,1,1] ∨ ConjugateTable ([6,6,5]++[5,4,1,1]) [6,6,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x95 : Both (rowsShape [6,6,5,5,4,1,1]) (six 7 6 5 5 3 2) := by
  have E := six_join (w:=[6,6,5,5,4,1,1]) sixNode64x94 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x47
  exact E

private theorem sixNode64x96 : Both (rowsShape [10,8,7,7,6,2]) (six 9 8 7 7 5 4) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x95 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion64x8
  exact E

private theorem sixNode64x97 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 11 10 9 9 7 6) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x96 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x98 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 10 10 8 7) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x97 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x20 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 11 11 9 8) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x98 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x48 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x99 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion64x48
  exact E

private theorem sixMotion64x49 : ([6,5,4]++[4,4,1,1]).Perm [7,5,5,5,2,1] ∨ ConjugateTable ([6,5,4]++[4,4,1,1]) [7,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x100 : Both (rowsShape [7,5,5,5,2,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,2,1]) sixNode64x99 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion64x49
  exact E

private theorem sixMotion64x50 : ([7,5,5,5,2,1]++[5,4,2]).Perm [9,8,6,6,5,1,1] ∨ ConjugateTable ([7,5,5,5,2,1]++[5,4,2]) [9,8,6,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x101 : Both (rowsShape [9,8,6,6,5,1,1]) (six 8 7 6 6 5 4) := by
  have E := six_join (w:=[9,8,6,6,5,1,1]) sixNode64x100 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x50
  exact E

private theorem sixMotion64x51 : ([9,8,6,6,5,1,1]++[5,4,2]).Perm [10,8,7,7,6,4,2,2,1] ∨ ConjugateTable ([9,8,6,6,5,1,1]++[5,4,2]) [10,8,7,7,6,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x102 : Both (rowsShape [10,8,7,7,6,4,2,2,1]) (six 10 9 8 8 7 5) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,2,1]) sixNode64x101 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x51
  exact E

private theorem sixMotion64x52 : ([10,8,7,7,6,4,2,2,1]++[6,3,1,1]).Perm [13,10,8,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,4,2,2,1]++[6,3,1,1]) [13,10,8,7,6,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x103 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 10 10 9 6) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x102 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x52
  exact E

private theorem sixPath64x21 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 11 11 10 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x104 : Both (rowsShape [7,5,5,5,2,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,2,1]) sixNode64x99 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion64x49
  exact E

private theorem sixNode64x105 : Both (rowsShape [9,8,6,6,5,1,1]) (six 8 7 6 6 6 3) := by
  have E := six_join (w:=[9,8,6,6,5,1,1]) sixNode64x104 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x50
  exact E

private theorem sixNode64x106 : Both (rowsShape [10,8,7,7,6,4,2,2,1]) (six 10 9 8 8 8 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,2,1]) sixNode64x105 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x51
  exact E

private theorem sixNode64x107 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 10 10 10 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x106 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x52
  exact E

private theorem sixPath64x22 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 11 11 11 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x53 : ([4,4,3]++[3,2,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,4,3]++[3,2,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x108 : Both (rowsShape [6,5,4,2]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x53
  exact E

private theorem sixMotion64x54 : ([6,5,4,2]++[5,4,1]).Perm [6,5,5,4,4,2,1] ∨ ConjugateTable ([6,5,4,2]++[5,4,1]) [6,5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x109 : Both (rowsShape [6,5,5,4,4,2,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[6,5,5,4,4,2,1]) sixNode64x108 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x54
  exact E

private theorem sixMotion64x55 : ([6,5,5,4,4,2,1]++[5,4,1]).Perm [10,8,7,7,4,1] ∨ ConjugateTable ([6,5,5,4,4,2,1]++[5,4,1]) [10,8,7,7,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x110 : Both (rowsShape [10,8,7,7,4,1]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[10,8,7,7,4,1]) sixNode64x109 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x55
  exact E

private theorem sixMotion64x56 : ([10,8,7,7,4,1]++[6,2,1,1]).Perm [10,8,7,7,6,4,2,1,1,1] ∨ ConjugateTable ([10,8,7,7,4,1]++[6,2,1,1]) [10,8,7,7,6,4,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x111 : Both (rowsShape [10,8,7,7,6,4,2,1,1,1]) (six 10 9 9 9 5 5) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,1,1,1]) sixNode64x110 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion64x56
  exact E

private theorem sixNode64x112 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 11 11 7 6) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x111 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x34
  exact E

private theorem sixPath64x23 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 12 12 8 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x57 : ([5,3,3]++[3,2,1]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,3]++[3,2,1]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x113 : Both (rowsShape [6,5,4,1,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,1,1]) sixAtom5_3_3x3_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x57
  exact E

private theorem sixMotion64x58 : ([6,5,4,1,1]++[4,4]).Perm [7,5,5,5,2,1] ∨ ConjugateTable ([6,5,4,1,1]++[4,4]) [7,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x114 : Both (rowsShape [7,5,5,5,2,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[7,5,5,5,2,1]) sixNode64x113 sixAtom4_4x2_2_2_2 (by decide) sixMotion64x58
  exact E

private theorem sixNode64x115 : Both (rowsShape [9,8,6,6,5,1,1]) (six 8 7 7 7 4 3) := by
  have E := six_join (w:=[9,8,6,6,5,1,1]) sixNode64x114 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x50
  exact E

private theorem sixNode64x116 : Both (rowsShape [10,8,7,7,6,4,2,2,1]) (six 10 9 9 9 6 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,2,1]) sixNode64x115 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x51
  exact E

private theorem sixNode64x117 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 11 11 8 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x116 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x52
  exact E

private theorem sixPath64x24 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 12 12 9 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x117 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x59 : ([4,4,2,1]++[4,4,3]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,2,1]++[4,4,3]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x118 : Both (rowsShape [7,6,5,4]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion64x59
  exact E

private theorem sixMotion64x60 : ([7,6,5,4]++[5,5,1]).Perm [7,6,6,6,5,2,1] ∨ ConjugateTable ([7,6,5,4]++[5,5,1]) [7,6,6,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x119 : Both (rowsShape [7,6,6,6,5,2,1]) (six 7 6 6 6 5 3) := by
  have E := six_join (w:=[7,6,6,6,5,2,1]) sixNode64x118 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion64x60
  exact E

private theorem sixMotion64x61 : ([7,6,6,6,5,2,1]++[5,4,1]).Perm [10,8,7,7,6,4,1] ∨ ConjugateTable ([7,6,6,6,5,2,1]++[5,4,1]) [10,8,7,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x120 : Both (rowsShape [10,8,7,7,6,4,1]) (six 9 8 8 8 6 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,1]) sixNode64x119 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x61
  exact E

private theorem sixMotion64x62 : ([10,8,7,7,6,4,1]++[6,2,2]).Perm [10,8,7,7,6,6,4,2,2,1] ∨ ConjugateTable ([10,8,7,7,6,4,1]++[6,2,2]) [10,8,7,7,6,6,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x121 : Both (rowsShape [10,8,7,7,6,6,4,2,2,1]) (six 11 10 10 10 8 4) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,2,1]) sixNode64x120 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion64x62
  exact E

private theorem sixMotion64x63 : ([10,8,7,7,6,6,4,2,2,1]++[3,1,1]).Perm [13,10,8,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,6,4,2,2,1]++[3,1,1]) [13,10,8,7,6,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x122 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 11 11 9 4) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x121 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x63
  exact E

private theorem sixPath64x25 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 12 12 10 5) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x123 : Both (rowsShape [10,8,7,7,6,4,1]) (six 9 8 8 8 7 3) := by
  have E := six_join (w:=[10,8,7,7,6,4,1]) sixNode64x119 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x61
  exact E

private theorem sixNode64x124 : Both (rowsShape [10,8,7,7,6,6,4,2,2,1]) (six 11 10 10 10 9 3) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,2,1]) sixNode64x123 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion64x62
  exact E

private theorem sixNode64x125 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 11 11 10 3) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x124 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x63
  exact E

private theorem sixPath64x26 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 12 12 11 4) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x125 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x126 : Both (rowsShape [7,6,6,6,5,2,1]) (six 7 6 6 6 6 2) := by
  have E := six_join (w:=[7,6,6,6,5,2,1]) sixNode64x118 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion64x60
  exact E

private theorem sixNode64x127 : Both (rowsShape [10,8,7,7,6,4,1]) (six 9 8 8 8 8 2) := by
  have E := six_join (w:=[10,8,7,7,6,4,1]) sixNode64x126 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x61
  exact E

private theorem sixNode64x128 : Both (rowsShape [10,8,7,7,6,6,4,2,2,1]) (six 11 10 10 10 10 2) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,2,1]) sixNode64x127 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion64x62
  exact E

private theorem sixNode64x129 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 11 11 11 11 2) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x128 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x63
  exact E

private theorem sixPath64x27 : Both (rowsShape (finiteSourceRows 54)) (six 13 12 12 12 12 3) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x129 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x64 : ([3,3,2]++[3,3,3,1]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2]++[3,3,3,1]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x130 : Both (rowsShape [7,6,5]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion64x64
  exact E

private theorem sixMotion64x65 : ([7,6,5]++[5,4,1]).Perm [7,6,5,5,4,1] ∨ ConjugateTable ([7,6,5]++[5,4,1]) [7,6,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x131 : Both (rowsShape [7,6,5,5,4,1]) (six 6 6 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,1]) sixNode64x130 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x65
  exact E

private theorem sixMotion64x66 : ([7,6,5,5,4,1]++[5,3,2]).Perm [9,8,7,6,5,2,1] ∨ ConjugateTable ([7,6,5,5,4,1]++[5,3,2]) [9,8,7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x132 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 7 7 4 4) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x131 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion64x66
  exact E

private theorem sixMotion64x67 : ([9,8,7,6,5,2,1]++[5,4,1]).Perm [10,8,7,7,6,4,3,2,1] ∨ ConjugateTable ([9,8,7,6,5,2,1]++[5,4,1]) [10,8,7,7,6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x133 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 9 9 5 5) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x132 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x67
  exact E

private theorem sixMotion64x68 : ([10,8,7,7,6,4,3,2,1]++[6,2,1,1]).Perm [13,10,8,7,6,6,4,2,1,1] ∨ ConjugateTable ([10,8,7,7,6,4,3,2,1]++[6,2,1,1]) [13,10,8,7,6,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x134 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 11 11 6 6) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x133 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x28 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 12 12 7 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x134 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x135 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 11 11 7 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x133 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x29 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 12 12 8 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x136 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 9 9 6 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x132 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x137 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 11 11 8 4) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x136 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x30 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 12 12 9 5) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x137 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x138 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 7 7 5 3) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x131 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion64x66
  exact E

private theorem sixNode64x139 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 9 9 7 3) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x138 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x140 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 11 11 9 3) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x139 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x31 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 12 12 10 4) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x140 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x141 : Both (rowsShape [7,6,5,5,4,1]) (six 6 6 5 5 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,1]) sixNode64x130 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x65
  exact E

private theorem sixNode64x142 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 7 7 6 2) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x141 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion64x66
  exact E

private theorem sixNode64x143 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 9 9 8 2) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x142 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x144 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 11 11 10 2) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x143 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x32 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 12 12 11 3) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x144 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x145 : Both (rowsShape [7,6,5]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion64x64
  exact E

private theorem sixNode64x146 : Both (rowsShape [7,6,5,5,4,1]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[7,6,5,5,4,1]) sixNode64x145 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x65
  exact E

private theorem sixNode64x147 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 7 7 7 1) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x146 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion64x66
  exact E

private theorem sixNode64x148 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 9 9 9 1) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x147 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x149 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 11 11 11 1) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x148 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x33 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 12 12 12 2) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x149 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x69 : ([6,6,5,1]++[5,5]).Perm [6,6,5,5,5,1] ∨ ConjugateTable ([6,6,5,1]++[5,5]) [6,6,5,5,5,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x150 : Both (rowsShape [6,6,5,5,5,1]) (six 7 7 7 3 2 2) := by
  have E := six_join (w:=[6,6,5,5,5,1]) sixNode64x53 sixAtom5_5x3_3_3_1 (by decide) sixMotion64x69
  exact E

private theorem sixMotion64x70 : ([6,6,5,5,5,1]++[5,4,2,1]).Perm [10,8,7,7,6,2] ∨ ConjugateTable ([6,6,5,5,5,1]++[5,4,2,1]) [10,8,7,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x151 : Both (rowsShape [10,8,7,7,6,2]) (six 9 9 9 5 4 4) := by
  have E := six_join (w:=[10,8,7,7,6,2]) sixNode64x150 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion64x70
  exact E

private theorem sixNode64x152 : Both (rowsShape [10,8,7,7,6,6,4,2,1,1]) (six 11 11 11 7 6 6) := by
  have E := six_join (w:=[10,8,7,7,6,6,4,2,1,1]) sixNode64x151 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion64x9
  exact E

private theorem sixNode64x153 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 8 7 7) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x10
  exact E

private theorem sixPath64x34 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x153 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x71 : ([3,3,2,1]++[3,2,1]).Perm [7,5,3] ∨ ConjugateTable ([3,3,2,1]++[3,2,1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x154 : Both (rowsShape [7,5,3]) (six 3 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x71
  exact E

private theorem sixMotion64x72 : ([7,5,3]++[4,4,1]).Perm [6,5,5,4,2,1,1] ∨ ConjugateTable ([7,5,3]++[4,4,1]) [6,5,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x155 : Both (rowsShape [6,5,5,4,2,1,1]) (six 5 5 5 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,2,1,1]) sixNode64x154 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion64x72
  exact E

private theorem sixMotion64x73 : ([6,5,5,4,2,1,1]++[4,4,1]).Perm [10,7,6,6,3,1] ∨ ConjugateTable ([6,5,5,4,2,1,1]++[4,4,1]) [10,7,6,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x156 : Both (rowsShape [10,7,6,6,3,1]) (six 7 7 7 4 4 4) := by
  have E := six_join (w:=[10,7,6,6,3,1]) sixNode64x155 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion64x73
  exact E

private theorem sixMotion64x74 : ([10,7,6,6,3,1]++[5,2,2]).Perm [9,8,6,5,5,4,2,1,1,1] ∨ ConjugateTable ([10,7,6,6,3,1]++[5,2,2]) [9,8,6,5,5,4,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x157 : Both (rowsShape [9,8,6,5,5,4,2,1,1,1]) (six 9 9 9 5 5 5) := by
  have E := six_join (w:=[9,8,6,5,5,4,2,1,1,1]) sixNode64x156 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion64x74
  exact E

private theorem sixMotion64x75 : ([9,8,6,5,5,4,2,1,1,1]++[6,3,2]).Perm [13,10,8,7,6,4,2,2,1] ∨ ConjugateTable ([9,8,6,5,5,4,2,1,1,1]++[6,3,2]) [13,10,8,7,6,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x158 : Both (rowsShape [13,10,8,7,6,4,2,2,1]) (six 11 11 11 7 7 6) := by
  have E := six_join (w:=[13,10,8,7,6,4,2,2,1]) sixNode64x157 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion64x75
  exact E

private theorem sixPath64x35 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x158 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x26
  exact E

private theorem sixMotion64x76 : ([3,3,2,1]++[3,3,3]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x159 : Both (rowsShape [7,6,5]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion64x76
  exact E

private theorem sixMotion64x77 : ([7,6,5]++[5,2,2]).Perm [7,6,5,5,2,2] ∨ ConjugateTable ([7,6,5]++[5,2,2]) [7,6,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x160 : Both (rowsShape [7,6,5,5,2,2]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,2,2]) sixNode64x159 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion64x77
  exact E

private theorem sixMotion64x78 : ([7,6,5,5,2,2]++[5,4,1]).Perm [9,8,6,6,5,2,1] ∨ ConjugateTable ([7,6,5,5,2,2]++[5,4,1]) [9,8,6,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x161 : Both (rowsShape [9,8,6,6,5,2,1]) (six 8 8 8 5 4 4) := by
  have E := six_join (w:=[9,8,6,6,5,2,1]) sixNode64x160 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x78
  exact E

private theorem sixMotion64x79 : ([9,8,6,6,5,2,1]++[5,4,1]).Perm [10,8,7,7,6,4,2,2,1] ∨ ConjugateTable ([9,8,6,6,5,2,1]++[5,4,1]) [10,8,7,7,6,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x162 : Both (rowsShape [10,8,7,7,6,4,2,2,1]) (six 10 10 10 7 5 5) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,2,1]) sixNode64x161 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x79
  exact E

private theorem sixNode64x163 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 9 7 6) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x162 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x52
  exact E

private theorem sixPath64x36 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 10 8 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x163 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x80 : ([4,3,2]++[3,3]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x164 : Both (rowsShape [5,5,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion64x80
  exact E

private theorem sixMotion64x81 : ([5,5,4,1]++[5,4,1]).Perm [5,5,5,4,4,1,1] ∨ ConjugateTable ([5,5,4,1]++[5,4,1]) [5,5,5,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x165 : Both (rowsShape [5,5,5,4,4,1,1]) (six 6 6 6 3 2 2) := by
  have E := six_join (w:=[5,5,5,4,4,1,1]) sixNode64x164 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x81
  exact E

private theorem sixMotion64x82 : ([5,5,5,4,4,1,1]++[5,4,2]).Perm [10,8,7,7,4] ∨ ConjugateTable ([5,5,5,4,4,1,1]++[5,4,2]) [10,8,7,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x166 : Both (rowsShape [10,8,7,7,4]) (six 8 8 8 5 4 3) := by
  have E := six_join (w:=[10,8,7,7,4]) sixNode64x165 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x82
  exact E

private theorem sixMotion64x83 : ([10,8,7,7,4]++[6,2,2,1]).Perm [10,8,7,7,6,4,2,2,1] ∨ ConjugateTable ([10,8,7,7,4]++[6,2,2,1]) [10,8,7,7,6,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x167 : Both (rowsShape [10,8,7,7,6,4,2,2,1]) (six 10 10 10 7 6 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,2,1]) sixNode64x166 ⟨true,sixAtom6_2_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x83
  exact E

private theorem sixNode64x168 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 9 8 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x167 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x52
  exact E

private theorem sixPath64x37 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 10 9 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x168 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x169 : Both (rowsShape [5,5,5,4,4,1,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[5,5,5,4,4,1,1]) sixNode64x164 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x81
  exact E

private theorem sixNode64x170 : Both (rowsShape [10,8,7,7,4]) (six 8 8 8 5 5 2) := by
  have E := six_join (w:=[10,8,7,7,4]) sixNode64x169 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x82
  exact E

private theorem sixNode64x171 : Both (rowsShape [10,8,7,7,6,4,2,2,1]) (six 10 10 10 7 7 3) := by
  have E := six_join (w:=[10,8,7,7,6,4,2,2,1]) sixNode64x170 ⟨true,sixAtom6_2_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x83
  exact E

private theorem sixNode64x172 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 9 9 4) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x171 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion64x52
  exact E

private theorem sixPath64x38 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x172 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x173 : Both (rowsShape [7,6,5,5,4,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,1]) sixNode64x159 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x65
  exact E

private theorem sixNode64x174 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 6 4 4) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x173 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion64x66
  exact E

private theorem sixNode64x175 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 8 5 5) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x174 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x176 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 10 6 6) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x175 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x39 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 11 7 7) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x176 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x177 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 10 7 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x175 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x40 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 11 8 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x177 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x178 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 8 6 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x174 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x179 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 10 8 4) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x178 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x41 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 11 9 5) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x179 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x180 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 6 5 3) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x173 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion64x66
  exact E

private theorem sixNode64x181 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 8 7 3) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x180 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x182 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 10 9 3) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x181 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x42 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 11 10 4) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x182 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x183 : Both (rowsShape [7,6,5,5,4,1]) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,1]) sixNode64x159 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x65
  exact E

private theorem sixNode64x184 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 6 6 2) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x183 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion64x66
  exact E

private theorem sixNode64x185 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 8 8 2) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x184 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x186 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 10 10 2) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x185 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x43 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 11 11 3) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x186 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x84 : ([4,3,2]++[4,3,2]).Perm [6,6,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,2]) [6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x187 : Both (rowsShape [6,6,4,2]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[6,6,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion64x84
  exact E

private theorem sixMotion64x85 : ([6,6,4,2]++[5,4,1]).Perm [7,6,5,5,3,2] ∨ ConjugateTable ([6,6,4,2]++[5,4,1]) [7,6,5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x188 : Both (rowsShape [7,6,5,5,3,2]) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,2]) sixNode64x187 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x85
  exact E

private theorem sixMotion64x86 : ([7,6,5,5,3,2]++[5,4,1]).Perm [9,8,7,6,5,2,1] ∨ ConjugateTable ([7,6,5,5,3,2]++[5,4,1]) [9,8,7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x189 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 7 4 3) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x188 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x86
  exact E

private theorem sixNode64x190 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 9 5 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x189 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x191 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 11 6 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x190 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x44 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 12 7 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x191 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x192 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 11 7 4) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x190 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x45 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 12 8 5) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x192 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x193 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 9 6 3) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x189 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x194 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 11 8 3) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x193 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x46 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 12 9 4) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x194 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x195 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 7 5 2) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x188 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x86
  exact E

private theorem sixNode64x196 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 9 7 2) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x195 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x197 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 11 9 2) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x196 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x47 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 12 10 3) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x198 : Both (rowsShape [7,6,5,5,3,2]) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=[7,6,5,5,3,2]) sixNode64x187 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x85
  exact E

private theorem sixNode64x199 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 7 6 1) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x198 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x86
  exact E

private theorem sixNode64x200 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 9 8 1) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x199 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x201 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 11 10 1) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x200 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x48 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 12 11 2) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x87 : ([4,3,2]++[4,4,2]).Perm [6,6,4,3] ∨ ConjugateTable ([4,3,2]++[4,4,2]) [6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x202 : Both (rowsShape [6,6,4,3]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion64x87
  exact E

private theorem sixMotion64x88 : ([6,6,4,3]++[5,4,1]).Perm [7,6,6,5,3,2] ∨ ConjugateTable ([6,6,4,3]++[5,4,1]) [7,6,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x203 : Both (rowsShape [7,6,6,5,3,2]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[7,6,6,5,3,2]) sixNode64x202 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x88
  exact E

private theorem sixMotion64x89 : ([7,6,6,5,3,2]++[6,2,1,1]).Perm [7,6,6,6,5,3,2,2,1,1] ∨ ConjugateTable ([7,6,6,5,3,2]++[6,2,1,1]) [7,6,6,6,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x204 : Both (rowsShape [7,6,6,6,5,3,2,2,1,1]) (six 8 8 8 7 7 1) := by
  have E := six_join (w:=[7,6,6,6,5,3,2,2,1,1]) sixNode64x203 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x89
  exact E

private theorem sixMotion64x90 : ([7,6,6,6,5,3,2,2,1,1]++[5,4,1]).Perm [13,10,8,7,6,4,1] ∨ ConjugateTable ([7,6,6,6,5,3,2,2,1,1]++[5,4,1]) [13,10,8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x205 : Both (rowsShape [13,10,8,7,6,4,1]) (six 10 10 10 9 9 1) := by
  have E := six_join (w:=[13,10,8,7,6,4,1]) sixNode64x204 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x90
  exact E

private theorem sixMotion64x91 : ([13,10,8,7,6,4,1]++[6,2,2]).Perm [13,10,8,7,6,6,4,2,2,1] ∨ ConjugateTable ([13,10,8,7,6,4,1]++[6,2,2]) [13,10,8,7,6,6,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x206 : Both (rowsShape [13,10,8,7,6,6,4,2,2,1]) (six 12 12 12 11 11 1) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,2,1]) sixNode64x205 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion64x91
  exact E

private theorem sixMotion64x92 : ([13,10,8,7,6,6,4,2,2,1]++[3,1,1]).Perm (finiteSourceRows 54) ∨ ConjugateTable ([13,10,8,7,6,6,4,2,2,1]++[3,1,1]) (finiteSourceRows 54) :=
  by decide +kernel

private theorem sixPath64x49 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 12 12 1) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x206 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x92
  exact E

private theorem sixMotion64x93 : ([5,3,2]++[4,3,3]).Perm [6,6,5,2,1] ∨ ConjugateTable ([5,3,2]++[4,3,3]) [6,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x207 : Both (rowsShape [6,6,5,2,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[6,6,5,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion64x93
  exact E

private theorem sixMotion64x94 : ([6,6,5,2,1]++[4,4]).Perm [7,6,5,5,3,2] ∨ ConjugateTable ([6,6,5,2,1]++[4,4]) [7,6,5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x208 : Both (rowsShape [7,6,5,5,3,2]) (six 6 6 6 6 2 2) := by
  have E := six_join (w:=[7,6,5,5,3,2]) sixNode64x207 sixAtom4_4x2_2_2_2 (by decide) sixMotion64x94
  exact E

private theorem sixNode64x209 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 8 3 3) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x208 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x86
  exact E

private theorem sixNode64x210 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 10 4 4) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x209 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x211 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 12 5 5) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x210 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x50 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 13 6 6) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x211 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x212 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 12 6 4) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x210 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x51 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 13 7 5) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x213 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 10 5 3) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x209 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x214 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 12 7 3) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x213 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x52 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 13 8 4) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x214 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x215 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 8 4 2) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x208 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x86
  exact E

private theorem sixNode64x216 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 10 6 2) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x215 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x217 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 12 8 2) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x216 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x53 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 13 9 3) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x217 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixNode64x218 : Both (rowsShape [6,6,5,2,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[6,6,5,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion64x93
  exact E

private theorem sixNode64x219 : Both (rowsShape [7,6,5,5,3,2]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[7,6,5,5,3,2]) sixNode64x218 sixAtom4_4x2_2_2_2 (by decide) sixMotion64x94
  exact E

private theorem sixNode64x220 : Both (rowsShape [9,8,7,6,5,2,1]) (six 8 8 8 8 5 1) := by
  have E := six_join (w:=[9,8,7,6,5,2,1]) sixNode64x219 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x86
  exact E

private theorem sixNode64x221 : Both (rowsShape [10,8,7,7,6,4,3,2,1]) (six 10 10 10 10 7 1) := by
  have E := six_join (w:=[10,8,7,7,6,4,3,2,1]) sixNode64x220 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x67
  exact E

private theorem sixNode64x222 : Both (rowsShape [13,10,8,7,6,6,4,2,1,1]) (six 12 12 12 12 9 1) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,1,1]) sixNode64x221 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion64x68
  exact E

private theorem sixPath64x54 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 13 10 2) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x222 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion64x4
  exact E

private theorem sixMotion64x95 : ([4,3,2,1]++[4,4,1]).Perm [7,5,4,3] ∨ ConjugateTable ([4,3,2,1]++[4,4,1]) [7,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x223 : Both (rowsShape [7,5,4,3]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[7,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion64x95
  exact E

private theorem sixMotion64x96 : ([7,5,4,3]++[5,4,1]).Perm [7,6,6,5,3,1,1] ∨ ConjugateTable ([7,5,4,3]++[5,4,1]) [7,6,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode64x224 : Both (rowsShape [7,6,6,5,3,1,1]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[7,6,6,5,3,1,1]) sixNode64x223 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x96
  exact E

private theorem sixMotion64x97 : ([7,6,6,5,3,1,1]++[6,2,2]).Perm [7,6,6,6,5,3,2,2,1,1] ∨ ConjugateTable ([7,6,6,5,3,1,1]++[6,2,2]) [7,6,6,6,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode64x225 : Both (rowsShape [7,6,6,6,5,3,2,2,1,1]) (six 8 8 8 8 6 1) := by
  have E := six_join (w:=[7,6,6,6,5,3,2,2,1,1]) sixNode64x224 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion64x97
  exact E

private theorem sixNode64x226 : Both (rowsShape [13,10,8,7,6,4,1]) (six 10 10 10 10 8 1) := by
  have E := six_join (w:=[13,10,8,7,6,4,1]) sixNode64x225 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion64x90
  exact E

private theorem sixNode64x227 : Both (rowsShape [13,10,8,7,6,6,4,2,2,1]) (six 12 12 12 12 10 1) := by
  have E := six_join (w:=[13,10,8,7,6,6,4,2,2,1]) sixNode64x226 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion64x91
  exact E

private theorem sixPath64x55 : Both (rowsShape (finiteSourceRows 54)) (six 13 13 13 13 11 1) := by
  have E := six_join (w:=(finiteSourceRows 54)) sixNode64x227 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion64x92
  exact E

theorem sixEx64_valid : ∀ x ∈ sixEx64, SixLabel.valid 54 x := by
  simp only [sixEx64,List.forall_mem_cons]
  exact ⟨sixPath64x0,
    sixPath64x1,
    sixPath64x2,
    sixPath64x3,
    sixPath64x4,
    sixPath64x5,
    sixPath64x6,
    sixPath64x7,
    sixPath64x8,
    sixPath64x9,
    sixPath64x10,
    sixPath64x11,
    sixPath64x12,
    sixPath64x13,
    sixPath64x14,
    sixPath64x15,
    sixPath64x16,
    sixPath64x17,
    sixPath64x18,
    sixPath64x19,
    sixPath64x20,
    sixPath64x21,
    sixPath64x22,
    sixPath64x23,
    sixPath64x24,
    sixPath64x25,
    sixPath64x26,
    sixPath64x27,
    sixPath64x28,
    sixPath64x29,
    sixPath64x30,
    sixPath64x31,
    sixPath64x32,
    sixPath64x33,
    sixPath64x34,
    sixPath64x35,
    sixPath64x36,
    sixPath64x37,
    sixPath64x38,
    sixPath64x39,
    sixPath64x40,
    sixPath64x41,
    sixPath64x42,
    sixPath64x43,
    sixPath64x44,
    sixPath64x45,
    sixPath64x46,
    sixPath64x47,
    sixPath64x48,
    sixPath64x49,
    sixPath64x50,
    sixPath64x51,
    sixPath64x52,
    sixPath64x53,
    sixPath64x54,
    sixPath64x55,by simp⟩

#print axioms sixEx64_valid
end
end KiwiLean.S0047.FiniteCore
