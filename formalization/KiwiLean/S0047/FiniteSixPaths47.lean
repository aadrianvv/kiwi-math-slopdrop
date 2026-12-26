import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion46
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Low
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 47. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion47x0 : ([4,3,3,1]++[3,2,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x0 : Both (rowsShape [7,5,4,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x0
  exact E

private theorem sixMotion47x1 : ([7,5,4,1]++[4,4,4]).Perm [7,6,6,6,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,4]) [7,6,6,6,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x1 : Both (rowsShape [7,6,6,6,2,1,1]) (six 5 5 5 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,2,1,1]) sixNode47x0 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x1
  exact E

private theorem sixMotion47x2 : ([7,6,6,6,2,1,1]++[5,4,3]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,2,1,1]++[5,4,3]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x2 : Both (rowsShape [10,8,7,6,5,4,1]) (six 7 7 7 7 7 6) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion47x2
  exact E

private theorem sixMotion47x3 : ([10,8,7,6,5,4,1]++[3,2,1]).Perm (finiteSourceRows 37) ∨ ConjugateTable ([10,8,7,6,5,4,1]++[3,2,1]) (finiteSourceRows 37) :=
  by decide +kernel

private theorem sixPath47x0 : Both (rowsShape (finiteSourceRows 37)) (six 8 8 8 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x3 : Both (rowsShape [7,5,4,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_1x3_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x0
  exact E

private theorem sixNode47x4 : Both (rowsShape [7,6,6,6,2,1,1]) (six 6 5 5 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,2,1,1]) sixNode47x3 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x1
  exact E

private theorem sixNode47x5 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 7 7 7 6 6) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x4 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion47x2
  exact E

private theorem sixPath47x1 : Both (rowsShape (finiteSourceRows 37)) (six 9 8 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x4 : ([4,3,3,2]++[3,1,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,3,2]++[3,1,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x6 : Both (rowsShape [7,5,4,1]) (six 4 3 3 3 3 1) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_2x3_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x4
  exact E

private theorem sixNode47x7 : Both (rowsShape [7,6,6,6,2,1,1]) (six 6 5 5 5 5 3) := by
  have E := six_join (w:=[7,6,6,6,2,1,1]) sixNode47x6 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x1
  exact E

private theorem sixNode47x8 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 7 7 7 7 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x7 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion47x2
  exact E

private theorem sixPath47x2 : Both (rowsShape (finiteSourceRows 37)) (six 9 8 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x5 : ([4,3,1]++[3,3,3]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,1]++[3,3,3]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x9 : Both (rowsShape [6,5,5,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion47x5
  exact E

private theorem sixMotion47x6 : ([6,5,5,1]++[4,4,4]).Perm [7,6,6,6,3,1] ∨ ConjugateTable ([6,5,5,1]++[4,4,4]) [7,6,6,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x10 : Both (rowsShape [7,6,6,6,3,1]) (six 6 6 5 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,3,1]) sixNode47x9 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x6
  exact E

private theorem sixMotion47x7 : ([7,6,6,6,3,1]++[5,4,2,1]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,3,1]++[5,4,2,1]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x11 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 7 6 6 6) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x10 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion47x7
  exact E

private theorem sixPath47x3 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x8 : ([4,3,3,1]++[4,4,4]).Perm [7,6,6,4] ∨ ConjugateTable ([4,3,3,1]++[4,4,4]) [7,6,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x12 : Both (rowsShape [7,6,6,4]) (six 4 4 4 4 4 3) := by
  have E := six_join (w:=[7,6,6,4]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x8
  exact E

private theorem sixMotion47x9 : ([7,6,6,4]++[6,5,1]).Perm [7,6,6,6,5,4,1] ∨ ConjugateTable ([7,6,6,4]++[6,5,1]) [7,6,6,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x13 : Both (rowsShape [7,6,6,6,5,4,1]) (six 7 7 6 6 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x12 ⟨true,sixAtom6_5_1x3_3_2_2_1_1 true⟩ (by decide) sixMotion47x9
  exact E

private theorem sixMotion47x10 : ([7,6,6,6,5,4,1]++[3,2,1]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,5,4,1]++[3,2,1]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x14 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 7 7 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x4 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 8 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x11 : ([3,3,1,1]++[3,2,1]).Perm [7,4,3] ∨ ConjugateTable ([3,3,1,1]++[3,2,1]) [7,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x15 : Both (rowsShape [7,4,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[7,4,3]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x11
  exact E

private theorem sixMotion47x12 : ([7,4,3]++[5,4,1,1]).Perm [7,5,4,4,3,1,1] ∨ ConjugateTable ([7,4,3]++[5,4,1,1]) [7,5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x16 : Both (rowsShape [7,5,4,4,3,1,1]) (six 5 5 4 4 4 3) := by
  have E := six_join (w:=[7,5,4,4,3,1,1]) sixNode47x15 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x12
  exact E

private theorem sixMotion47x13 : ([7,5,4,4,3,1,1]++[5,4,2]).Perm [10,8,7,6,3,1,1] ∨ ConjugateTable ([7,5,4,4,3,1,1]++[5,4,2]) [10,8,7,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x17 : Both (rowsShape [10,8,7,6,3,1,1]) (six 7 7 6 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,3,1,1]) sixNode47x16 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x13
  exact E

private theorem sixMotion47x14 : ([10,8,7,6,3,1,1]++[5,4,2]).Perm (finiteSourceRows 37) ∨ ConjugateTable ([10,8,7,6,3,1,1]++[5,4,2]) (finiteSourceRows 37) :=
  by decide +kernel

private theorem sixPath47x5 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x17 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x14
  exact E

private theorem sixNode47x18 : Both (rowsShape [7,6,6,6,5,4,1]) (six 7 7 7 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x12 sixAtom6_5_1x3_3_3_1_1_1 (by decide) sixMotion47x9
  exact E

private theorem sixNode47x19 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 6 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x6 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x15 : ([5,3,3,1]++[4,4,4]).Perm [7,6,6,4,1] ∨ ConjugateTable ([5,3,3,1]++[4,4,4]) [7,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x20 : Both (rowsShape [7,6,6,4,1]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,4,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x15
  exact E

private theorem sixMotion47x16 : ([7,6,6,4,1]++[6,5]).Perm [7,6,6,6,5,4,1] ∨ ConjugateTable ([7,6,6,4,1]++[6,5]) [7,6,6,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x21 : Both (rowsShape [7,6,6,6,5,4,1]) (six 7 7 7 6 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x20 sixAtom6_5x3_3_3_2 (by decide) sixMotion47x16
  exact E

private theorem sixNode47x22 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 7 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x7 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x17 : ([4,4,2,1]++[4,4,1]).Perm [7,5,4,4] ∨ ConjugateTable ([4,4,2,1]++[4,4,1]) [7,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x23 : Both (rowsShape [7,5,4,4]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x17
  exact E

private theorem sixMotion47x18 : ([7,5,4,4]++[5,4,1]).Perm [7,6,6,6,3,1,1] ∨ ConjugateTable ([7,5,4,4]++[5,4,1]) [7,6,6,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x24 : Both (rowsShape [7,6,6,6,3,1,1]) (six 6 6 6 5 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x23 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixMotion47x19 : ([7,6,6,6,3,1,1]++[5,4,2]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,3,1,1]++[5,4,2]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x25 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 7 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x24 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x8 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x26 : Both (rowsShape [7,6,6,6,3,1,1]) (six 6 6 6 5 5 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x23 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x27 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 7 7 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x26 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x9 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x20 : ([4,4,2,1]++[4,4,2]).Perm [7,6,4,4] ∨ ConjugateTable ([4,4,2,1]++[4,4,2]) [7,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x28 : Both (rowsShape [7,6,4,4]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[7,6,4,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x20
  exact E

private theorem sixMotion47x21 : ([7,6,4,4]++[5,4,1]).Perm [7,6,6,6,3,2,1] ∨ ConjugateTable ([7,6,4,4]++[5,4,1]) [7,6,6,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x29 : Both (rowsShape [7,6,6,6,3,2,1]) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x28 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x21
  exact E

private theorem sixMotion47x22 : ([7,6,6,6,3,2,1]++[5,4,1]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,3,2,1]++[5,4,1]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x30 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 8 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x29 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x10 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 9 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x31 : Both (rowsShape [7,5,4,4]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion47x17
  exact E

private theorem sixNode47x32 : Both (rowsShape [7,6,6,6,3,1,1]) (six 6 6 6 6 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x31 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x33 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 8 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x32 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x11 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 9 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x34 : Both (rowsShape [7,6,6,6,3,1,1]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x31 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x35 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 8 7 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x34 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x12 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 9 8 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x36 : Both (rowsShape [7,6,4,4]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[7,6,4,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x20
  exact E

private theorem sixNode47x37 : Both (rowsShape [7,6,6,6,3,2,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x36 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x38 : Both (rowsShape [10,8,7,6,5,4,1]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x37 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x13 : Both (rowsShape (finiteSourceRows 37)) (six 9 9 9 9 9 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x23 : ([4,3,3]++[3,3,1]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,3]++[3,3,1]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x39 : Both (rowsShape [6,5,5,1]) (six 5 3 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion47x23
  exact E

private theorem sixNode47x40 : Both (rowsShape [7,6,6,6,3,1]) (six 7 5 5 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,3,1]) sixNode47x39 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x6
  exact E

private theorem sixNode47x41 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 7 7 6 6 6) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x40 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion47x7
  exact E

private theorem sixPath47x14 : Both (rowsShape (finiteSourceRows 37)) (six 10 8 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x24 : ([4,4,3,1]++[4,4,4]).Perm [7,6,6,5] ∨ ConjugateTable ([4,4,3,1]++[4,4,4]) [7,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x42 : Both (rowsShape [7,6,6,5]) (six 5 4 4 4 4 3) := by
  have E := six_join (w:=[7,6,6,5]) sixAtom4_4_3_1x3_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x24
  exact E

private theorem sixMotion47x25 : ([7,6,6,5]++[6,4,1]).Perm [7,6,6,6,5,4,1] ∨ ConjugateTable ([7,6,6,5]++[6,4,1]) [7,6,6,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x43 : Both (rowsShape [7,6,6,6,5,4,1]) (six 8 6 6 6 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x42 sixAtom6_4_1x3_2_2_2_1_1 (by decide) sixMotion47x25
  exact E

private theorem sixNode47x44 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 7 7 7 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x15 : Both (rowsShape (finiteSourceRows 37)) (six 10 8 8 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x26 : ([4,3,3,1]++[3,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x45 : Both (rowsShape [7,5,5,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion47x26
  exact E

private theorem sixMotion47x27 : ([7,5,5,1]++[4,2,1]).Perm [7,5,4,4,3,1,1] ∨ ConjugateTable ([7,5,5,1]++[4,2,1]) [7,5,4,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x46 : Both (rowsShape [7,5,4,4,3,1,1]) (six 6 4 4 4 4 3) := by
  have E := six_join (w:=[7,5,4,4,3,1,1]) sixNode47x45 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion47x27
  exact E

private theorem sixNode47x47 : Both (rowsShape [10,8,7,6,3,1,1]) (six 8 6 6 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,3,1,1]) sixNode47x46 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x13
  exact E

private theorem sixPath47x16 : Both (rowsShape (finiteSourceRows 37)) (six 10 8 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x47 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x14
  exact E

private theorem sixNode47x48 : Both (rowsShape [6,5,5,1]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion47x23
  exact E

private theorem sixNode47x49 : Both (rowsShape [7,6,6,6,3,1]) (six 7 6 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,3,1]) sixNode47x48 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x6
  exact E

private theorem sixNode47x50 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 6 6 6 6) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x49 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion47x7
  exact E

private theorem sixPath47x17 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x51 : Both (rowsShape [7,6,6,6,5,4,1]) (six 8 7 6 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x42 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x52 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 7 6 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x18 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 8 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x28 : ([4,4,4]++[1]).Perm [4,4,4,1] ∨ ConjugateTable ([4,4,4]++[1]) [4,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x53 : Both (rowsShape [4,4,4,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom1x1 (by decide) sixMotion47x28
  exact E

private theorem sixMotion47x29 : ([4,4,4,1]++[4,4,4]).Perm [7,6,6,6] ∨ ConjugateTable ([4,4,4,1]++[4,4,4]) [7,6,6,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x54 : Both (rowsShape [7,6,6,6]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[7,6,6,6]) sixNode47x53 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x29
  exact E

private theorem sixMotion47x30 : ([7,6,6,6]++[5,4,1]).Perm [7,6,6,6,5,4,1] ∨ ConjugateTable ([7,6,6,6]++[5,4,1]) [7,6,6,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x55 : Both (rowsShape [7,6,6,6,5,4,1]) (six 8 7 6 6 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x54 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x56 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 7 7 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x19 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x57 : Both (rowsShape [7,5,4,4]) (six 5 4 3 3 3 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion47x17
  exact E

private theorem sixNode47x58 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 6 5 5 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x57 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x59 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 7 7 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x58 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x20 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 8 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x60 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 6 5 5 5 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x57 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x61 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 7 7 7 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x60 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x21 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 8 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x31 : ([4,4,3]++[4,4,4]).Perm [6,6,6,5] ∨ ConjugateTable ([4,4,3]++[4,4,4]) [6,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x62 : Both (rowsShape [6,6,6,5]) (six 5 4 4 4 3 3) := by
  have E := six_join (w:=[6,6,6,5]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x31
  exact E

private theorem sixMotion47x32 : ([6,6,6,5]++[7,4,1]).Perm [7,6,6,6,5,4,1] ∨ ConjugateTable ([6,6,6,5]++[7,4,1]) [7,6,6,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x63 : Both (rowsShape [7,6,6,6,5,4,1]) (six 8 7 7 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x62 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion47x32
  exact E

private theorem sixNode47x64 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 8 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x22 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x33 : ([3,3,3,1]++[3,3,3]).Perm [7,6,6] ∨ ConjugateTable ([3,3,3,1]++[3,3,3]) [7,6,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x65 : Both (rowsShape [7,6,6]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,6]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion47x33
  exact E

private theorem sixMotion47x34 : ([7,6,6]++[6,3,1,1]).Perm [7,6,6,6,3,1,1] ∨ ConjugateTable ([7,6,6]++[6,3,1,1]) [7,6,6,6,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x66 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 6 6 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x65 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x34
  exact E

private theorem sixNode47x67 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 8 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x66 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x23 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x35 : ([4,4,2]++[4,4,1,1]).Perm [7,5,4,4] ∨ ConjugateTable ([4,4,2]++[4,4,1,1]) [7,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x68 : Both (rowsShape [7,5,4,4]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion47x35
  exact E

private theorem sixNode47x69 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 6 6 5 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x68 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x70 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 8 7 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x69 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x24 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x71 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 6 6 5 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x68 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x72 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 8 7 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x71 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x25 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x73 : Both (rowsShape [7,5,4,4]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion47x35
  exact E

private theorem sixNode47x74 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x73 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x75 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 8 8 7 7 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x74 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x26 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x36 : ([4,3,2,1]++[3,2,2]).Perm [7,6,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x76 : Both (rowsShape [7,6,3,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2_2x2_1_1_1_1_1 (by decide) sixMotion47x36
  exact E

private theorem sixMotion47x37 : ([7,6,3,1]++[4,4,2]).Perm [7,6,4,4,3,2,1] ∨ ConjugateTable ([7,6,3,1]++[4,4,2]) [7,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x77 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x76 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixMotion47x38 : ([7,6,4,4,3,2,1]++[5,4,1]).Perm [10,8,7,6,3,2,1] ∨ ConjugateTable ([7,6,4,4,3,2,1]++[5,4,1]) [10,8,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x78 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x77 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixMotion47x39 : ([10,8,7,6,3,2,1]++[5,4,1]).Perm (finiteSourceRows 37) ∨ ConjugateTable ([10,8,7,6,3,2,1]++[5,4,1]) (finiteSourceRows 37) :=
  by decide +kernel

private theorem sixPath47x27 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 9 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x78 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x28 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 9 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x78 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x79 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 7 7 7 5 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x77 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x29 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 9 7 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x79 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x80 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 5 5 5 4 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x76 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x81 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 7 7 7 6 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x80 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x30 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 9 8 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x81 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x40 : ([4,4,2,1]++[4,4,3]).Perm [7,6,5,4] ∨ ConjugateTable ([4,4,2,1]++[4,4,3]) [7,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x82 : Both (rowsShape [7,6,5,4]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[7,6,5,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x3_2_2_2_2 (by decide) sixMotion47x40
  exact E

private theorem sixMotion47x41 : ([7,6,5,4]++[4,4,2]).Perm [7,7,6,6,3,2,1] ∨ ConjugateTable ([7,6,5,4]++[4,4,2]) [7,7,6,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x83 : Both (rowsShape [7,7,6,6,3,2,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[7,7,6,6,3,2,1]) sixNode47x82 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x41
  exact E

private theorem sixMotion47x42 : ([7,7,6,6,3,2,1]++[5,4,1]).Perm [10,8,7,6,5,4,2] ∨ ConjugateTable ([7,7,6,6,3,2,1]++[5,4,1]) [10,8,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x84 : Both (rowsShape [10,8,7,6,5,4,2]) (six 9 8 8 8 8 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x83 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x42
  exact E

private theorem sixMotion47x43 : ([10,8,7,6,5,4,2]++[3,1,1]).Perm (finiteSourceRows 37) ∨ ConjugateTable ([10,8,7,6,5,4,2]++[3,1,1]) (finiteSourceRows 37) :=
  by decide +kernel

private theorem sixPath47x31 : Both (rowsShape (finiteSourceRows 37)) (six 10 9 9 9 9 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x84 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixNode47x85 : Both (rowsShape [7,6,6,6,5,4,1]) (six 8 8 5 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x12 ⟨true,sixAtom6_5_1x4_4_1_1_1_1 true⟩ (by decide) sixMotion47x9
  exact E

private theorem sixNode47x86 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 6 6 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x32 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x87 : Both (rowsShape [7,6,6,4]) (six 5 5 4 3 3 3) := by
  have E := six_join (w:=[7,6,6,4]) sixAtom4_3_3_1x3_3_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x8
  exact E

private theorem sixNode47x88 : Both (rowsShape [7,6,6,6,5,4,1]) (six 8 8 6 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x87 ⟨true,sixAtom6_5_1x3_3_2_2_1_1 true⟩ (by decide) sixMotion47x9
  exact E

private theorem sixNode47x89 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 7 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x33 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 8 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x90 : Both (rowsShape [7,6,6]) (six 5 5 3 2 2 2) := by
  have E := six_join (w:=[7,6,6]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion47x33
  exact E

private theorem sixNode47x91 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 7 5 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x90 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x34
  exact E

private theorem sixNode47x92 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 7 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x91 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x34 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 8 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x44 : ([4,4,1,1]++[4,4,2]).Perm [7,5,4,4] ∨ ConjugateTable ([4,4,1,1]++[4,4,2]) [7,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x93 : Both (rowsShape [7,5,4,4]) (six 5 5 3 3 2 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x44
  exact E

private theorem sixNode47x94 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 7 5 5 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x93 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x95 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 7 7 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x94 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x35 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 8 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x96 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 7 5 5 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x93 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x97 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 7 7 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x96 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x36 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 8 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x97 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x98 : Both (rowsShape [7,5,4,4]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x44
  exact E

private theorem sixNode47x99 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 7 5 5 5 1) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x98 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x100 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 7 7 7 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x99 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x37 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 8 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x101 : Both (rowsShape [6,6,6,5]) (six 5 5 4 3 3 3) := by
  have E := six_join (w:=[6,6,6,5]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x31
  exact E

private theorem sixNode47x102 : Both (rowsShape [7,6,6,6,5,4,1]) (six 8 8 7 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x101 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion47x32
  exact E

private theorem sixNode47x103 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 8 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x38 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x104 : Both (rowsShape [7,5,4,4]) (six 5 5 4 2 2 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x3_3_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x17
  exact E

private theorem sixNode47x105 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 7 6 4 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x104 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x106 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 8 6 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x105 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x39 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x107 : Both (rowsShape [7,6,6,6,3,1,1]) (six 7 7 6 4 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x104 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x108 : Both (rowsShape [10,8,7,6,5,4,1]) (six 9 9 8 6 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x107 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x40 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x45 : ([3,2,2,1]++[4,3,2]).Perm [7,6,3,1] ∨ ConjugateTable ([3,2,2,1]++[4,3,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x109 : Both (rowsShape [7,6,3,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom3_2_2_1x2_2_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion47x45
  exact E

private theorem sixNode47x110 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x109 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x111 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 7 6 4 4) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x110 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x41 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x111 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x42 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x111 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x112 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 7 6 5 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x110 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x43 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x112 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x113 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 5 4 4 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x109 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x114 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 7 6 6 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x113 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x44 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x114 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x115 : Both (rowsShape [7,6,3,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion47x45
  exact E

private theorem sixNode47x116 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 5 5 3 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x115 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x117 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 7 7 4 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x116 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x45 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 9 5 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x117 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x46 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 9 6 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x117 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x118 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 7 7 5 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x116 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x47 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 9 7 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x118 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x119 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 5 5 4 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x115 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x120 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 7 7 6 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x119 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x48 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 9 9 8 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x120 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x46 : ([4,3,2]++[3,3,3]).Perm [6,6,5,1] ∨ ConjugateTable ([4,3,2]++[3,3,3]) [6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x121 : Both (rowsShape [6,6,5,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion47x46
  exact E

private theorem sixMotion47x47 : ([6,6,5,1]++[5,3,1]).Perm [7,5,5,4,4,2] ∨ ConjugateTable ([6,6,5,1]++[5,3,1]) [7,5,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x122 : Both (rowsShape [7,5,5,4,4,2]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[7,5,5,4,4,2]) sixNode47x121 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion47x47
  exact E

private theorem sixMotion47x48 : ([7,5,5,4,4,2]++[4,3,1,1]).Perm [10,8,7,6,3,1,1] ∨ ConjugateTable ([7,5,5,4,4,2]++[4,3,1,1]) [10,8,7,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x123 : Both (rowsShape [10,8,7,6,3,1,1]) (six 8 8 8 4 4 4) := by
  have E := six_join (w:=[10,8,7,6,3,1,1]) sixNode47x122 ⟨true,sixAtom4_3_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion47x48
  exact E

private theorem sixPath47x49 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x123 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x14
  exact E

private theorem sixMotion47x49 : ([4,2,2,1]++[4,3,2]).Perm [7,6,3,2] ∨ ConjugateTable ([4,2,2,1]++[4,3,2]) [7,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x124 : Both (rowsShape [7,6,3,2]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,3,2]) sixAtom4_2_2_1x2_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion47x49
  exact E

private theorem sixMotion47x50 : ([7,6,3,2]++[4,4,1]).Perm [7,6,4,4,3,2,1] ∨ ConjugateTable ([7,6,3,2]++[4,4,1]) [7,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x125 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x124 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x50
  exact E

private theorem sixNode47x126 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 5 4 4) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x125 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x50 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x126 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x51 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x126 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x127 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 5 5 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x125 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x52 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x127 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x51 : ([4,2,2,1]++[3,3,2]).Perm [7,6,3,1] ∨ ConjugateTable ([4,2,2,1]++[3,3,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x128 : Both (rowsShape [7,6,3,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion47x51
  exact E

private theorem sixNode47x129 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 6 4 3 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x128 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x130 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 6 4 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x129 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x53 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 8 5 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x130 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x54 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 8 6 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x130 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x131 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 6 5 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x129 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x55 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 8 7 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x131 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x132 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 6 4 4 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x128 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x133 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 6 6 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x132 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x56 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 8 8 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x133 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x134 : Both (rowsShape [7,6,3,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion47x51
  exact E

private theorem sixNode47x135 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 6 5 2 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x134 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x136 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 7 3 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x135 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x57 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 9 4 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x136 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x58 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 9 5 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x136 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x137 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 7 4 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x135 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x59 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 9 6 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x137 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x138 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x134 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x139 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 7 5 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x138 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x60 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 9 7 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x139 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x52 : ([4,3,2,1]++[4,2,2]).Perm [7,6,3,2] ∨ ConjugateTable ([4,3,2,1]++[4,2,2]) [7,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x140 : Both (rowsShape [7,6,3,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,3,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_2_2x2_2_2_2 (by decide) sixMotion47x52
  exact E

private theorem sixNode47x141 : Both (rowsShape [7,6,4,4,3,2,1]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x140 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion47x50
  exact E

private theorem sixNode47x142 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 8 3 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x141 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x61 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 10 4 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x142 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x62 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 10 5 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x142 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x143 : Both (rowsShape [10,8,7,6,3,2,1]) (six 8 8 8 8 4 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x141 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x63 : Both (rowsShape (finiteSourceRows 37)) (six 10 10 10 10 6 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x143 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x144 : Both (rowsShape [6,5,5,1]) (six 6 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion47x23
  exact E

private theorem sixNode47x145 : Both (rowsShape [7,6,6,6,3,1]) (six 8 5 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,3,1]) sixNode47x144 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x6
  exact E

private theorem sixNode47x146 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 7 6 6 6 6) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x145 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion47x7
  exact E

private theorem sixPath47x64 : Both (rowsShape (finiteSourceRows 37)) (six 11 8 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x147 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 6 6 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x42 ⟨true,sixAtom6_4_1x4_2_2_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x148 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 7 7 6 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x65 : Both (rowsShape (finiteSourceRows 37)) (six 11 8 8 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x53 : ([6,6,6,5]++[6,4,1]).Perm [7,6,6,6,5,4] ∨ ConjugateTable ([6,6,6,5]++[6,4,1]) [7,6,6,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x149 : Both (rowsShape [7,6,6,6,5,4]) (six 8 6 6 6 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4]) sixNode47x62 sixAtom6_4_1x3_2_2_2_1_1 (by decide) sixMotion47x53
  exact E

private theorem sixMotion47x54 : ([7,6,6,6,5,4]++[1]).Perm [7,6,6,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,5,4]++[1]) [7,6,6,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x150 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 6 6 6 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x149 sixAtom1x1 (by decide) sixMotion47x54
  exact E

private theorem sixNode47x151 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 7 7 7 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x150 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x66 : Both (rowsShape (finiteSourceRows 37)) (six 11 8 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x152 : Both (rowsShape [7,5,4,4]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion47x17
  exact E

private theorem sixNode47x153 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 5 5 5 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x152 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x154 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 7 7 7 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x153 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x67 : Both (rowsShape (finiteSourceRows 37)) (six 11 8 8 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x154 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x155 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 5 5 5 5 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x152 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x156 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 7 7 7 7 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x155 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x68 : Both (rowsShape (finiteSourceRows 37)) (six 11 8 8 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x157 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 7 5 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x42 ⟨true,sixAtom6_4_1x4_3_1_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x158 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 6 6 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x157 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x69 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x159 : Both (rowsShape [4,4,4,1]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_4_4x4_3_2_1_1_1 sixAtom1x1 (by decide) sixMotion47x28
  exact E

private theorem sixNode47x160 : Both (rowsShape [7,6,6,6]) (six 7 5 4 3 3 3) := by
  have E := six_join (w:=[7,6,6,6]) sixNode47x159 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x29
  exact E

private theorem sixNode47x161 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 7 6 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x160 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x162 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 7 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x70 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 8 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x163 : Both (rowsShape [7,6,6]) (six 6 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,6]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion47x33
  exact E

private theorem sixNode47x164 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 6 5 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x163 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x34
  exact E

private theorem sixNode47x165 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 7 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x164 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x71 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 8 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x166 : Both (rowsShape [7,5,4,4]) (six 6 4 3 3 2 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion47x35
  exact E

private theorem sixNode47x167 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 6 5 5 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x166 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x168 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 7 7 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x167 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x72 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 8 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x168 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x169 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 6 5 5 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x166 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x170 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 7 7 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x169 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x73 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 8 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x171 : Both (rowsShape [7,5,4,4]) (six 6 4 3 3 3 1) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion47x35
  exact E

private theorem sixNode47x172 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 6 5 5 5 1) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x171 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x173 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 7 7 7 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x172 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x74 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 8 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x173 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x174 : Both (rowsShape [6,6,6,5]) (six 6 4 4 3 3 3) := by
  have E := six_join (w:=[6,6,6,5]) sixAtom4_4_3x4_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x31
  exact E

private theorem sixNode47x175 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 7 7 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x174 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion47x32
  exact E

private theorem sixNode47x176 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 8 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x175 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x75 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x176 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x177 : Both (rowsShape [7,5,4,4]) (six 6 4 4 2 2 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x4_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x17
  exact E

private theorem sixNode47x178 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 6 6 4 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x177 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x179 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 8 6 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x178 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x76 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x179 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x180 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 6 6 4 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x177 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x181 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 8 6 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x180 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x77 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x55 : ([4,4,2]++[1]).Perm [4,4,2,1] ∨ ConjugateTable ([4,4,2]++[1]) [4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x182 : Both (rowsShape [4,4,2,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion47x55
  exact E

private theorem sixNode47x183 : Both (rowsShape [7,6,4,4]) (six 6 4 4 3 2 2) := by
  have E := six_join (w:=[7,6,4,4]) sixNode47x182 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x20
  exact E

private theorem sixNode47x184 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 6 6 5 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x183 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x185 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 8 7 4 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x184 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x78 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x185 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x186 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 8 7 5 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x184 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x79 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x186 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x187 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 6 6 5 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x183 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x188 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 8 7 6 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x187 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x80 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x188 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x189 : Both (rowsShape [7,6,4,4]) (six 6 4 4 3 3 1) := by
  have E := six_join (w:=[7,6,4,4]) sixNode47x182 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x20
  exact E

private theorem sixNode47x190 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 6 6 5 5 1) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x189 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x191 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 8 8 7 7 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x190 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x81 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x191 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x192 : Both (rowsShape [7,6,3,1]) (six 5 3 3 3 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2_2x3_1_1_1_1 (by decide) sixMotion47x36
  exact E

private theorem sixNode47x193 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 5 5 5 3 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x192 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x194 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 7 7 7 4 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x193 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x82 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 9 5 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x194 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x83 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 9 6 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x194 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x195 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 7 7 7 5 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x193 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x84 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 9 7 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x195 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x196 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 5 5 5 4 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x192 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x197 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 7 7 7 6 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x196 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x85 : Both (rowsShape (finiteSourceRows 37)) (six 11 9 9 9 8 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x197 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x198 : Both (rowsShape [4,4,4,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom1x1 (by decide) sixMotion47x28
  exact E

private theorem sixNode47x199 : Both (rowsShape [7,6,6,6]) (six 7 6 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,6]) sixNode47x198 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x29
  exact E

private theorem sixNode47x200 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 8 5 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x199 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x201 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 6 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x86 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x202 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 7 4 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x57 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x203 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 6 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x202 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x87 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x203 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x204 : Both (rowsShape [6,6,6,5]) (six 6 5 3 3 3 3) := by
  have E := six_join (w:=[6,6,6,5]) sixAtom4_4_3x4_3_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x31
  exact E

private theorem sixNode47x205 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 8 6 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x204 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion47x32
  exact E

private theorem sixNode47x206 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 7 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x88 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 8 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x207 : Both (rowsShape [7,6,3,1]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_1x3_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion47x51
  exact E

private theorem sixNode47x208 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 6 4 4 3 3) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x207 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x209 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 6 6 4 4) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x208 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x89 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 8 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x209 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x90 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 8 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x209 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x210 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 6 6 5 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x208 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x91 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 8 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x210 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x211 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 6 4 4 4 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x207 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x212 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 6 6 6 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x211 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x92 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 8 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x212 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x56 : ([4,3,1]++[4,2,1]).Perm [4,4,3,2,1,1] ∨ ConjugateTable ([4,3,1]++[4,2,1]) [4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x213 : Both (rowsShape [4,4,3,2,1,1]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[4,4,3,2,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion47x56
  exact E

private theorem sixMotion47x57 : ([4,4,3,2,1,1]++[4,4]).Perm [4,4,4,4,3,2,1,1] ∨ ConjugateTable ([4,4,3,2,1,1]++[4,4]) [4,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x214 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 6 5 4 4 2 2) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode47x213 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x57
  exact E

private theorem sixMotion47x58 : ([4,4,4,4,3,2,1,1]++[4,4]).Perm [10,8,7,6] ∨ ConjugateTable ([4,4,4,4,3,2,1,1]++[4,4]) [10,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x215 : Both (rowsShape [10,8,7,6]) (six 8 7 6 6 2 2) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x214 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x58
  exact E

private theorem sixMotion47x59 : ([10,8,7,6]++[5,4,1]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([10,8,7,6]++[5,4,1]) [10,8,7,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x216 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 8 8 3 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x215 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x93 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 9 9 4 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x216 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x217 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 8 8 4 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x215 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x94 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 9 9 5 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x217 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x60 : ([4,3,1]++[3,2]).Perm [5,4,3,1] ∨ ConjugateTable ([4,3,1]++[3,2]) [5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x218 : Both (rowsShape [5,4,3,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion47x60
  exact E

private theorem sixMotion47x61 : ([5,4,3,1]++[4,4,2]).Perm [7,6,5,4,1] ∨ ConjugateTable ([5,4,3,1]++[4,4,2]) [7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x219 : Both (rowsShape [7,6,5,4,1]) (six 6 5 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,4,1]) sixNode47x218 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x61
  exact E

private theorem sixMotion47x62 : ([7,6,5,4,1]++[4,4]).Perm [7,6,6,6,3,2,1] ∨ ConjugateTable ([7,6,5,4,1]++[4,4]) [7,6,6,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x220 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 7 6 6 3 1) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x219 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x62
  exact E

private theorem sixNode47x221 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 8 8 5 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x220 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x95 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 9 9 6 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x221 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x63 : ([4,3,1]++[3,2]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,1]++[3,2]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x222 : Both (rowsShape [4,3,3,2,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion47x63
  exact E

private theorem sixMotion47x64 : ([4,3,3,2,1]++[2,2]).Perm [7,6,3,1] ∨ ConjugateTable ([4,3,3,2,1]++[2,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x223 : Both (rowsShape [7,6,3,1]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[7,6,3,1]) sixNode47x222 sixAtom2_2x1_1_1_1 (by decide) sixMotion47x64
  exact E

private theorem sixNode47x224 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 6 5 5 3 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x223 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x225 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 7 7 5 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x224 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x96 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 9 9 7 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x225 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x65 : ([3,3,3,1]++[4,3,2]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,3,1]++[4,3,2]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x226 : Both (rowsShape [7,6,5,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion47x65
  exact E

private theorem sixMotion47x66 : ([7,6,5,1]++[4,3,2]).Perm [7,6,5,4,3,2,1] ∨ ConjugateTable ([7,6,5,1]++[4,3,2]) [7,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x227 : Both (rowsShape [7,6,5,4,3,2,1]) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=[7,6,5,4,3,2,1]) sixNode47x226 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion47x66
  exact E

private theorem sixMotion47x67 : ([7,6,5,4,3,2,1]++[4,4,1]).Perm [10,8,7,6,3,2,1] ∨ ConjugateTable ([7,6,5,4,3,2,1]++[4,4,1]) [10,8,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x228 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 8 4 4 4) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x227 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x67
  exact E

private theorem sixPath47x97 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x228 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x98 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x228 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x68 : ([4,4,2]++[3,2,2,1]).Perm [7,6,3,2] ∨ ConjugateTable ([4,4,2]++[3,2,2,1]) [7,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x229 : Both (rowsShape [7,6,3,2]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,3,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom3_2_2_1x2_2_2_1_1 (by decide) sixMotion47x68
  exact E

private theorem sixNode47x230 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 6 6 3 3 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x229 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x50
  exact E

private theorem sixNode47x231 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 8 5 4 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x230 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x99 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x231 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x100 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x231 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x232 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 8 5 5 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x230 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x101 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x232 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x69 : ([4,4,2]++[2,1]).Perm [4,4,2,2,1] ∨ ConjugateTable ([4,4,2]++[2,1]) [4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x233 : Both (rowsShape [4,4,2,2,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,2,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion47x69
  exact E

private theorem sixMotion47x70 : ([4,4,2,2,1]++[4,4]).Perm [7,6,4,4] ∨ ConjugateTable ([4,4,2,2,1]++[4,4]) [7,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x234 : Both (rowsShape [7,6,4,4]) (six 6 5 5 3 1 1) := by
  have E := six_join (w:=[7,6,4,4]) sixNode47x233 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x70
  exact E

private theorem sixNode47x235 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 7 7 5 2 2) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x234 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x236 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 9 7 3 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x235 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x102 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 8 4 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x236 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x237 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 9 7 4 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x235 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x103 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 8 5 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x237 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x238 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 7 7 5 3 1) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x234 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x239 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 9 7 5 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x238 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x104 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 8 6 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x239 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x71 : ([4,3,3]++[2,1]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,3]++[2,1]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x240 : Both (rowsShape [4,3,3,2,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion47x71
  exact E

private theorem sixNode47x241 : Both (rowsShape [7,6,3,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[7,6,3,1]) sixNode47x240 sixAtom2_2x1_1_1_1 (by decide) sixMotion47x64
  exact E

private theorem sixNode47x242 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 6 6 4 3 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x241 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x243 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 8 6 5 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x242 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x105 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 8 7 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x243 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x72 : ([4,4,2]++[4,4]).Perm [4,4,4,4,2] ∨ ConjugateTable ([4,4,2]++[4,4]) [4,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x244 : Both (rowsShape [4,4,4,4,2]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x72
  exact E

private theorem sixMotion47x73 : ([4,4,4,4,2]++[4,4]).Perm [7,7,6,6] ∨ ConjugateTable ([4,4,4,4,2]++[4,4]) [7,7,6,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x245 : Both (rowsShape [7,7,6,6]) (six 7 6 6 5 1 1) := by
  have E := six_join (w:=[7,7,6,6]) sixNode47x244 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x73
  exact E

private theorem sixMotion47x74 : ([7,7,6,6]++[5,4,1]).Perm [7,6,6,6,5,4,2] ∨ ConjugateTable ([7,7,6,6]++[5,4,1]) [7,6,6,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x246 : Both (rowsShape [7,6,6,6,5,4,2]) (six 9 8 8 7 2 2) := by
  have E := six_join (w:=[7,6,6,6,5,4,2]) sixNode47x245 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x74
  exact E

private theorem sixMotion47x75 : ([7,6,6,6,5,4,2]++[3,1,1]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,5,4,2]++[3,1,1]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x247 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 9 8 3 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x246 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x75
  exact E

private theorem sixPath47x106 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 9 4 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x247 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x248 : Both (rowsShape [7,6,6,6,5,4,2]) (six 9 8 8 7 3 1) := by
  have E := six_join (w:=[7,6,6,6,5,4,2]) sixNode47x245 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x74
  exact E

private theorem sixNode47x249 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 9 9 8 4 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x248 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x75
  exact E

private theorem sixPath47x107 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 9 5 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x249 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x76 : ([4,3,3]++[2,2]).Perm [5,5,3,1] ∨ ConjugateTable ([4,3,3]++[2,2]) [5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x250 : Both (rowsShape [5,5,3,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion47x76
  exact E

private theorem sixMotion47x77 : ([5,5,3,1]++[4,4,2]).Perm [7,6,5,4,2] ∨ ConjugateTable ([5,5,3,1]++[4,4,2]) [7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x251 : Both (rowsShape [7,6,5,4,2]) (six 6 5 5 4 3 1) := by
  have E := six_join (w:=[7,6,5,4,2]) sixNode47x250 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x77
  exact E

private theorem sixMotion47x78 : ([7,6,5,4,2]++[4,4]).Perm [7,7,6,6,3,2,1] ∨ ConjugateTable ([7,6,5,4,2]++[4,4]) [7,7,6,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x252 : Both (rowsShape [7,7,6,6,3,2,1]) (six 8 7 7 6 3 1) := by
  have E := six_join (w:=[7,7,6,6,3,2,1]) sixNode47x251 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x78
  exact E

private theorem sixNode47x253 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 9 9 8 5 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x252 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x42
  exact E

private theorem sixPath47x108 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 9 6 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x253 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x79 : ([4,3,2,1]++[4,3,2]).Perm [7,6,4,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,2]) [7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x254 : Both (rowsShape [7,6,4,2]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,4,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_2x3_2_2_2 (by decide) sixMotion47x79
  exact E

private theorem sixMotion47x80 : ([7,6,4,2]++[4,3,1]).Perm [7,6,4,4,3,2,1] ∨ ConjugateTable ([7,6,4,2]++[4,3,1]) [7,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x255 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x254 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion47x80
  exact E

private theorem sixNode47x256 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 8 8 2 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x255 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x109 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 10 3 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x256 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x110 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 10 4 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x256 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x257 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 8 8 8 3 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x255 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x111 : Both (rowsShape (finiteSourceRows 37)) (six 11 10 10 10 5 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x257 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x258 : Both (rowsShape [7,6,6,5]) (six 6 6 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,5]) sixAtom4_4_3_1x4_4_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x24
  exact E

private theorem sixNode47x259 : Both (rowsShape [7,6,6,6,5,4,1]) (six 9 9 5 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x258 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x260 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 6 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x259 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x112 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x260 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x261 : Both (rowsShape [7,5,4,4]) (six 6 6 2 2 2 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_4_2x3_3_1_1_1_1 (by decide) sixMotion47x44
  exact E

private theorem sixNode47x262 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 8 4 4 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x261 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x263 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 6 6 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x262 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x113 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x263 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x264 : Both (rowsShape [7,6,6]) (six 6 6 2 2 2 1) := by
  have E := six_join (w:=[7,6,6]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_3x3_3_1_1_1 (by decide) sixMotion47x33
  exact E

private theorem sixNode47x265 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 8 4 4 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x264 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x34
  exact E

private theorem sixNode47x266 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 6 6 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x265 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x114 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x266 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x81 : ([4,2,2,2]++[3,3,1]).Perm [7,6,3,1] ∨ ConjugateTable ([4,2,2,2]++[3,3,1]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x267 : Both (rowsShape [7,6,3,1]) (six 5 5 2 2 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_2x3_3_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion47x81
  exact E

private theorem sixNode47x268 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 7 4 4 3 2) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x267 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x269 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 9 6 6 4 3) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x268 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x115 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 8 8 5 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x269 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixPath47x116 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 8 8 6 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x269 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x270 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 9 6 6 5 2) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x268 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x117 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 8 8 7 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x270 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x271 : Both (rowsShape [7,6,4,4,3,2,1]) (six 7 7 4 4 4 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x267 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x272 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 9 6 6 6 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x271 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x118 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 8 8 8 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x272 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x273 : Both (rowsShape [4,4,3,2,1,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[4,4,3,2,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion47x56
  exact E

private theorem sixNode47x274 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 6 6 4 4 2 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode47x273 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x57
  exact E

private theorem sixNode47x275 : Both (rowsShape [10,8,7,6]) (six 8 8 6 6 2 1) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x274 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x58
  exact E

private theorem sixNode47x276 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 8 8 3 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x275 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x119 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 9 9 4 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x276 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x277 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 8 8 4 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x275 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x120 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 9 9 5 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x277 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x278 : Both (rowsShape [5,5,3,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[5,5,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion47x76
  exact E

private theorem sixNode47x279 : Both (rowsShape [7,6,5,4,2]) (six 6 6 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,4,2]) sixNode47x278 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x77
  exact E

private theorem sixNode47x280 : Both (rowsShape [7,7,6,6,3,2,1]) (six 8 8 6 6 3 1) := by
  have E := six_join (w:=[7,7,6,6,3,2,1]) sixNode47x279 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x78
  exact E

private theorem sixNode47x281 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 10 8 8 5 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x280 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x42
  exact E

private theorem sixPath47x121 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 9 9 6 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x281 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x82 : ([4,3,1]++[4,4]).Perm [5,4,4,3] ∨ ConjugateTable ([4,3,1]++[4,4]) [5,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x282 : Both (rowsShape [5,4,4,3]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x82
  exact E

private theorem sixMotion47x83 : ([5,4,4,3]++[4,4]).Perm [6,6,6,5,1] ∨ ConjugateTable ([5,4,4,3]++[4,4]) [6,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x283 : Both (rowsShape [6,6,6,5,1]) (six 6 6 5 5 1 1) := by
  have E := six_join (w:=[6,6,6,5,1]) sixNode47x282 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x83
  exact E

private theorem sixMotion47x84 : ([6,6,6,5,1]++[4,4]).Perm [7,6,6,6,4,3] ∨ ConjugateTable ([6,6,6,5,1]++[4,4]) [7,6,6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x284 : Both (rowsShape [7,6,6,6,4,3]) (six 8 8 7 7 1 1) := by
  have E := six_join (w:=[7,6,6,6,4,3]) sixNode47x283 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x84
  exact E

private theorem sixMotion47x85 : ([7,6,6,6,4,3]++[5,2,1,1]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,6,4,3]++[5,2,1,1]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x285 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 9 9 2 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x284 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion47x85
  exact E

private theorem sixPath47x122 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 10 10 3 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x285 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x86 : ([5,4,4,3]++[5,2,1]).Perm [7,6,5,4,2] ∨ ConjugateTable ([5,4,4,3]++[5,2,1]) [7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x286 : Both (rowsShape [7,6,5,4,2]) (six 6 6 5 5 1 1) := by
  have E := six_join (w:=[7,6,5,4,2]) sixNode47x282 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion47x86
  exact E

private theorem sixNode47x287 : Both (rowsShape [7,7,6,6,3,2,1]) (six 8 8 7 7 1 1) := by
  have E := six_join (w:=[7,7,6,6,3,2,1]) sixNode47x286 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x78
  exact E

private theorem sixNode47x288 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 10 9 9 3 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x287 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x42
  exact E

private theorem sixPath47x123 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 10 10 4 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x288 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x87 : ([4,3,2]++[2,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2]++[2,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x289 : Both (rowsShape [5,4,2,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion47x87
  exact E

private theorem sixMotion47x88 : ([5,4,2,1]++[4,4,1]).Perm [7,5,4,4,1] ∨ ConjugateTable ([5,4,2,1]++[4,4,1]) [7,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x290 : Both (rowsShape [7,5,4,4,1]) (six 5 5 5 2 2 2) := by
  have E := six_join (w:=[7,5,4,4,1]) sixNode47x289 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x88
  exact E

private theorem sixMotion47x89 : ([7,5,4,4,1]++[5,4]).Perm [7,6,6,6,3,1,1] ∨ ConjugateTable ([7,5,4,4,1]++[5,4]) [7,6,6,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x291 : Both (rowsShape [7,6,6,6,3,1,1]) (six 8 8 8 2 2 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x290 sixAtom5_4x3_3_3 (by decide) sixMotion47x89
  exact E

private theorem sixNode47x292 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 4 4 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x291 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x124 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x292 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x90 : ([7,5,4,4,1]++[6,4]).Perm [7,6,6,6,3,2,1] ∨ ConjugateTable ([7,5,4,4,1]++[6,4]) [7,6,6,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x293 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 8 8 3 2 2) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x290 sixAtom6_4x3_3_3_1 (by decide) sixMotion47x90
  exact E

private theorem sixNode47x294 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 5 3 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x293 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x125 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x294 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x295 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 5 4 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x293 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x126 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x295 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x91 : ([5,4,2,1]++[4,4,2]).Perm [7,6,4,4,1] ∨ ConjugateTable ([5,4,2,1]++[4,4,2]) [7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x296 : Both (rowsShape [7,6,4,4,1]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[7,6,4,4,1]) sixNode47x289 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x91
  exact E

private theorem sixMotion47x92 : ([7,6,4,4,1]++[5,4]).Perm [7,6,6,6,3,2,1] ∨ ConjugateTable ([7,6,4,4,1]++[5,4]) [7,6,6,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x297 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 8 8 3 3 1) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x296 sixAtom5_4x3_3_3 (by decide) sixMotion47x92
  exact E

private theorem sixNode47x298 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 5 5 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x297 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x127 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x298 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x93 : ([4,3,2]++[4,4]).Perm [5,5,4,3] ∨ ConjugateTable ([4,3,2]++[4,4]) [5,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x299 : Both (rowsShape [5,5,4,3]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[5,5,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x93
  exact E

private theorem sixMotion47x94 : ([5,5,4,3]++[4,4,1]).Perm [7,6,6,5,2] ∨ ConjugateTable ([5,5,4,3]++[4,4,1]) [7,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x300 : Both (rowsShape [7,6,6,5,2]) (six 6 6 6 4 2 2) := by
  have E := six_join (w:=[7,6,6,5,2]) sixNode47x299 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion47x94
  exact E

private theorem sixMotion47x95 : ([7,6,6,5,2]++[6,4]).Perm [7,6,6,6,5,4,2] ∨ ConjugateTable ([7,6,6,5,2]++[6,4]) [7,6,6,6,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x301 : Both (rowsShape [7,6,6,6,5,4,2]) (six 9 9 9 5 2 2) := by
  have E := six_join (w:=[7,6,6,6,5,4,2]) sixNode47x300 sixAtom6_4x3_3_3_1 (by decide) sixMotion47x95
  exact E

private theorem sixNode47x302 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 6 3 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x301 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x75
  exact E

private theorem sixPath47x128 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x303 : Both (rowsShape [7,5,4,4,1]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[7,5,4,4,1]) sixNode47x289 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion47x88
  exact E

private theorem sixNode47x304 : Both (rowsShape [7,6,6,6,3,2,1]) (six 8 8 8 4 2 1) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x303 sixAtom6_4x3_3_3_1 (by decide) sixMotion47x90
  exact E

private theorem sixNode47x305 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 6 4 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x304 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x129 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x305 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x96 : ([5,4,2,1]++[5,4,1]).Perm [7,5,4,4,2] ∨ ConjugateTable ([5,4,2,1]++[5,4,1]) [7,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x306 : Both (rowsShape [7,5,4,4,2]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[7,5,4,4,2]) sixNode47x289 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x96
  exact E

private theorem sixMotion47x97 : ([7,5,4,4,2]++[6,4]).Perm [7,7,6,6,3,2,1] ∨ ConjugateTable ([7,5,4,4,2]++[6,4]) [7,7,6,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x307 : Both (rowsShape [7,7,6,6,3,2,1]) (six 8 8 8 4 3 1) := by
  have E := six_join (w:=[7,7,6,6,3,2,1]) sixNode47x306 sixAtom6_4x3_3_3_1 (by decide) sixMotion47x97
  exact E

private theorem sixNode47x308 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 10 10 6 5 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x307 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x42
  exact E

private theorem sixPath47x130 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x308 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x98 : ([4,3,1,1]++[4,2]).Perm [4,4,3,2,1,1] ∨ ConjugateTable ([4,3,1,1]++[4,2]) [4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x309 : Both (rowsShape [4,4,3,2,1,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion47x98
  exact E

private theorem sixNode47x310 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode47x309 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x57
  exact E

private theorem sixNode47x311 : Both (rowsShape [10,8,7,6]) (six 8 8 8 5 1 1) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x310 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x58
  exact E

private theorem sixNode47x312 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 7 2 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x311 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x131 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 8 3 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x312 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x313 : Both (rowsShape [7,6,6,5,2]) (six 6 6 6 5 2 1) := by
  have E := six_join (w:=[7,6,6,5,2]) sixNode47x299 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion47x94
  exact E

private theorem sixNode47x314 : Both (rowsShape [7,6,6,6,5,4,2]) (six 9 9 9 6 2 1) := by
  have E := six_join (w:=[7,6,6,6,5,4,2]) sixNode47x313 sixAtom6_4x3_3_3_1 (by decide) sixMotion47x95
  exact E

private theorem sixNode47x315 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 7 3 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x314 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x75
  exact E

private theorem sixPath47x132 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 8 4 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x315 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x99 : ([5,5,4,3]++[4,4,2]).Perm [7,7,6,5,2] ∨ ConjugateTable ([5,5,4,3]++[4,4,2]) [7,7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x316 : Both (rowsShape [7,7,6,5,2]) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=[7,7,6,5,2]) sixNode47x299 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x99
  exact E

private theorem sixMotion47x100 : ([7,7,6,5,2]++[6,4]).Perm [7,7,6,6,5,4,2] ∨ ConjugateTable ([7,7,6,5,2]++[6,4]) [7,7,6,6,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x317 : Both (rowsShape [7,7,6,6,5,4,2]) (six 9 9 9 6 3 1) := by
  have E := six_join (w:=[7,7,6,6,5,4,2]) sixNode47x316 sixAtom6_4x3_3_3_1 (by decide) sixMotion47x100
  exact E

private theorem sixMotion47x101 : ([7,7,6,6,5,4,2]++[3,1,1]).Perm [10,8,7,6,5,4,2] ∨ ConjugateTable ([7,7,6,6,5,4,2]++[3,1,1]) [10,8,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x318 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 10 10 7 4 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x317 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x101
  exact E

private theorem sixPath47x133 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 8 5 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x318 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x102 : ([5,3,2]++[4,4]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x319 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x102
  exact E

private theorem sixMotion47x103 : ([5,5,4,3,1]++[4,4]).Perm [7,6,6,5,2] ∨ ConjugateTable ([5,5,4,3,1]++[4,4]) [7,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x320 : Both (rowsShape [7,6,6,5,2]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,6,5,2]) sixNode47x319 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x103
  exact E

private theorem sixNode47x321 : Both (rowsShape [7,6,6,6,5,4,2]) (six 9 9 9 7 1 1) := by
  have E := six_join (w:=[7,6,6,6,5,4,2]) sixNode47x320 sixAtom6_4x3_3_3_1 (by decide) sixMotion47x95
  exact E

private theorem sixNode47x322 : Both (rowsShape [10,8,7,6,5,4,1]) (six 10 10 10 8 2 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x321 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x75
  exact E

private theorem sixPath47x134 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 9 3 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x322 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x104 : ([4,3,2]++[4,3]).Perm [5,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3]) [5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x323 : Both (rowsShape [5,5,4,2]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion47x104
  exact E

private theorem sixMotion47x105 : ([5,5,4,2]++[4,3,1]).Perm [7,6,5,4,2] ∨ ConjugateTable ([5,5,4,2]++[4,3,1]) [7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x324 : Both (rowsShape [7,6,5,4,2]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[7,6,5,4,2]) sixNode47x323 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion47x105
  exact E

private theorem sixNode47x325 : Both (rowsShape [7,7,6,6,3,2,1]) (six 8 8 8 6 1 1) := by
  have E := six_join (w:=[7,7,6,6,3,2,1]) sixNode47x324 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x78
  exact E

private theorem sixNode47x326 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 10 10 8 3 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x325 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x42
  exact E

private theorem sixPath47x135 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 9 4 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x326 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x106 : ([5,3,2]++[2,1]).Perm [5,3,2,2,1] ∨ ConjugateTable ([5,3,2]++[2,1]) [5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x327 : Both (rowsShape [5,3,2,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,3,2,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion47x106
  exact E

private theorem sixMotion47x107 : ([5,3,2,2,1]++[4,4]).Perm [7,6,4,3,1] ∨ ConjugateTable ([5,3,2,2,1]++[4,4]) [7,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x328 : Both (rowsShape [7,6,4,3,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[7,6,4,3,1]) sixNode47x327 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x107
  exact E

private theorem sixMotion47x108 : ([7,6,4,3,1]++[4,4]).Perm [7,6,4,4,4,3,1] ∨ ConjugateTable ([7,6,4,3,1]++[4,4]) [7,6,4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x329 : Both (rowsShape [7,6,4,4,4,3,1]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[7,6,4,4,4,3,1]) sixNode47x328 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x108
  exact E

private theorem sixMotion47x109 : ([7,6,4,4,4,3,1]++[5,2,1]).Perm [10,8,7,6,3,2,1] ∨ ConjugateTable ([7,6,4,4,4,3,1]++[5,2,1]) [10,8,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x330 : Both (rowsShape [10,8,7,6,3,2,1]) (six 9 9 9 8 1 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x329 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion47x109
  exact E

private theorem sixPath47x136 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 10 2 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x330 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x39
  exact E

private theorem sixMotion47x110 : ([5,5,4,3]++[4,4]).Perm [6,6,6,5,2] ∨ ConjugateTable ([5,5,4,3]++[4,4]) [6,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x331 : Both (rowsShape [6,6,6,5,2]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[6,6,6,5,2]) sixNode47x299 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x110
  exact E

private theorem sixMotion47x111 : ([6,6,6,5,2]++[4,4]).Perm [7,7,6,6,4,3] ∨ ConjugateTable ([6,6,6,5,2]++[4,4]) [7,7,6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x332 : Both (rowsShape [7,7,6,6,4,3]) (six 8 8 8 7 1 1) := by
  have E := six_join (w:=[7,7,6,6,4,3]) sixNode47x331 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x111
  exact E

private theorem sixMotion47x112 : ([7,7,6,6,4,3]++[5,2,1,1]).Perm [10,8,7,6,5,4,2] ∨ ConjugateTable ([7,7,6,6,4,3]++[5,2,1,1]) [10,8,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x333 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 10 10 9 2 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x332 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion47x112
  exact E

private theorem sixPath47x137 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 10 3 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x333 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x113 : ([7,6,6,5,2]++[4,4]).Perm [7,7,6,6,4,3,1] ∨ ConjugateTable ([7,6,6,5,2]++[4,4]) [7,7,6,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x334 : Both (rowsShape [7,7,6,6,4,3,1]) (six 8 8 8 8 1 1) := by
  have E := six_join (w:=[7,7,6,6,4,3,1]) sixNode47x320 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x113
  exact E

private theorem sixMotion47x114 : ([7,7,6,6,4,3,1]++[5,2,1]).Perm [10,8,7,6,5,4,2] ∨ ConjugateTable ([7,7,6,6,4,3,1]++[5,2,1]) [10,8,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x335 : Both (rowsShape [10,8,7,6,5,4,2]) (six 10 10 10 10 1 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,2]) sixNode47x334 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion47x114
  exact E

private theorem sixPath47x138 : Both (rowsShape (finiteSourceRows 37)) (six 11 11 11 11 2 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x335 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion47x43
  exact E

private theorem sixMotion47x115 : ([4,3,2]++[3,3,2]).Perm [6,6,4,1] ∨ ConjugateTable ([4,3,2]++[3,3,2]) [6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x336 : Both (rowsShape [6,6,4,1]) (six 7 2 2 2 2 2) := by
  have E := six_join (w:=[6,6,4,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_2x3_1_1_1_1_1 (by decide) sixMotion47x115
  exact E

private theorem sixMotion47x116 : ([6,6,4,1]++[5,4,3]).Perm [7,6,6,5,3,2] ∨ ConjugateTable ([6,6,4,1]++[5,4,3]) [7,6,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x337 : Both (rowsShape [7,6,6,5,3,2]) (six 9 4 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,5,3,2]) sixNode47x336 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion47x116
  exact E

private theorem sixMotion47x117 : ([7,6,6,5,3,2]++[6,4,1,1]).Perm [10,8,7,6,5,4,1] ∨ ConjugateTable ([7,6,6,5,3,2]++[6,4,1,1]) [10,8,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x338 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 6 6 6 6 6) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x337 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion47x117
  exact E

private theorem sixPath47x139 : Both (rowsShape (finiteSourceRows 37)) (six 12 7 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x339 : Both (rowsShape [7,6,6,6,5,4,1]) (six 10 6 5 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x42 ⟨true,sixAtom6_4_1x5_2_1_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x340 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 7 6 6 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x339 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x140 : Both (rowsShape (finiteSourceRows 37)) (six 12 8 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x340 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x118 : ([4,3,3]++[3]).Perm [4,4,4,1] ∨ ConjugateTable ([4,3,3]++[3]) [4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x341 : Both (rowsShape [4,4,4,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion47x118
  exact E

private theorem sixNode47x342 : Both (rowsShape [7,6,6,6]) (six 8 4 4 3 3 3) := by
  have E := six_join (w:=[7,6,6,6]) sixNode47x341 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x29
  exact E

private theorem sixNode47x343 : Both (rowsShape [7,6,6,6,5,4,1]) (six 10 6 6 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x342 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x344 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 7 7 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x343 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x141 : Both (rowsShape (finiteSourceRows 37)) (six 12 8 8 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x344 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x345 : Both (rowsShape [7,6,6]) (six 7 3 3 2 2 2) := by
  have E := six_join (w:=[7,6,6]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_3x4_1_1_1_1_1 (by decide) sixMotion47x33
  exact E

private theorem sixNode47x346 : Both (rowsShape [7,6,6,6,3,1,1]) (six 9 5 5 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x345 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x34
  exact E

private theorem sixNode47x347 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 7 7 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x346 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x142 : Both (rowsShape (finiteSourceRows 37)) (six 12 8 8 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x347 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x348 : Both (rowsShape [7,5,4,4]) (six 7 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x3_2_2_2_1_1 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion47x17
  exact E

private theorem sixNode47x349 : Both (rowsShape [7,6,6,6,3,1,1]) (six 9 5 5 5 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x348 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x350 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 7 7 7 5 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x349 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x143 : Both (rowsShape (finiteSourceRows 37)) (six 12 8 8 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x350 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x351 : Both (rowsShape [7,6,6,6,3,1,1]) (six 9 5 5 5 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x348 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x352 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 7 7 7 6 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x351 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x144 : Both (rowsShape (finiteSourceRows 37)) (six 12 8 8 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x352 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x353 : Both (rowsShape [7,5,4,4]) (six 7 3 3 3 3 1) := by
  have E := six_join (w:=[7,5,4,4]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1x5_1_1_1_1 (by decide) sixMotion47x17
  exact E

private theorem sixNode47x354 : Both (rowsShape [7,6,6,6,3,1,1]) (six 9 5 5 5 5 1) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x353 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x18
  exact E

private theorem sixNode47x355 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 7 7 7 7 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x354 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x145 : Both (rowsShape (finiteSourceRows 37)) (six 12 8 8 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x355 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x356 : Both (rowsShape [4,4,4,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion47x118
  exact E

private theorem sixNode47x357 : Both (rowsShape [7,6,6,6]) (six 8 5 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,6]) sixNode47x356 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x29
  exact E

private theorem sixNode47x358 : Both (rowsShape [7,6,6,6,5,4,1]) (six 10 7 5 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x357 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x359 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 6 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x358 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x146 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x359 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x360 : Both (rowsShape [7,6,6]) (six 7 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,6]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_3x4_1_1_1_1_1 (by decide) sixMotion47x33
  exact E

private theorem sixNode47x361 : Both (rowsShape [7,6,6,6,3,1,1]) (six 9 6 4 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x360 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x34
  exact E

private theorem sixNode47x362 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 6 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x361 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x147 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x362 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x363 : Both (rowsShape [6,6,6,5]) (six 7 4 3 3 3 3) := by
  have E := six_join (w:=[6,6,6,5]) sixAtom4_4_3x5_2_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x31
  exact E

private theorem sixNode47x364 : Both (rowsShape [7,6,6,6,5,4,1]) (six 10 7 6 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x363 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion47x32
  exact E

private theorem sixNode47x365 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 7 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x364 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x148 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 8 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x365 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x119 : ([3,3,2]++[3]).Perm [4,4,3] ∨ ConjugateTable ([3,3,2]++[3]) [4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x366 : Both (rowsShape [4,4,3]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion47x119
  exact E

private theorem sixMotion47x120 : ([4,4,3]++[4,4,2]).Perm [4,4,4,4,3,2] ∨ ConjugateTable ([4,4,3]++[4,4,2]) [4,4,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x367 : Both (rowsShape [4,4,4,4,3,2]) (six 7 4 3 3 2 2) := by
  have E := six_join (w:=[4,4,4,4,3,2]) sixNode47x366 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x120
  exact E

private theorem sixMotion47x121 : ([4,4,4,4,3,2]++[4,4,1,1]).Perm [10,8,7,6] ∨ ConjugateTable ([4,4,4,4,3,2]++[4,4,1,1]) [10,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x368 : Both (rowsShape [10,8,7,6]) (six 9 6 5 5 3 3) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x367 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion47x121
  exact E

private theorem sixNode47x369 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 7 7 4 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x368 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x149 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 8 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x369 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x370 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 7 7 5 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x368 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x150 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 8 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x370 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x371 : Both (rowsShape [10,8,7,6]) (six 9 6 5 5 4 2) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x367 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion47x121
  exact E

private theorem sixNode47x372 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 7 7 6 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x371 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x151 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 8 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x372 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x373 : Both (rowsShape [4,4,4,4,3,2]) (six 7 4 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,4,3,2]) sixNode47x366 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x120
  exact E

private theorem sixNode47x374 : Both (rowsShape [10,8,7,6]) (six 9 6 5 5 5 1) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x373 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion47x121
  exact E

private theorem sixNode47x375 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 7 7 7 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x374 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x152 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 8 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x375 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x122 : ([5,3,2]++[3]).Perm [4,4,3,1,1] ∨ ConjugateTable ([5,3,2]++[3]) [4,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x376 : Both (rowsShape [4,4,3,1,1]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion47x122
  exact E

private theorem sixMotion47x123 : ([4,4,3,1,1]++[4,4]).Perm [4,4,4,4,3,1,1] ∨ ConjugateTable ([4,4,3,1,1]++[4,4]) [4,4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x377 : Both (rowsShape [4,4,4,4,3,1,1]) (six 7 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,4,3,1,1]) sixNode47x376 sixAtom4_4x2_2_2_2 (by decide) sixMotion47x123
  exact E

private theorem sixMotion47x124 : ([4,4,4,4,3,1,1]++[4,4,2]).Perm [10,8,7,6] ∨ ConjugateTable ([4,4,4,4,3,1,1]++[4,4,2]) [10,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x378 : Both (rowsShape [10,8,7,6]) (six 9 6 6 6 2 2) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x377 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x124
  exact E

private theorem sixNode47x379 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 8 8 3 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x378 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x153 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 9 9 4 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x379 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x380 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 8 8 4 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x378 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x154 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 9 9 5 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x380 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x381 : Both (rowsShape [10,8,7,6]) (six 9 6 6 6 3 1) := by
  have E := six_join (w:=[10,8,7,6]) sixNode47x377 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x124
  exact E

private theorem sixNode47x382 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 8 8 8 5 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x381 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x59
  exact E

private theorem sixPath47x155 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 9 9 6 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x382 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x125 : ([4,3,2,1]++[3]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[3]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x383 : Both (rowsShape [4,3,3,2,1]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion47x125
  exact E

private theorem sixNode47x384 : Both (rowsShape [7,6,3,1]) (six 6 3 3 3 1 1) := by
  have E := six_join (w:=[7,6,3,1]) sixNode47x383 sixAtom2_2x1_1_1_1 (by decide) sixMotion47x64
  exact E

private theorem sixNode47x385 : Both (rowsShape [7,6,4,4,3,2,1]) (six 8 5 5 5 3 1) := by
  have E := six_join (w:=[7,6,4,4,3,2,1]) sixNode47x384 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x37
  exact E

private theorem sixNode47x386 : Both (rowsShape [10,8,7,6,3,2,1]) (six 10 7 7 7 5 1) := by
  have E := six_join (w:=[10,8,7,6,3,2,1]) sixNode47x385 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x38
  exact E

private theorem sixPath47x156 : Both (rowsShape (finiteSourceRows 37)) (six 12 9 9 9 7 1) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x386 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x39
  exact E

private theorem sixNode47x387 : Both (rowsShape [7,6,6,5]) (six 7 5 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,5]) sixAtom4_4_3_1x5_3_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x24
  exact E

private theorem sixNode47x388 : Both (rowsShape [7,6,6,6,5,4,1]) (six 10 8 5 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x387 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x389 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 9 6 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x388 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x157 : Both (rowsShape (finiteSourceRows 37)) (six 12 10 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x389 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x390 : Both (rowsShape [7,6,6,6,5,4,1]) (six 10 9 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x199 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x391 : Both (rowsShape [10,8,7,6,5,4,1]) (six 11 10 5 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x390 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x158 : Both (rowsShape (finiteSourceRows 37)) (six 12 11 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x391 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x392 : Both (rowsShape [7,6,6,6,5,4,1]) (six 11 5 5 5 5 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x42 sixAtom6_4_1x6_1_1_1_1_1 (by decide) sixMotion47x25
  exact E

private theorem sixNode47x393 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 6 6 6 6 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x392 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x159 : Both (rowsShape (finiteSourceRows 37)) (six 13 7 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x393 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x394 : Both (rowsShape [4,4,4,1]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion47x118
  exact E

private theorem sixNode47x395 : Both (rowsShape [7,6,6,6]) (six 9 4 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,6]) sixNode47x394 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x29
  exact E

private theorem sixNode47x396 : Both (rowsShape [7,6,6,6,5,4,1]) (six 11 6 5 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x395 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x397 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 7 6 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x396 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x160 : Both (rowsShape (finiteSourceRows 37)) (six 13 8 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x397 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x398 : Both (rowsShape [7,6,6]) (six 8 3 2 2 2 2) := by
  have E := six_join (w:=[7,6,6]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_3x4_1_1_1_1_1 (by decide) sixMotion47x33
  exact E

private theorem sixNode47x399 : Both (rowsShape [7,6,6,6,3,1,1]) (six 10 5 4 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x398 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x34
  exact E

private theorem sixNode47x400 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 7 6 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x399 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x161 : Both (rowsShape (finiteSourceRows 37)) (six 13 8 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x400 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x401 : Both (rowsShape [7,6,6,4]) (six 8 3 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,4]) sixAtom4_3_3_1x6_1_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x8
  exact E

private theorem sixNode47x402 : Both (rowsShape [7,6,6,6,5,4,1]) (six 11 6 6 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x401 sixAtom6_5_1x3_3_3_1_1_1 (by decide) sixMotion47x9
  exact E

private theorem sixNode47x403 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 7 7 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x402 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x162 : Both (rowsShape (finiteSourceRows 37)) (six 13 8 8 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x403 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x126 : ([4,3,2]++[2]).Perm [4,4,2,1] ∨ ConjugateTable ([4,3,2]++[2]) [4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x404 : Both (rowsShape [4,4,2,1]) (six 6 1 1 1 1 1) := by
  have E := six_join (w:=[4,4,2,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom2x2 (by decide) sixMotion47x126
  exact E

private theorem sixNode47x405 : Both (rowsShape [7,6,4,4]) (six 8 3 3 3 2 2) := by
  have E := six_join (w:=[7,6,4,4]) sixNode47x404 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion47x20
  exact E

private theorem sixNode47x406 : Both (rowsShape [7,6,6,6,3,2,1]) (six 10 5 5 5 3 3) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x405 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x407 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 7 7 7 4 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x406 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x163 : Both (rowsShape (finiteSourceRows 37)) (six 13 8 8 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x407 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x408 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 7 7 7 5 3) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x406 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x164 : Both (rowsShape (finiteSourceRows 37)) (six 13 8 8 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x408 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x409 : Both (rowsShape [7,6,6,6,3,2,1]) (six 10 5 5 5 4 2) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x405 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x410 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 7 7 7 6 2) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x409 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x165 : Both (rowsShape (finiteSourceRows 37)) (six 13 8 8 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x410 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x411 : Both (rowsShape [7,6,4,4]) (six 8 3 3 3 3 1) := by
  have E := six_join (w:=[7,6,4,4]) sixNode47x404 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion47x20
  exact E

private theorem sixNode47x412 : Both (rowsShape [7,6,6,6,3,2,1]) (six 10 5 5 5 5 1) := by
  have E := six_join (w:=[7,6,6,6,3,2,1]) sixNode47x411 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x21
  exact E

private theorem sixNode47x413 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 7 7 7 7 1) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x412 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion47x22
  exact E

private theorem sixPath47x166 : Both (rowsShape (finiteSourceRows 37)) (six 13 8 8 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x413 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x414 : Both (rowsShape [7,6,6,5]) (six 8 4 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,5]) sixAtom4_4_3_1x6_2_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x24
  exact E

private theorem sixNode47x415 : Both (rowsShape [7,6,6,6,5,4,1]) (six 11 7 5 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x414 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x416 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 8 6 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x415 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x167 : Both (rowsShape (finiteSourceRows 37)) (six 13 9 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x416 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x417 : Both (rowsShape [7,6,6,6,5,4,1]) (six 11 8 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x357 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x418 : Both (rowsShape [10,8,7,6,5,4,1]) (six 12 9 5 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x417 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x168 : Both (rowsShape (finiteSourceRows 37)) (six 13 10 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x418 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x419 : Both (rowsShape [7,6,6,6,5,4]) (six 11 5 5 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4]) sixNode47x62 sixAtom6_4_1x6_1_1_1_1_1 (by decide) sixMotion47x53
  exact E

private theorem sixNode47x420 : Both (rowsShape [7,6,6,6,5,4,1]) (six 12 5 5 5 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x419 sixAtom1x1 (by decide) sixMotion47x54
  exact E

private theorem sixNode47x421 : Both (rowsShape [10,8,7,6,5,4,1]) (six 13 6 6 6 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x420 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x169 : Both (rowsShape (finiteSourceRows 37)) (six 14 7 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x421 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixMotion47x127 : ([4,3,3,1]++[3,3,3]).Perm [7,6,6,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,3]) [7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode47x422 : Both (rowsShape [7,6,6,1]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[7,6,6,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_3x4_1_1_1_1_1 (by decide) sixMotion47x127
  exact E

private theorem sixMotion47x128 : ([7,6,6,1]++[6,3,1]).Perm [7,6,6,6,3,1,1] ∨ ConjugateTable ([7,6,6,1]++[6,3,1]) [7,6,6,6,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode47x423 : Both (rowsShape [7,6,6,6,3,1,1]) (six 11 4 4 4 4 3) := by
  have E := six_join (w:=[7,6,6,6,3,1,1]) sixNode47x422 sixAtom6_3_1x5_1_1_1_1_1 (by decide) sixMotion47x128
  exact E

private theorem sixNode47x424 : Both (rowsShape [10,8,7,6,5,4,1]) (six 13 6 6 6 6 4) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x423 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion47x19
  exact E

private theorem sixPath47x170 : Both (rowsShape (finiteSourceRows 37)) (six 14 7 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x424 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x425 : Both (rowsShape [7,6,6,5]) (six 9 3 3 3 3 3) := by
  have E := six_join (w:=[7,6,6,5]) sixAtom4_4_3_1x7_1_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion47x24
  exact E

private theorem sixNode47x426 : Both (rowsShape [7,6,6,6,5,4,1]) (six 12 6 5 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x425 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion47x25
  exact E

private theorem sixNode47x427 : Both (rowsShape [10,8,7,6,5,4,1]) (six 13 7 6 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x426 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x171 : Both (rowsShape (finiteSourceRows 37)) (six 14 8 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x427 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x428 : Both (rowsShape [7,6,6,6,5,4,1]) (six 12 7 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x395 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion47x30
  exact E

private theorem sixNode47x429 : Both (rowsShape [10,8,7,6,5,4,1]) (six 13 8 5 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x428 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x172 : Both (rowsShape (finiteSourceRows 37)) (six 14 9 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x429 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

private theorem sixNode47x430 : Both (rowsShape [7,6,6,6,5,4]) (six 12 6 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4]) sixNode47x363 ⟨true,sixAtom6_4_1x5_2_1_1_1_1 true⟩ (by decide) sixMotion47x53
  exact E

private theorem sixNode47x431 : Both (rowsShape [7,6,6,6,5,4,1]) (six 13 6 4 4 4 4) := by
  have E := six_join (w:=[7,6,6,6,5,4,1]) sixNode47x430 sixAtom1x1 (by decide) sixMotion47x54
  exact E

private theorem sixNode47x432 : Both (rowsShape [10,8,7,6,5,4,1]) (six 14 7 5 5 5 5) := by
  have E := six_join (w:=[10,8,7,6,5,4,1]) sixNode47x431 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x10
  exact E

private theorem sixPath47x173 : Both (rowsShape (finiteSourceRows 37)) (six 15 8 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 37)) sixNode47x432 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion47x3
  exact E

theorem sixEx47_valid : ∀ x ∈ sixEx47, SixLabel.valid 37 x := by
  simp only [sixEx47,List.forall_mem_cons]
  exact ⟨sixPath47x0,
    sixPath47x1,
    sixPath47x2,
    sixPath47x3,
    sixPath47x4,
    sixPath47x5,
    sixPath47x6,
    sixPath47x7,
    sixPath47x8,
    sixPath47x9,
    sixPath47x10,
    sixPath47x11,
    sixPath47x12,
    sixPath47x13,
    sixPath47x14,
    sixPath47x15,
    sixPath47x16,
    sixPath47x17,
    sixPath47x18,
    sixPath47x19,
    sixPath47x20,
    sixPath47x21,
    sixPath47x22,
    sixPath47x23,
    sixPath47x24,
    sixPath47x25,
    sixPath47x26,
    sixPath47x27,
    sixPath47x28,
    sixPath47x29,
    sixPath47x30,
    sixPath47x31,
    sixPath47x32,
    sixPath47x33,
    sixPath47x34,
    sixPath47x35,
    sixPath47x36,
    sixPath47x37,
    sixPath47x38,
    sixPath47x39,
    sixPath47x40,
    sixPath47x41,
    sixPath47x42,
    sixPath47x43,
    sixPath47x44,
    sixPath47x45,
    sixPath47x46,
    sixPath47x47,
    sixPath47x48,
    sixPath47x49,
    sixPath47x50,
    sixPath47x51,
    sixPath47x52,
    sixPath47x53,
    sixPath47x54,
    sixPath47x55,
    sixPath47x56,
    sixPath47x57,
    sixPath47x58,
    sixPath47x59,
    sixPath47x60,
    sixPath47x61,
    sixPath47x62,
    sixPath47x63,
    sixPath47x64,
    sixPath47x65,
    sixPath47x66,
    sixPath47x67,
    sixPath47x68,
    sixPath47x69,
    sixPath47x70,
    sixPath47x71,
    sixPath47x72,
    sixPath47x73,
    sixPath47x74,
    sixPath47x75,
    sixPath47x76,
    sixPath47x77,
    sixPath47x78,
    sixPath47x79,
    sixPath47x80,
    sixPath47x81,
    sixPath47x82,
    sixPath47x83,
    sixPath47x84,
    sixPath47x85,
    sixPath47x86,
    sixPath47x87,
    sixPath47x88,
    sixPath47x89,
    sixPath47x90,
    sixPath47x91,
    sixPath47x92,
    sixPath47x93,
    sixPath47x94,
    sixPath47x95,
    sixPath47x96,
    sixPath47x97,
    sixPath47x98,
    sixPath47x99,
    sixPath47x100,
    sixPath47x101,
    sixPath47x102,
    sixPath47x103,
    sixPath47x104,
    sixPath47x105,
    sixPath47x106,
    sixPath47x107,
    sixPath47x108,
    sixPath47x109,
    sixPath47x110,
    sixPath47x111,
    sixPath47x112,
    sixPath47x113,
    sixPath47x114,
    sixPath47x115,
    sixPath47x116,
    sixPath47x117,
    sixPath47x118,
    sixPath47x119,
    sixPath47x120,
    sixPath47x121,
    sixPath47x122,
    sixPath47x123,
    sixPath47x124,
    sixPath47x125,
    sixPath47x126,
    sixPath47x127,
    sixPath47x128,
    sixPath47x129,
    sixPath47x130,
    sixPath47x131,
    sixPath47x132,
    sixPath47x133,
    sixPath47x134,
    sixPath47x135,
    sixPath47x136,
    sixPath47x137,
    sixPath47x138,
    sixPath47x139,
    sixPath47x140,
    sixPath47x141,
    sixPath47x142,
    sixPath47x143,
    sixPath47x144,
    sixPath47x145,
    sixPath47x146,
    sixPath47x147,
    sixPath47x148,
    sixPath47x149,
    sixPath47x150,
    sixPath47x151,
    sixPath47x152,
    sixPath47x153,
    sixPath47x154,
    sixPath47x155,
    sixPath47x156,
    sixPath47x157,
    sixPath47x158,
    sixPath47x159,
    sixPath47x160,
    sixPath47x161,
    sixPath47x162,
    sixPath47x163,
    sixPath47x164,
    sixPath47x165,
    sixPath47x166,
    sixPath47x167,
    sixPath47x168,
    sixPath47x169,
    sixPath47x170,
    sixPath47x171,
    sixPath47x172,
    sixPath47x173,by simp⟩

#print axioms sixEx47_valid
end
end KiwiLean.S0047.FiniteCore
