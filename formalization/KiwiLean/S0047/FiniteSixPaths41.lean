import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion40
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Low
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 41. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion41x0 : ([6,3,1,1]++[5,4,3]).Perm [7,5,5,3,2,1] ∨ ConjugateTable ([6,3,1,1]++[5,4,3]) [7,5,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x0 : Both (rowsShape [7,5,5,3,2,1]) (six 4 4 4 4 4 3) := by
  have E := six_join (w:=[7,5,5,3,2,1]) sixAtom6_3_1_1x2_2_2_2_2_1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion41x0
  exact E

private theorem sixMotion41x1 : ([7,5,5,3,2,1]++[5,5,1,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,3,2,1]++[5,5,1,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x1 : Both (rowsShape [10,7,6,5,5,1,1]) (six 6 6 6 6 6 5) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x0 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion41x1
  exact E

private theorem sixMotion41x2 : ([10,7,6,5,5,1,1]++[3,2,1]).Perm (finiteSourceRows 31) ∨ ConjugateTable ([10,7,6,5,5,1,1]++[3,2,1]) (finiteSourceRows 31) :=
  by decide +kernel

private theorem sixPath41x0 : Both (rowsShape (finiteSourceRows 31)) (six 7 7 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x3 : ([3,3,3,1,1]++[3,3,3,2,1]).Perm [10,7,6] ∨ ConjugateTable ([3,3,3,1,1]++[3,3,3,2,1]) [10,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x2 : Both (rowsShape [10,7,6]) (six 5 4 4 4 3 3) := by
  have E := six_join (w:=[10,7,6]) sixAtom3_3_3_1_1x3_2_2_2_1_1 sixAtom3_3_3_2_1x2_2_2_2_2_2 (by decide) sixMotion41x3
  exact E

private theorem sixMotion41x4 : ([10,7,6]++[5,5,1,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([10,7,6]++[5,5,1,1]) [10,7,6,5,5,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x3 : Both (rowsShape [10,7,6,5,5,1,1]) (six 7 6 6 6 5 5) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x2 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion41x4
  exact E

private theorem sixPath41x1 : Both (rowsShape (finiteSourceRows 31)) (six 8 7 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x5 : ([3,3,3,2,1]++[3,3,3,1,1]).Perm [10,7,6] ∨ ConjugateTable ([3,3,3,2,1]++[3,3,3,1,1]) [10,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x4 : Both (rowsShape [10,7,6]) (six 5 4 4 4 4 2) := by
  have E := six_join (w:=[10,7,6]) sixAtom3_3_3_2_1x3_2_2_2_2_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion41x5
  exact E

private theorem sixNode41x5 : Both (rowsShape [10,7,6,5,5,1,1]) (six 7 6 6 6 6 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x4 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion41x4
  exact E

private theorem sixPath41x2 : Both (rowsShape (finiteSourceRows 31)) (six 8 7 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x6 : ([3,3,1,1]++[3,3,3]).Perm [7,5,5] ∨ ConjugateTable ([3,3,1,1]++[3,3,3]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x6 : Both (rowsShape [7,5,5]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion41x6
  exact E

private theorem sixMotion41x7 : ([7,5,5]++[5,5,1,1]).Perm [7,5,5,5,5,1,1] ∨ ConjugateTable ([7,5,5]++[5,5,1,1]) [7,5,5,5,5,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x7 : Both (rowsShape [7,5,5,5,5,1,1]) (six 6 6 5 4 4 4) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x6 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion41x7
  exact E

private theorem sixMotion41x8 : ([7,5,5,5,5,1,1]++[3,2,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,5,1,1]++[3,2,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x8 : Both (rowsShape [10,7,6,5,5,1,1]) (six 7 7 6 5 5 5) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x3 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x9 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x9 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x9
  exact E

private theorem sixMotion41x10 : ([6,5,3]++[3,2,1]).Perm [6,5,4,2,2,1] ∨ ConjugateTable ([6,5,3]++[3,2,1]) [6,5,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x10 : Both (rowsShape [6,5,4,2,2,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,2,2,1]) sixNode41x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x10
  exact E

private theorem sixMotion41x11 : ([6,5,4,2,2,1]++[4,4,1,1]).Perm [10,7,5,5,2,1] ∨ ConjugateTable ([6,5,4,2,2,1]++[4,4,1,1]) [10,7,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x11 : Both (rowsShape [10,7,5,5,2,1]) (six 6 6 5 5 4 4) := by
  have E := six_join (w:=[10,7,5,5,2,1]) sixNode41x10 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion41x11
  exact E

private theorem sixMotion41x12 : ([10,7,5,5,2,1]++[6,3,1,1]).Perm (finiteSourceRows 31) ∨ ConjugateTable ([10,7,5,5,2,1]++[6,3,1,1]) (finiteSourceRows 31) :=
  by decide +kernel

private theorem sixPath41x4 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x11 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion41x12
  exact E

private theorem sixMotion41x13 : ([3,3,1,1]++[3,2,1]).Perm [7,4,3] ∨ ConjugateTable ([3,3,1,1]++[3,2,1]) [7,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x12 : Both (rowsShape [7,4,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[7,4,3]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x13
  exact E

private theorem sixMotion41x14 : ([7,4,3]++[3,1,1]).Perm [6,4,4,2,1,1,1] ∨ ConjugateTable ([7,4,3]++[3,1,1]) [6,4,4,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x13 : Both (rowsShape [6,4,4,2,1,1,1]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[6,4,4,2,1,1,1]) sixNode41x12 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x14
  exact E

private theorem sixMotion41x15 : ([6,4,4,2,1,1,1]++[5,4,2]).Perm [10,7,5,5,2,1] ∨ ConjugateTable ([6,4,4,2,1,1,1]++[5,4,2]) [10,7,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x14 : Both (rowsShape [10,7,5,5,2,1]) (six 6 6 5 5 5 3) := by
  have E := six_join (w:=[10,7,5,5,2,1]) sixNode41x13 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion41x15
  exact E

private theorem sixPath41x5 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x14 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion41x12
  exact E

private theorem sixMotion41x16 : ([4,3,3,1]++[3,2,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x15 : Both (rowsShape [7,5,4,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x16
  exact E

private theorem sixMotion41x17 : ([7,5,4,1]++[4,4,1]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,1]) [7,5,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x16 : Both (rowsShape [7,5,5,5,2,1,1]) (six 5 5 5 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode41x15 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x17
  exact E

private theorem sixMotion41x18 : ([7,5,5,5,2,1,1]++[5,3,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,2,1,1]++[5,3,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x17 : Both (rowsShape [10,7,6,5,5,1,1]) (six 7 7 7 5 5 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x16 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x18
  exact E

private theorem sixPath41x6 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x19 : ([3,3,2,1]++[3,2,1]).Perm [7,5,3] ∨ ConjugateTable ([3,3,2,1]++[3,2,1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x18 : Both (rowsShape [7,5,3]) (six 3 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x19
  exact E

private theorem sixMotion41x20 : ([7,5,3]++[3,2,1]).Perm [6,5,4,2,2,1,1] ∨ ConjugateTable ([7,5,3]++[3,2,1]) [6,5,4,2,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x19 : Both (rowsShape [6,5,4,2,2,1,1]) (six 4 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,4,2,2,1,1]) sixNode41x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x20
  exact E

private theorem sixMotion41x21 : ([6,5,4,2,2,1,1]++[5,4,1]).Perm [10,7,5,5,3,1] ∨ ConjugateTable ([6,5,4,2,2,1,1]++[5,4,1]) [10,7,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x20 : Both (rowsShape [10,7,5,5,3,1]) (six 6 6 6 5 4 4) := by
  have E := six_join (w:=[10,7,5,5,3,1]) sixNode41x19 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion41x21
  exact E

private theorem sixMotion41x22 : ([10,7,5,5,3,1]++[6,2,1,1]).Perm (finiteSourceRows 31) ∨ ConjugateTable ([10,7,5,5,3,1]++[6,2,1,1]) (finiteSourceRows 31) :=
  by decide +kernel

private theorem sixPath41x7 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x20 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion41x22
  exact E

private theorem sixPath41x8 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x20 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x22
  exact E

private theorem sixNode41x21 : Both (rowsShape [10,7,5,5,3,1]) (six 6 6 6 5 5 3) := by
  have E := six_join (w:=[10,7,5,5,3,1]) sixNode41x19 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x21
  exact E

private theorem sixPath41x9 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x21 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x22
  exact E

private theorem sixMotion41x23 : ([7,5,4,1]++[5,4,1]).Perm [7,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,4,1]++[5,4,1]) [7,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x22 : Both (rowsShape [7,5,5,5,3,1,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode41x15 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion41x23
  exact E

private theorem sixMotion41x24 : ([7,5,5,5,3,1,1]++[5,2,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,3,1,1]++[5,2,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x23 : Both (rowsShape [10,7,6,5,5,1,1]) (six 7 7 7 7 4 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x22 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x24
  exact E

private theorem sixPath41x10 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 8 5 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x25 : ([4,3,3,1]++[3,1,1]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,1,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x24 : Both (rowsShape [7,4,4,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x25
  exact E

private theorem sixMotion41x26 : ([7,4,4,1]++[4,4,1]).Perm [7,5,5,5,1,1,1] ∨ ConjugateTable ([7,4,4,1]++[4,4,1]) [7,5,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x25 : Both (rowsShape [7,5,5,5,1,1,1]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x24 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion41x26
  exact E

private theorem sixMotion41x27 : ([7,5,5,5,1,1,1]++[5,3,2]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,1,1,1]++[5,3,2]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x26 : Both (rowsShape [10,7,6,5,5,1,1]) (six 7 7 7 7 5 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x25 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x11 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 8 6 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x27 : Both (rowsShape [10,7,6,5,5,1,1]) (six 7 7 7 7 6 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x25 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x12 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 8 7 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x28 : ([7,4,4,1]++[4,4,2]).Perm [7,6,5,5,1,1,1] ∨ ConjugateTable ([7,4,4,1]++[4,4,2]) [7,6,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x28 : Both (rowsShape [7,6,5,5,1,1,1]) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=[7,6,5,5,1,1,1]) sixNode41x24 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion41x28
  exact E

private theorem sixMotion41x29 : ([7,6,5,5,1,1,1]++[5,3,2]).Perm [10,7,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,1,1,1]++[5,3,2]) [10,7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x29 : Both (rowsShape [10,7,6,5,5,2,1]) (six 7 7 7 7 7 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x28 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x29
  exact E

private theorem sixMotion41x30 : ([10,7,6,5,5,2,1]++[3,1,1]).Perm (finiteSourceRows 31) ∨ ConjugateTable ([10,7,6,5,5,2,1]++[3,1,1]) (finiteSourceRows 31) :=
  by decide +kernel

private theorem sixPath41x13 : Both (rowsShape (finiteSourceRows 31)) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x29 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x31 : ([3,3,3,1]++[3,3,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x30 : Both (rowsShape [7,5,5]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion41x31
  exact E

private theorem sixNode41x31 : Both (rowsShape [7,5,5,5,5,1,1]) (six 7 6 4 4 4 4) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x30 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion41x7
  exact E

private theorem sixNode41x32 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 5 5 5 5) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x14 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x32 : ([4,3,3,1]++[3,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x33 : Both (rowsShape [7,5,5,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion41x32
  exact E

private theorem sixMotion41x33 : ([7,5,5,1]++[5,5,1]).Perm [7,5,5,5,5,1,1] ∨ ConjugateTable ([7,5,5,1]++[5,5,1]) [7,5,5,5,5,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x34 : Both (rowsShape [7,5,5,5,5,1,1]) (six 7 6 5 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x33 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion41x33
  exact E

private theorem sixNode41x35 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 6 5 5 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x15 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x34 : ([3,3,1,1]++[3,3,1]).Perm [7,4,4] ∨ ConjugateTable ([3,3,1,1]++[3,3,1]) [7,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x36 : Both (rowsShape [7,4,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[7,4,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion41x34
  exact E

private theorem sixMotion41x35 : ([7,4,4]++[4,4,1,1]).Perm [7,5,5,5,1,1,1] ∨ ConjugateTable ([7,4,4]++[4,4,1,1]) [7,5,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x37 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x36 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion41x35
  exact E

private theorem sixNode41x38 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 6 6 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x37 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x16 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x39 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 6 6 5 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x37 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x17 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x40 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x36 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion41x35
  exact E

private theorem sixNode41x41 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 6 6 6 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x40 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x18 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x36 : ([4,3,1,1]++[3,3,1]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x42 : Both (rowsShape [7,4,4,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion41x36
  exact E

private theorem sixNode41x43 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 5 5 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x42 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x26
  exact E

private theorem sixNode41x44 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 7 5 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x43 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x19 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x45 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 7 5 5 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x43 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x20 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x37 : ([3,3,3,1]++[3,1,1]).Perm [7,4,4] ∨ ConjugateTable ([3,3,3,1]++[3,1,1]) [7,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x46 : Both (rowsShape [7,4,4]) (six 4 3 3 2 2 1) := by
  have E := six_join (w:=[7,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x37
  exact E

private theorem sixNode41x47 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 5 5 4 3 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x46 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion41x35
  exact E

private theorem sixNode41x48 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 7 6 4 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x47 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x21 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x49 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 7 6 5 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x47 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x22 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x50 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 5 5 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x46 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion41x35
  exact E

private theorem sixNode41x51 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 7 6 6 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x50 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x23 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x38 : ([5,3,1,1]++[3,3,1]).Perm [7,4,4,1,1] ∨ ConjugateTable ([5,3,1,1]++[3,3,1]) [7,4,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x52 : Both (rowsShape [7,4,4,1,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[7,4,4,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion41x38
  exact E

private theorem sixMotion41x39 : ([7,4,4,1,1]++[4,4]).Perm [7,5,5,5,1,1,1] ∨ ConjugateTable ([7,4,4,1,1]++[4,4]) [7,5,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x53 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x52 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x39
  exact E

private theorem sixNode41x54 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 7 7 3 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x53 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x24 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 8 4 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x55 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 7 7 7 4 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x53 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x25 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 8 5 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x40 : ([4,3,2,1]++[3,3,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x56 : Both (rowsShape [7,5,4,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion41x40
  exact E

private theorem sixMotion41x41 : ([7,5,4,1]++[4,4,2]).Perm [7,6,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,2]) [7,6,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x57 : Both (rowsShape [7,6,5,5,2,1,1]) (six 6 5 5 5 4 2) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode41x56 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion41x41
  exact E

private theorem sixMotion41x42 : ([7,6,5,5,2,1,1]++[5,3,1]).Perm [10,7,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,2,1,1]++[5,3,1]) [10,7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x58 : Both (rowsShape [10,7,6,5,5,2,1]) (six 8 7 7 7 5 2) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x57 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion41x42
  exact E

private theorem sixPath41x26 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 8 6 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x58 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x43 : ([3,3,2,1,1]++[1]).Perm [6,3,2] ∨ ConjugateTable ([3,3,2,1,1]++[1]) [6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x59 : Both (rowsShape [6,3,2]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[6,3,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion41x43
  exact E

private theorem sixMotion41x44 : ([6,3,2]++[5,4,1]).Perm [6,5,4,3,2,1] ∨ ConjugateTable ([6,3,2]++[5,4,1]) [6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x60 : Both (rowsShape [6,5,4,3,2,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,1]) sixNode41x59 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x44
  exact E

private theorem sixMotion41x45 : ([6,5,4,3,2,1]++[4,4,1,1]).Perm [10,7,6,5,2,1] ∨ ConjugateTable ([6,5,4,3,2,1]++[4,4,1,1]) [10,7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x61 : Both (rowsShape [10,7,6,5,2,1]) (six 7 6 6 6 5 1) := by
  have E := six_join (w:=[10,7,6,5,2,1]) sixNode41x60 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion41x45
  exact E

private theorem sixMotion41x46 : ([10,7,6,5,2,1]++[5,3,1,1]).Perm (finiteSourceRows 31) ∨ ConjugateTable ([10,7,6,5,2,1]++[5,3,1,1]) (finiteSourceRows 31) :=
  by decide +kernel

private theorem sixPath41x27 : Both (rowsShape (finiteSourceRows 31)) (six 9 8 8 8 7 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x61 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion41x46
  exact E

private theorem sixMotion41x47 : ([3,3,2]++[3,3,2]).Perm [6,6,4] ∨ ConjugateTable ([3,3,2]++[3,3,2]) [6,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x62 : Both (rowsShape [6,6,4]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[6,6,4]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion41x47
  exact E

private theorem sixMotion41x48 : ([6,6,4]++[5,4,1,1]).Perm [7,5,5,5,3,2] ∨ ConjugateTable ([6,6,4]++[5,4,1,1]) [7,5,5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x63 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 4 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode41x62 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion41x48
  exact E

private theorem sixMotion41x49 : ([7,5,5,5,3,2]++[5,1,1,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,3,2]++[5,1,1,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x64 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 5 5 5 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x63 sixAtom5_1_1_1x2_2_1_1_1_1 (by decide) sixMotion41x49
  exact E

private theorem sixPath41x28 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x50 : ([3,3,1,1]++[4,3,1]).Perm [7,4,4,1] ∨ ConjugateTable ([3,3,1,1]++[4,3,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x65 : Both (rowsShape [7,4,4,1]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_1_1x2_2_1_1_1_1 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion41x50
  exact E

private theorem sixNode41x66 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 6 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x65 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x26
  exact E

private theorem sixNode41x67 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 6 5 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x66 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x29 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x68 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 6 5 5 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x66 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x30 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x69 : Both (rowsShape [7,4,4]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[7,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x37
  exact E

private theorem sixNode41x70 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 6 4 4 3 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x69 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion41x35
  exact E

private theorem sixNode41x71 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 6 6 4 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x70 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x31 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 7 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x72 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 6 6 5 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x70 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x32 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 7 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x73 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x69 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion41x35
  exact E

private theorem sixNode41x74 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 6 6 6 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x73 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x33 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 7 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x51 : ([7,5,5]++[5,3,1]).Perm [7,5,5,5,3,1] ∨ ConjugateTable ([7,5,5]++[5,3,1]) [7,5,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x75 : Both (rowsShape [7,5,5,5,3,1]) (six 6 6 5 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x6 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x51
  exact E

private theorem sixMotion41x52 : ([7,5,5,5,3,1]++[5,2,1,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,3,1]++[5,2,1,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x76 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x75 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion41x52
  exact E

private theorem sixPath41x34 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x77 : Both (rowsShape [7,4,4,1]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion41x50
  exact E

private theorem sixNode41x78 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 6 5 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x77 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x26
  exact E

private theorem sixNode41x79 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 5 4 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x78 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x35 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x80 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 5 5 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x78 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x36 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x53 : ([3,3,2]++[4,3]).Perm [5,5,4,1] ∨ ConjugateTable ([3,3,2]++[4,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x81 : Both (rowsShape [5,5,4,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion41x53
  exact E

private theorem sixMotion41x54 : ([5,5,4,1]++[5,4,1]).Perm [7,5,5,5,3] ∨ ConjugateTable ([5,5,4,1]++[5,4,1]) [7,5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x82 : Both (rowsShape [7,5,5,5,3]) (six 6 6 5 4 2 2) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x81 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion41x54
  exact E

private theorem sixMotion41x55 : ([7,5,5,5,3]++[5,2,1,1,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,3]++[5,2,1,1,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x83 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 6 3 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x82 ⟨true,sixAtom5_2_1_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x55
  exact E

private theorem sixPath41x37 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x84 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 6 4 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x82 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x38 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x85 : Both (rowsShape [7,5,5,5,3]) (six 6 6 5 4 3 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x81 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x54
  exact E

private theorem sixNode41x86 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 6 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x85 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x39 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x56 : ([4,3,1]++[3,3,2]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,1]++[3,3,2]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x87 : Both (rowsShape [6,5,4,1]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion41x56
  exact E

private theorem sixMotion41x57 : ([6,5,4,1]++[5,4,1]).Perm [7,5,5,5,3,1] ∨ ConjugateTable ([6,5,4,1]++[5,4,1]) [7,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x88 : Both (rowsShape [7,5,5,5,3,1]) (six 6 6 5 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x87 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x57
  exact E

private theorem sixMotion41x58 : ([7,5,5,5,3,1]++[6,2,1,1]).Perm [10,7,6,5,5,2,1] ∨ ConjugateTable ([7,5,5,5,3,1]++[6,2,1,1]) [10,7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x89 : Both (rowsShape [10,7,6,5,5,2,1]) (six 8 8 7 6 6 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x88 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x40 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x89 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixNode41x90 : Both (rowsShape [7,4,4,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x50
  exact E

private theorem sixNode41x91 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 6 5 5 2 1) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x90 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion41x26
  exact E

private theorem sixNode41x92 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 7 3 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x91 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x41 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 8 4 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x93 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 7 7 4 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x91 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x42 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 8 5 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x94 : Both (rowsShape [6,5,4,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion41x56
  exact E

private theorem sixNode41x95 : Both (rowsShape [7,5,5,5,3,1]) (six 6 6 5 5 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x94 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x57
  exact E

private theorem sixNode41x96 : Both (rowsShape [10,7,6,5,5,2,1]) (six 8 8 7 7 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x95 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x43 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 8 8 6 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x96 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x59 : ([4,3,1,1]++[3,3,2]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,2]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x97 : Both (rowsShape [7,5,4,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion41x59
  exact E

private theorem sixNode41x98 : Both (rowsShape [7,5,5,5,2,1,1]) (six 6 6 6 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode41x97 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x17
  exact E

private theorem sixNode41x99 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 4 4 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x98 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x18
  exact E

private theorem sixPath41x44 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x60 : ([5,3,1,1]++[3,3,3]).Perm [7,5,5,1,1] ∨ ConjugateTable ([5,3,1,1]++[3,3,3]) [7,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x100 : Both (rowsShape [7,5,5,1,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion41x60
  exact E

private theorem sixMotion41x61 : ([7,5,5,1,1]++[5,5]).Perm [7,5,5,5,5,1,1] ∨ ConjugateTable ([7,5,5,1,1]++[5,5]) [7,5,5,5,5,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x101 : Both (rowsShape [7,5,5,5,5,1,1]) (six 7 7 7 4 2 2) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x100 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x61
  exact E

private theorem sixNode41x102 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 5 3 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x101 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x45 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x62 : ([4,3,2]++[3,3]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x103 : Both (rowsShape [5,5,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x62
  exact E

private theorem sixNode41x104 : Both (rowsShape [7,5,5,5,3]) (six 6 6 6 3 2 2) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x103 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion41x54
  exact E

private theorem sixNode41x105 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 5 4 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x104 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x46 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x105 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x106 : Both (rowsShape [7,5,5,5,3]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x103 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x54
  exact E

private theorem sixNode41x107 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 5 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x106 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x47 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x63 : ([5,3,1,1]++[4,3,3]).Perm [7,5,5,2,1] ∨ ConjugateTable ([5,3,1,1]++[4,3,3]) [7,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x108 : Both (rowsShape [7,5,5,2,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[7,5,5,2,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion41x63
  exact E

private theorem sixMotion41x64 : ([7,5,5,2,1]++[5,5]).Perm [7,5,5,5,5,2,1] ∨ ConjugateTable ([7,5,5,2,1]++[5,5]) [7,5,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x109 : Both (rowsShape [7,5,5,5,5,2,1]) (six 7 7 7 5 2 2) := by
  have E := six_join (w:=[7,5,5,5,5,2,1]) sixNode41x108 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x64
  exact E

private theorem sixMotion41x65 : ([7,5,5,5,5,2,1]++[3,1,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,5,2,1]++[3,1,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x110 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 6 3 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x109 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x65
  exact E

private theorem sixPath41x48 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x111 : Both (rowsShape [7,5,5,2,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[7,5,5,2,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion41x63
  exact E

private theorem sixNode41x112 : Both (rowsShape [7,5,5,5,5,2,1]) (six 7 7 7 5 3 1) := by
  have E := six_join (w:=[7,5,5,5,5,2,1]) sixNode41x111 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x64
  exact E

private theorem sixNode41x113 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 6 4 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x112 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x65
  exact E

private theorem sixPath41x49 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x66 : ([3,3,2,1]++[4,3]).Perm [6,5,4,1] ∨ ConjugateTable ([3,3,2,1]++[4,3]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x114 : Both (rowsShape [6,5,4,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion41x66
  exact E

private theorem sixNode41x115 : Both (rowsShape [7,5,5,5,3,1]) (six 6 6 6 4 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x114 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x57
  exact E

private theorem sixNode41x116 : Both (rowsShape [10,7,6,5,5,2,1]) (six 8 8 8 6 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x115 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x50 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x116 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixNode41x117 : Both (rowsShape [7,4,4,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,4,4,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion41x38
  exact E

private theorem sixNode41x118 : Both (rowsShape [7,5,5,5,1,1,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x117 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x39
  exact E

private theorem sixNode41x119 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 7 2 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x118 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x51 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 8 3 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x120 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 7 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x118 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x52 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 8 4 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x67 : ([4,3,1,1]++[4,3,1]).Perm [7,4,4,2] ∨ ConjugateTable ([4,3,1,1]++[4,3,1]) [7,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x121 : Both (rowsShape [7,4,4,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,4,4,2]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x67
  exact E

private theorem sixMotion41x68 : ([7,4,4,2]++[4,4,1]).Perm [7,6,5,5,1,1,1] ∨ ConjugateTable ([7,4,4,2]++[4,4,1]) [7,6,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x122 : Both (rowsShape [7,6,5,5,1,1,1]) (six 6 6 6 5 2 1) := by
  have E := six_join (w:=[7,6,5,5,1,1,1]) sixNode41x121 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion41x68
  exact E

private theorem sixNode41x123 : Both (rowsShape [10,7,6,5,5,2,1]) (six 8 8 8 7 4 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x122 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x29
  exact E

private theorem sixPath41x53 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 8 5 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x123 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x69 : ([5,3,1,1]++[3,3,2]).Perm [7,5,4,1,1] ∨ ConjugateTable ([5,3,1,1]++[3,3,2]) [7,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x124 : Both (rowsShape [7,5,4,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,5,4,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion41x69
  exact E

private theorem sixMotion41x70 : ([7,5,4,1,1]++[4,4]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1,1]++[4,4]) [7,5,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x125 : Both (rowsShape [7,5,5,5,2,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode41x124 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x70
  exact E

private theorem sixNode41x126 : Both (rowsShape [10,7,6,5,5,1,1]) (six 8 8 8 8 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x125 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion41x18
  exact E

private theorem sixPath41x54 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 9 3 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x126 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x71 : ([5,3,1,1]++[4,3,1]).Perm [7,4,4,2,1] ∨ ConjugateTable ([5,3,1,1]++[4,3,1]) [7,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x127 : Both (rowsShape [7,4,4,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,4,4,2,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x71
  exact E

private theorem sixMotion41x72 : ([7,4,4,2,1]++[4,4]).Perm [7,6,5,5,1,1,1] ∨ ConjugateTable ([7,4,4,2,1]++[4,4]) [7,6,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x128 : Both (rowsShape [7,6,5,5,1,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,5,5,1,1,1]) sixNode41x127 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x72
  exact E

private theorem sixNode41x129 : Both (rowsShape [10,7,6,5,5,2,1]) (six 8 8 8 8 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x128 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x29
  exact E

private theorem sixPath41x55 : Both (rowsShape (finiteSourceRows 31)) (six 9 9 9 9 4 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x129 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x73 : ([7,5,5]++[5,1,1,1]).Perm [7,5,5,5,1,1,1] ∨ ConjugateTable ([7,5,5]++[5,1,1,1]) [7,5,5,5,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x130 : Both (rowsShape [7,5,5,5,1,1,1]) (six 7 6 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x30 sixAtom5_1_1_1x2_2_1_1_1_1 (by decide) sixMotion41x73
  exact E

private theorem sixNode41x131 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 5 5 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x130 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion41x27
  exact E

private theorem sixPath41x56 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x132 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 5 5 5 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x130 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x57 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x132 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x133 : Both (rowsShape [7,5,5,5,3,1]) (six 7 6 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x30 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x51
  exact E

private theorem sixNode41x134 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 6 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x133 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion41x52
  exact E

private theorem sixPath41x58 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x134 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x74 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x135 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion41x74
  exact E

private theorem sixNode41x136 : Both (rowsShape [7,4,4,1]) (six 5 4 2 2 2 1) := by
  have E := six_join (w:=[7,4,4,1]) sixNode41x135 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x25
  exact E

private theorem sixNode41x137 : Both (rowsShape [7,5,5,5,1,1,1]) (six 7 6 4 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x136 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x26
  exact E

private theorem sixNode41x138 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 6 5 5 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x137 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x59 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x138 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x75 : ([4,3,2]++[3,3,1]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3,1]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x139 : Both (rowsShape [6,5,4,1]) (six 5 4 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion41x75
  exact E

private theorem sixNode41x140 : Both (rowsShape [7,5,5,5,3,1]) (six 7 6 4 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x139 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x57
  exact E

private theorem sixNode41x141 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 8 6 6 6 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x140 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x60 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 7 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x141 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixNode41x142 : Both (rowsShape [7,5,5]) (six 5 4 3 2 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion41x31
  exact E

private theorem sixNode41x143 : Both (rowsShape [7,5,5,5,3,1]) (six 7 6 5 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x142 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x51
  exact E

private theorem sixNode41x144 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 7 4 4 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x143 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion41x52
  exact E

private theorem sixPath41x61 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 8 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x144 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x145 : Both (rowsShape [5,5,4,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x62
  exact E

private theorem sixNode41x146 : Both (rowsShape [7,5,5,5,3]) (six 7 6 5 3 3 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x145 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x54
  exact E

private theorem sixNode41x147 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 7 5 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x146 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x62 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 8 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x76 : ([3,3,3,1]++[5,3,1]).Perm [7,5,5,1,1] ∨ ConjugateTable ([3,3,3,1]++[5,3,1]) [7,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x148 : Both (rowsShape [7,5,5,1,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x76
  exact E

private theorem sixNode41x149 : Both (rowsShape [7,5,5,5,5,1,1]) (six 8 7 7 3 2 2) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x148 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x61
  exact E

private theorem sixNode41x150 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 4 3 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x149 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x63 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x150 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x77 : ([4,3,3]++[3,3]).Perm [5,5,5,1] ∨ ConjugateTable ([4,3,3]++[3,3]) [5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x151 : Both (rowsShape [5,5,5,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x77
  exact E

private theorem sixMotion41x78 : ([5,5,5,1]++[4,4,1]).Perm [7,5,5,5,3] ∨ ConjugateTable ([5,5,5,1]++[4,4,1]) [7,5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x152 : Both (rowsShape [7,5,5,5,3]) (six 7 6 6 2 2 2) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x151 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x78
  exact E

private theorem sixNode41x153 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 4 4 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x152 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x64 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x153 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x154 : Both (rowsShape [7,5,5,1,1]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion41x76
  exact E

private theorem sixNode41x155 : Both (rowsShape [7,5,5,5,5,1,1]) (six 8 7 7 4 2 1) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x154 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x61
  exact E

private theorem sixNode41x156 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 5 3 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x65 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x79 : ([3,3,3,1]++[5,4,1]).Perm [7,5,5,2,1] ∨ ConjugateTable ([3,3,3,1]++[5,4,1]) [7,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x157 : Both (rowsShape [7,5,5,2,1]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[7,5,5,2,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x79
  exact E

private theorem sixNode41x158 : Both (rowsShape [7,5,5,5,5,2,1]) (six 8 7 7 4 3 1) := by
  have E := six_join (w:=[7,5,5,5,5,2,1]) sixNode41x157 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x64
  exact E

private theorem sixNode41x159 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 5 4 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x158 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x65
  exact E

private theorem sixPath41x66 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x80 : ([3,3,3,1]++[3,3]).Perm [6,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3]) [6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x160 : Both (rowsShape [6,5,5]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x80
  exact E

private theorem sixMotion41x81 : ([6,5,5]++[4,4,1,1]).Perm [7,5,5,5,3,1] ∨ ConjugateTable ([6,5,5]++[4,4,1,1]) [7,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x161 : Both (rowsShape [7,5,5,5,3,1]) (six 7 6 6 3 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x160 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion41x81
  exact E

private theorem sixNode41x162 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 8 8 5 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x161 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x67 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x162 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixNode41x163 : Both (rowsShape [7,5,5,1,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion41x60
  exact E

private theorem sixNode41x164 : Both (rowsShape [7,5,5,5,5,1,1]) (six 8 7 7 5 1 1) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x163 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x61
  exact E

private theorem sixNode41x165 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 6 2 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x164 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x68 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x166 : Both (rowsShape [7,5,5,2,1]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[7,5,5,2,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_3_3x3_2_2_2_1 (by decide) sixMotion41x63
  exact E

private theorem sixNode41x167 : Both (rowsShape [7,5,5,5,5,2,1]) (six 8 7 7 5 2 1) := by
  have E := six_join (w:=[7,5,5,5,5,2,1]) sixNode41x166 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x64
  exact E

private theorem sixNode41x168 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 6 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x167 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x65
  exact E

private theorem sixPath41x69 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x168 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x82 : ([5,3,2]++[1]).Perm [5,3,2,1] ∨ ConjugateTable ([5,3,2]++[1]) [5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x169 : Both (rowsShape [5,3,2,1]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[5,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion41x82
  exact E

private theorem sixMotion41x83 : ([5,3,2,1]++[4,3,3]).Perm [7,6,5,2,1] ∨ ConjugateTable ([5,3,2,1]++[4,3,3]) [7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x170 : Both (rowsShape [7,6,5,2,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,2,1]) sixNode41x169 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion41x83
  exact E

private theorem sixMotion41x84 : ([7,6,5,2,1]++[5,5]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,2,1]++[5,5]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x171 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 7 7 5 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode41x170 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x84
  exact E

private theorem sixMotion41x85 : ([7,6,5,5,5,2,1]++[3,1,1]).Perm [10,7,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,5,2,1]++[3,1,1]) [10,7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x172 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 8 8 6 4 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x171 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x85
  exact E

private theorem sixPath41x70 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x172 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x86 : ([5,3,2]++[3,3,1]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,2]++[3,3,1]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x173 : Both (rowsShape [6,5,4,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion41x86
  exact E

private theorem sixMotion41x87 : ([6,5,4,1,1]++[5,4]).Perm [7,5,5,5,3,1] ∨ ConjugateTable ([6,5,4,1,1]++[5,4]) [7,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x174 : Both (rowsShape [7,5,5,5,3,1]) (six 7 6 6 5 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x173 sixAtom5_4x3_2_2_2 (by decide) sixMotion41x87
  exact E

private theorem sixNode41x175 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 7 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x174 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion41x52
  exact E

private theorem sixPath41x71 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 8 3 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x175 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x176 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 8 8 7 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x174 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x72 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 8 4 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x176 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x88 : ([7,5,5,1,1]++[4,4]).Perm [7,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,5,1,1]++[4,4]) [7,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x177 : Both (rowsShape [7,5,5,5,3,1,1]) (six 7 6 6 6 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode41x163 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x88
  exact E

private theorem sixNode41x178 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 8 8 8 1 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x177 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x24
  exact E

private theorem sixPath41x73 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 9 2 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x178 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x89 : ([5,3,2]++[4,3,1]).Perm [6,5,4,2,1] ∨ ConjugateTable ([5,3,2]++[4,3,1]) [6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x179 : Both (rowsShape [6,5,4,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x89
  exact E

private theorem sixMotion41x90 : ([6,5,4,2,1]++[5,4]).Perm [7,6,5,5,3,1] ∨ ConjugateTable ([6,5,4,2,1]++[5,4]) [7,6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x180 : Both (rowsShape [7,6,5,5,3,1]) (six 7 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,5,5,3,1]) sixNode41x179 sixAtom5_4x3_2_2_2 (by decide) sixMotion41x90
  exact E

private theorem sixMotion41x91 : ([7,6,5,5,3,1]++[5,2,1,1]).Perm [10,7,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,3,1]++[5,2,1,1]) [10,7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x181 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 8 8 8 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x180 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion41x91
  exact E

private theorem sixPath41x74 : Both (rowsShape (finiteSourceRows 31)) (six 10 9 9 9 3 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x181 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x92 : ([4,3,3]++[3,2,1]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,3]++[3,2,1]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x182 : Both (rowsShape [6,5,4,1]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x92
  exact E

private theorem sixNode41x183 : Both (rowsShape [7,5,5,5,3,1]) (six 7 7 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x182 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion41x57
  exact E

private theorem sixNode41x184 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 5 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x183 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion41x52
  exact E

private theorem sixPath41x75 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x184 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x185 : Both (rowsShape [7,5,5]) (six 5 5 2 2 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion41x31
  exact E

private theorem sixNode41x186 : Both (rowsShape [7,5,5,5,1,1,1]) (six 7 7 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,1,1,1]) sixNode41x185 sixAtom5_1_1_1x2_2_1_1_1_1 (by decide) sixMotion41x73
  exact E

private theorem sixNode41x187 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 5 5 5 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x186 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x27
  exact E

private theorem sixPath41x76 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x187 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x188 : Both (rowsShape [7,5,5,5,3,1]) (six 7 7 4 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x185 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x51
  exact E

private theorem sixNode41x189 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 6 4 4 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x188 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion41x52
  exact E

private theorem sixPath41x77 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x189 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x93 : ([4,3,3]++[3,2]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,3]++[3,2]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x190 : Both (rowsShape [5,5,4,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion41x93
  exact E

private theorem sixNode41x191 : Both (rowsShape [7,5,5,5,3]) (six 7 7 4 3 3 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x190 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion41x54
  exact E

private theorem sixNode41x192 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 6 5 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x191 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x78 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x192 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x193 : Both (rowsShape [5,5,5,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[5,5,5,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x77
  exact E

private theorem sixNode41x194 : Both (rowsShape [7,5,5,5,3]) (six 7 7 5 2 2 2) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x193 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x78
  exact E

private theorem sixNode41x195 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 7 4 4 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x194 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x79 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 8 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x195 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x196 : Both (rowsShape [6,5,5]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x80
  exact E

private theorem sixNode41x197 : Both (rowsShape [7,5,5,5,3,1]) (six 7 7 5 3 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x196 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion41x81
  exact E

private theorem sixNode41x198 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 9 7 5 5 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x197 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x80 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 8 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x198 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x94 : ([4,3,1]++[3,3]).Perm [5,4,4,1] ∨ ConjugateTable ([4,3,1]++[3,3]) [5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x199 : Both (rowsShape [5,4,4,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x94
  exact E

private theorem sixMotion41x95 : ([5,4,4,1]++[4,4,1]).Perm [7,5,5,5,1] ∨ ConjugateTable ([5,4,4,1]++[4,4,1]) [7,5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x200 : Both (rowsShape [7,5,5,5,1]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[7,5,5,5,1]) sixNode41x199 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion41x95
  exact E

private theorem sixMotion41x96 : ([7,5,5,5,1]++[5,3,1]).Perm [7,5,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,5,5,1]++[5,3,1]) [7,5,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x201 : Both (rowsShape [7,5,5,5,5,3,1,1]) (six 8 8 7 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,5,3,1,1]) sixNode41x200 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x96
  exact E

private theorem sixMotion41x97 : ([7,5,5,5,5,3,1,1]++[2,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,5,3,1,1]++[2,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x202 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 8 3 3 3) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x201 sixAtom2_1x1_1_1 (by decide) sixMotion41x97
  exact E

private theorem sixPath41x81 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 9 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x202 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x203 : Both (rowsShape [7,5,5,5,3]) (six 7 7 6 2 2 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x103 sixAtom5_4_1x3_3_2_1_1 (by decide) sixMotion41x54
  exact E

private theorem sixNode41x204 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 8 4 4 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x203 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x82 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 9 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x204 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x98 : ([4,3,1,1]++[3,3,3]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,3]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x205 : Both (rowsShape [7,5,5,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion41x98
  exact E

private theorem sixMotion41x99 : ([7,5,5,1]++[5,2,1]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,5,5,1]++[5,2,1]) [7,5,5,5,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x206 : Both (rowsShape [7,5,5,5,2,1,1]) (six 7 7 7 2 2 1) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode41x205 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion41x99
  exact E

private theorem sixNode41x207 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 9 3 3 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x206 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x18
  exact E

private theorem sixPath41x83 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x207 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x208 : Both (rowsShape [7,5,5,1,1]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion41x60
  exact E

private theorem sixNode41x209 : Both (rowsShape [7,5,5,5,5,1,1]) (six 8 8 8 3 1 1) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x208 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x61
  exact E

private theorem sixNode41x210 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 9 4 2 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x84 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x210 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x211 : Both (rowsShape [7,5,3]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion41x19
  exact E

private theorem sixMotion41x100 : ([7,5,3]++[5,5]).Perm [7,5,5,5,3] ∨ ConjugateTable ([7,5,3]++[5,5]) [7,5,5,5,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x212 : Both (rowsShape [7,5,5,5,3]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x211 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x100
  exact E

private theorem sixNode41x213 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 9 4 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x212 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x85 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x213 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x101 : ([3,3,2,1]++[3,3,3]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x214 : Both (rowsShape [7,6,5]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion41x101
  exact E

private theorem sixMotion41x102 : ([7,6,5]++[5,1,1,1]).Perm [7,6,5,5,1,1,1] ∨ ConjugateTable ([7,6,5]++[5,1,1,1]) [7,6,5,5,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x215 : Both (rowsShape [7,6,5,5,1,1,1]) (six 7 7 7 2 2 1) := by
  have E := six_join (w:=[7,6,5,5,1,1,1]) sixNode41x214 sixAtom5_1_1_1x2_2_2_1_1 (by decide) sixMotion41x102
  exact E

private theorem sixNode41x216 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 9 9 4 4 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x215 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion41x29
  exact E

private theorem sixPath41x86 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x216 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixNode41x217 : Both (rowsShape [7,5,5,2,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[7,5,5,2,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_3_1 (by decide) sixMotion41x63
  exact E

private theorem sixNode41x218 : Both (rowsShape [7,5,5,5,5,2,1]) (six 8 8 8 4 1 1) := by
  have E := six_join (w:=[7,5,5,5,5,2,1]) sixNode41x217 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x64
  exact E

private theorem sixNode41x219 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 9 5 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x218 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x65
  exact E

private theorem sixPath41x87 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x219 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x103 : ([3,3,2,1]++[4,2,1]).Perm [7,5,3,1] ∨ ConjugateTable ([3,3,2,1]++[4,2,1]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x220 : Both (rowsShape [7,5,3,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion41x103
  exact E

private theorem sixMotion41x104 : ([7,5,3,1]++[5,5]).Perm [7,5,5,5,3,1] ∨ ConjugateTable ([7,5,3,1]++[5,5]) [7,5,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x221 : Both (rowsShape [7,5,5,5,3,1]) (six 7 7 7 3 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x220 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x104
  exact E

private theorem sixNode41x222 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 9 9 5 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x221 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x88 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x222 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixNode41x223 : Both (rowsShape [7,5,5,5,3,1,1]) (six 7 7 7 4 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode41x208 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x88
  exact E

private theorem sixNode41x224 : Both (rowsShape [10,7,6,5,5,1,1]) (six 9 9 9 6 1 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x223 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x24
  exact E

private theorem sixPath41x89 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x224 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x105 : ([4,2,2,1]++[3,3,2]).Perm [7,6,3,1] ∨ ConjugateTable ([4,2,2,1]++[3,3,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x225 : Both (rowsShape [7,6,3,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion41x105
  exact E

private theorem sixMotion41x106 : ([7,6,3,1]++[5,5]).Perm [7,6,5,5,3,1] ∨ ConjugateTable ([7,6,3,1]++[5,5]) [7,6,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x226 : Both (rowsShape [7,6,5,5,3,1]) (six 7 7 7 4 1 1) := by
  have E := six_join (w:=[7,6,5,5,3,1]) sixNode41x225 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x106
  exact E

private theorem sixNode41x227 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 9 9 6 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x226 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion41x91
  exact E

private theorem sixPath41x90 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 7 3 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x227 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x107 : ([4,3,1,1]++[2,1]).Perm [4,3,2,1,1,1] ∨ ConjugateTable ([4,3,1,1]++[2,1]) [4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x228 : Both (rowsShape [4,3,2,1,1,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[4,3,2,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion41x107
  exact E

private theorem sixMotion41x108 : ([4,3,2,1,1,1]++[4,4]).Perm [4,4,4,3,2,1,1,1] ∨ ConjugateTable ([4,3,2,1,1,1]++[4,4]) [4,4,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x229 : Both (rowsShape [4,4,4,3,2,1,1,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,2,1,1,1]) sixNode41x228 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x108
  exact E

private theorem sixMotion41x109 : ([4,4,4,3,2,1,1,1]++[4,4]).Perm [10,7,6,5] ∨ ConjugateTable ([4,4,4,3,2,1,1,1]++[4,4]) [10,7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x230 : Both (rowsShape [10,7,6,5]) (six 7 7 7 5 1 1) := by
  have E := six_join (w:=[10,7,6,5]) sixNode41x229 sixAtom4_4x2_2_2_2 (by decide) sixMotion41x109
  exact E

private theorem sixMotion41x110 : ([10,7,6,5]++[5,2,1]).Perm [10,7,6,5,5,2,1] ∨ ConjugateTable ([10,7,6,5]++[5,2,1]) [10,7,6,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x231 : Both (rowsShape [10,7,6,5,5,2,1]) (six 9 9 9 7 1 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x230 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x110
  exact E

private theorem sixPath41x91 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 8 2 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x231 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixNode41x232 : Both (rowsShape [7,5,4,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion41x59
  exact E

private theorem sixMotion41x111 : ([7,5,4,1]++[5,2,1]).Perm [7,5,5,4,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[5,2,1]) [7,5,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x233 : Both (rowsShape [7,5,5,4,2,1,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[7,5,5,4,2,1,1]) sixNode41x232 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x111
  exact E

private theorem sixMotion41x112 : ([7,5,5,4,2,1,1]++[4,3,1]).Perm [10,7,6,5,3,1,1] ∨ ConjugateTable ([7,5,5,4,2,1,1]++[4,3,1]) [10,7,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x234 : Both (rowsShape [10,7,6,5,3,1,1]) (six 8 8 8 7 1 1) := by
  have E := six_join (w:=[10,7,6,5,3,1,1]) sixNode41x233 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x112
  exact E

private theorem sixMotion41x113 : ([10,7,6,5,3,1,1]++[5,2,1]).Perm (finiteSourceRows 31) ∨ ConjugateTable ([10,7,6,5,3,1,1]++[5,2,1]) (finiteSourceRows 31) :=
  by decide +kernel

private theorem sixPath41x92 : Both (rowsShape (finiteSourceRows 31)) (six 10 10 10 9 1 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x234 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x113
  exact E

private theorem sixMotion41x114 : ([7,5,5]++[5,3,2]).Perm [7,5,5,5,3,2] ∨ ConjugateTable ([7,5,5]++[5,3,2]) [7,5,5,5,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x235 : Both (rowsShape [7,5,5,5,3,2]) (six 8 7 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode41x30 ⟨true,sixAtom5_3_2x3_3_1_1_1_1 true⟩ (by decide) sixMotion41x114
  exact E

private theorem sixNode41x236 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 9 4 4 4 4) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x235 sixAtom5_1_1_1x2_2_1_1_1_1 (by decide) sixMotion41x49
  exact E

private theorem sixPath41x93 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x236 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x237 : Both (rowsShape [7,5,5,1,1]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom5_3_1x3_3_3 (by decide) sixMotion41x76
  exact E

private theorem sixNode41x238 : Both (rowsShape [7,5,5,5,5,1,1]) (six 9 8 8 2 1 1) := by
  have E := six_join (w:=[7,5,5,5,5,1,1]) sixNode41x237 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x61
  exact E

private theorem sixNode41x239 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 9 9 3 2 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x238 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x8
  exact E

private theorem sixPath41x94 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x239 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x115 : ([5,3,2]++[3,3]).Perm [5,5,4,1,1] ∨ ConjugateTable ([5,3,2]++[3,3]) [5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x240 : Both (rowsShape [5,5,4,1,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1,1]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x115
  exact E

private theorem sixMotion41x116 : ([5,5,4,1,1]++[5,4]).Perm [7,5,5,5,3] ∨ ConjugateTable ([5,5,4,1,1]++[5,4]) [7,5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x241 : Both (rowsShape [7,5,5,5,3]) (six 8 7 7 1 1 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x240 sixAtom5_4x3_3_3 (by decide) sixMotion41x116
  exact E

private theorem sixNode41x242 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 9 9 3 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x241 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x95 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x242 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x243 : Both (rowsShape [7,5,5]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion41x31
  exact E

private theorem sixMotion41x117 : ([7,5,5]++[5,5]).Perm [7,5,5,5,5] ∨ ConjugateTable ([7,5,5]++[5,5]) [7,5,5,5,5] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x244 : Both (rowsShape [7,5,5,5,5]) (six 8 7 7 3 1 1) := by
  have E := six_join (w:=[7,5,5,5,5]) sixNode41x243 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x117
  exact E

private theorem sixMotion41x118 : ([7,5,5,5,5]++[2,1]).Perm [7,5,5,5,5,2,1] ∨ ConjugateTable ([7,5,5,5,5]++[2,1]) [7,5,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x245 : Both (rowsShape [7,5,5,5,5,2,1]) (six 9 8 8 3 1 1) := by
  have E := six_join (w:=[7,5,5,5,5,2,1]) sixNode41x244 sixAtom2_1x1_1_1 (by decide) sixMotion41x118
  exact E

private theorem sixNode41x246 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 9 9 4 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x245 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x65
  exact E

private theorem sixPath41x96 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x246 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixMotion41x119 : ([3,3,3,1]++[3,3,2]).Perm [7,6,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,2]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x247 : Both (rowsShape [7,6,5]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion41x119
  exact E

private theorem sixMotion41x120 : ([7,6,5]++[5,5]).Perm [7,6,5,5,5] ∨ ConjugateTable ([7,6,5]++[5,5]) [7,6,5,5,5] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x248 : Both (rowsShape [7,6,5,5,5]) (six 8 7 7 3 2 1) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode41x247 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x120
  exact E

private theorem sixMotion41x121 : ([7,6,5,5,5]++[2,1]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,5]++[2,1]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x249 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 8 8 3 2 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode41x248 sixAtom2_1x1_1_1 (by decide) sixMotion41x121
  exact E

private theorem sixNode41x250 : Both (rowsShape [10,7,6,5,5,2,1]) (six 10 9 9 4 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x249 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x85
  exact E

private theorem sixPath41x97 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x250 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x122 : ([7,5,5,5,5]++[3,2,1,1,1]).Perm [10,7,6,5,5,1,1] ∨ ConjugateTable ([7,5,5,5,5]++[3,2,1,1,1]) [10,7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x251 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 9 9 5 1 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x244 sixAtom3_2_1_1_1x2_2_2_2 (by decide) sixMotion41x122
  exact E

private theorem sixPath41x98 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x251 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x252 : Both (rowsShape [7,6,5]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion41x119
  exact E

private theorem sixNode41x253 : Both (rowsShape [7,6,5,5,5]) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode41x252 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x120
  exact E

private theorem sixNode41x254 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 8 8 4 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode41x253 sixAtom2_1x1_1_1 (by decide) sixMotion41x121
  exact E

private theorem sixNode41x255 : Both (rowsShape [10,7,6,5,5,2,1]) (six 10 9 9 5 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x254 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x85
  exact E

private theorem sixPath41x99 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x255 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x123 : ([4,4,2]++[4,4,1,1]).Perm [4,4,4,4,2,1,1] ∨ ConjugateTable ([4,4,2]++[4,4,1,1]) [4,4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x256 : Both (rowsShape [4,4,4,4,2,1,1]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[4,4,4,4,2,1,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion41x123
  exact E

private theorem sixMotion41x124 : ([4,4,4,4,2,1,1]++[4,3,1]).Perm [10,7,6,5] ∨ ConjugateTable ([4,4,4,4,2,1,1]++[4,3,1]) [10,7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x257 : Both (rowsShape [10,7,6,5]) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=[10,7,6,5]) sixNode41x256 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x124
  exact E

private theorem sixNode41x258 : Both (rowsShape [10,7,6,5,5,2,1]) (six 10 9 9 6 1 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x257 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x110
  exact E

private theorem sixPath41x100 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 7 2 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x258 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x125 : ([3,3,2,1,1]++[4,3]).Perm [7,5,4,1] ∨ ConjugateTable ([3,3,2,1,1]++[4,3]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x259 : Both (rowsShape [7,5,4,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom3_3_2_1_1x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion41x125
  exact E

private theorem sixNode41x260 : Both (rowsShape [7,5,5,4,2,1,1]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[7,5,5,4,2,1,1]) sixNode41x259 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x111
  exact E

private theorem sixNode41x261 : Both (rowsShape [10,7,6,5,3,1,1]) (six 9 8 8 6 1 1) := by
  have E := six_join (w:=[10,7,6,5,3,1,1]) sixNode41x260 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x112
  exact E

private theorem sixPath41x101 : Both (rowsShape (finiteSourceRows 31)) (six 11 10 10 8 1 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x261 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x113
  exact E

private theorem sixNode41x262 : Both (rowsShape [5,5,4,1,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[5,5,4,1,1]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion41x115
  exact E

private theorem sixNode41x263 : Both (rowsShape [7,5,5,5,3]) (six 8 8 6 1 1 1) := by
  have E := six_join (w:=[7,5,5,5,3]) sixNode41x262 sixAtom5_4x3_3_3 (by decide) sixMotion41x116
  exact E

private theorem sixNode41x264 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 10 8 3 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x263 sixAtom5_2_1_1_1x2_2_2_2_2 (by decide) sixMotion41x55
  exact E

private theorem sixPath41x102 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 9 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x264 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x265 : Both (rowsShape [7,5,5,5,1]) (six 7 7 6 1 1 1) := by
  have E := six_join (w:=[7,5,5,5,1]) sixNode41x199 sixAtom4_4_1x3_3_3 (by decide) sixMotion41x95
  exact E

private theorem sixNode41x266 : Both (rowsShape [7,5,5,5,5,3,1,1]) (six 9 9 8 2 2 2) := by
  have E := six_join (w:=[7,5,5,5,5,3,1,1]) sixNode41x265 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion41x96
  exact E

private theorem sixNode41x267 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 10 9 2 2 2) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x266 sixAtom2_1x1_1_1 (by decide) sixMotion41x97
  exact E

private theorem sixPath41x103 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 10 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x267 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x268 : Both (rowsShape [7,5,5]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion41x6
  exact E

private theorem sixNode41x269 : Both (rowsShape [7,5,5,5,3,1]) (six 8 8 7 1 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,1]) sixNode41x268 sixAtom5_3_1x3_3_3 (by decide) sixMotion41x51
  exact E

private theorem sixNode41x270 : Both (rowsShape [10,7,6,5,5,2,1]) (six 10 10 9 3 3 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x269 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion41x58
  exact E

private theorem sixPath41x104 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 10 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x270 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x126 : ([7,5,5,1]++[5,3,1]).Perm [7,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,5,1]++[5,3,1]) [7,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x271 : Both (rowsShape [7,5,5,5,3,1,1]) (six 8 8 8 1 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode41x205 sixAtom5_3_1x3_3_3 (by decide) sixMotion41x126
  exact E

private theorem sixNode41x272 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 10 10 2 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x271 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion41x24
  exact E

private theorem sixPath41x105 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 11 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x272 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x273 : Both (rowsShape [10,7,6,5,5,1,1]) (six 10 10 10 3 1 1) := by
  have E := six_join (w:=[10,7,6,5,5,1,1]) sixNode41x271 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x24
  exact E

private theorem sixPath41x106 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 11 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x273 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion41x2
  exact E

private theorem sixNode41x274 : Both (rowsShape [7,6,5,5,5]) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode41x214 sixAtom5_5x3_3_3_1 (by decide) sixMotion41x120
  exact E

private theorem sixNode41x275 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 9 9 2 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode41x274 sixAtom2_1x1_1_1 (by decide) sixMotion41x121
  exact E

private theorem sixNode41x276 : Both (rowsShape [10,7,6,5,5,2,1]) (six 10 10 10 3 2 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x275 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x85
  exact E

private theorem sixPath41x107 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 11 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x276 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x127 : ([4,3,2]++[4,4,1]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x277 : Both (rowsShape [4,4,4,3,2,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion41x127
  exact E

private theorem sixMotion41x128 : ([4,4,4,3,2,1]++[4,4,1,1]).Perm [10,7,6,5] ∨ ConjugateTable ([4,4,4,3,2,1]++[4,4,1,1]) [10,7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode41x278 : Both (rowsShape [10,7,6,5]) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=[10,7,6,5]) sixNode41x277 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion41x128
  exact E

private theorem sixNode41x279 : Both (rowsShape [10,7,6,5,5,2,1]) (six 10 10 10 4 1 1) := by
  have E := six_join (w:=[10,7,6,5,5,2,1]) sixNode41x278 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x110
  exact E

private theorem sixPath41x108 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 11 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x279 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion41x30
  exact E

private theorem sixMotion41x129 : ([7,5,5,1]++[4,2,1]).Perm [7,5,5,4,2,1,1] ∨ ConjugateTable ([7,5,5,1]++[4,2,1]) [7,5,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode41x280 : Both (rowsShape [7,5,5,4,2,1,1]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[7,5,5,4,2,1,1]) sixNode41x205 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion41x129
  exact E

private theorem sixNode41x281 : Both (rowsShape [10,7,6,5,3,1,1]) (six 9 9 9 4 1 1) := by
  have E := six_join (w:=[10,7,6,5,3,1,1]) sixNode41x280 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion41x112
  exact E

private theorem sixPath41x109 : Both (rowsShape (finiteSourceRows 31)) (six 11 11 11 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 31)) sixNode41x281 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion41x113
  exact E

theorem sixEx41_valid : ∀ x ∈ sixEx41, SixLabel.valid 31 x := by
  simp only [sixEx41,List.forall_mem_cons]
  exact ⟨sixPath41x0,
    sixPath41x1,
    sixPath41x2,
    sixPath41x3,
    sixPath41x4,
    sixPath41x5,
    sixPath41x6,
    sixPath41x7,
    sixPath41x8,
    sixPath41x9,
    sixPath41x10,
    sixPath41x11,
    sixPath41x12,
    sixPath41x13,
    sixPath41x14,
    sixPath41x15,
    sixPath41x16,
    sixPath41x17,
    sixPath41x18,
    sixPath41x19,
    sixPath41x20,
    sixPath41x21,
    sixPath41x22,
    sixPath41x23,
    sixPath41x24,
    sixPath41x25,
    sixPath41x26,
    sixPath41x27,
    sixPath41x28,
    sixPath41x29,
    sixPath41x30,
    sixPath41x31,
    sixPath41x32,
    sixPath41x33,
    sixPath41x34,
    sixPath41x35,
    sixPath41x36,
    sixPath41x37,
    sixPath41x38,
    sixPath41x39,
    sixPath41x40,
    sixPath41x41,
    sixPath41x42,
    sixPath41x43,
    sixPath41x44,
    sixPath41x45,
    sixPath41x46,
    sixPath41x47,
    sixPath41x48,
    sixPath41x49,
    sixPath41x50,
    sixPath41x51,
    sixPath41x52,
    sixPath41x53,
    sixPath41x54,
    sixPath41x55,
    sixPath41x56,
    sixPath41x57,
    sixPath41x58,
    sixPath41x59,
    sixPath41x60,
    sixPath41x61,
    sixPath41x62,
    sixPath41x63,
    sixPath41x64,
    sixPath41x65,
    sixPath41x66,
    sixPath41x67,
    sixPath41x68,
    sixPath41x69,
    sixPath41x70,
    sixPath41x71,
    sixPath41x72,
    sixPath41x73,
    sixPath41x74,
    sixPath41x75,
    sixPath41x76,
    sixPath41x77,
    sixPath41x78,
    sixPath41x79,
    sixPath41x80,
    sixPath41x81,
    sixPath41x82,
    sixPath41x83,
    sixPath41x84,
    sixPath41x85,
    sixPath41x86,
    sixPath41x87,
    sixPath41x88,
    sixPath41x89,
    sixPath41x90,
    sixPath41x91,
    sixPath41x92,
    sixPath41x93,
    sixPath41x94,
    sixPath41x95,
    sixPath41x96,
    sixPath41x97,
    sixPath41x98,
    sixPath41x99,
    sixPath41x100,
    sixPath41x101,
    sixPath41x102,
    sixPath41x103,
    sixPath41x104,
    sixPath41x105,
    sixPath41x106,
    sixPath41x107,
    sixPath41x108,
    sixPath41x109,by simp⟩

#print axioms sixEx41_valid
end
end KiwiLean.S0047.FiniteCore
