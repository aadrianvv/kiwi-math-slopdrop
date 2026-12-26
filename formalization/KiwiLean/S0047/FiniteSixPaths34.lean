import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion30
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 34. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion34x0 : ([5,3,2]++[3,2,1]).Perm [6,5,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,2,1]) [6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x0 : Both (rowsShape [6,5,3,1,1]) (six 3 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x0
  exact E

private theorem sixMotion34x1 : ([6,5,3,1,1]++[4,4,2,2]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([6,5,3,1,1]++[4,4,2,2]) [9,7,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x1 : Both (rowsShape [9,7,5,4,2,1]) (six 5 5 5 5 4 4) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x0 ⟨true,sixAtom4_4_2_2x2_2_2_2_2_2 true⟩ (by decide) sixMotion34x1
  exact E

private theorem sixMotion34x2 : ([9,7,5,4,2,1]++[3,2,1]).Perm (finiteSourceRows 24) ∨ ConjugateTable ([9,7,5,4,2,1]++[3,2,1]) (finiteSourceRows 24) :=
  by decide +kernel

private theorem sixPath34x0 : Both (rowsShape (finiteSourceRows 24)) (six 6 6 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x3 : ([5,4,2]++[3,2,1]).Perm [6,5,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,2,1]) [6,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x2 : Both (rowsShape [6,5,3,2,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x3
  exact E

private theorem sixMotion34x4 : ([6,5,3,2,1]++[4,4,2,1]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([6,5,3,2,1]++[4,4,2,1]) [9,7,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x3 : Both (rowsShape [9,7,5,4,2,1]) (six 5 5 5 5 5 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x2 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion34x4
  exact E

private theorem sixPath34x1 : Both (rowsShape (finiteSourceRows 24)) (six 6 6 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x5 : ([5,4,1]++[6,4,2]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([5,4,1]++[6,4,2]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x4 : Both (rowsShape [6,5,4,4,2,1]) (six 5 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion34x5
  exact E

private theorem sixMotion34x6 : ([6,5,4,4,2,1]++[3,2,1]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[3,2,1]) [9,7,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x5 : Both (rowsShape [9,7,5,4,2,1]) (six 6 5 5 4 4 4) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x2 : Both (rowsShape (finiteSourceRows 24)) (six 7 6 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x7 : ([3,3,2,2,1]++[1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,2,1]++[1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x6 : Both (rowsShape [6,4,2]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion34x7
  exact E

private theorem sixMotion34x8 : ([6,4,2]++[5,4,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,4,2]++[5,4,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x7 : Both (rowsShape [6,5,4,4,2,1]) (six 5 4 4 4 3 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x6 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x8 : Both (rowsShape [9,7,5,4,2,1]) (six 6 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x3 : Both (rowsShape (finiteSourceRows 24)) (six 7 6 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x9 : Both (rowsShape [6,5,4,4,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x6 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x10 : Both (rowsShape [9,7,5,4,2,1]) (six 6 5 5 5 5 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x4 : Both (rowsShape (finiteSourceRows 24)) (six 7 6 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x9 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x11 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x9
  exact E

private theorem sixMotion34x10 : ([6,5,3]++[3,2,1]).Perm [6,5,4,2,2,1] ∨ ConjugateTable ([6,5,3]++[3,2,1]) [6,5,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x12 : Both (rowsShape [6,5,4,2,2,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,2,2,1]) sixNode34x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x10
  exact E

private theorem sixMotion34x11 : ([6,5,4,2,2,1]++[4,3,1]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([6,5,4,2,2,1]++[4,3,1]) [9,7,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x13 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 4 4 4 4) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x12 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion34x11
  exact E

private theorem sixPath34x5 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x12 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x14 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x12
  exact E

private theorem sixMotion34x13 : ([6,4,3]++[3,2,1]).Perm [6,5,4,2,1,1] ∨ ConjugateTable ([6,4,3]++[3,2,1]) [6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x15 : Both (rowsShape [6,5,4,2,1,1]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,4,2,1,1]) sixNode34x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x13
  exact E

private theorem sixMotion34x14 : ([6,5,4,2,1,1]++[4,3,2]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([6,5,4,2,1,1]++[4,3,2]) [9,7,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x16 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 5 4 4 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x15 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion34x14
  exact E

private theorem sixPath34x6 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x15 : ([3,3,1,1]++[2,2]).Perm [6,4,2] ∨ ConjugateTable ([3,3,1,1]++[2,2]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x17 : Both (rowsShape [6,4,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x15
  exact E

private theorem sixNode34x18 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x17 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x19 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 5 5 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x7 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x20 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x17 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x21 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 5 5 4 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x8 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x16 : ([3,2,2,1]++[3,2,2,2,1]).Perm [9,7,2] ∨ ConjugateTable ([3,2,2,1]++[3,2,2,2,1]) [9,7,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x22 : Both (rowsShape [9,7,2]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[9,7,2]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom3_2_2_2_1x2_2_2_2_2 (by decide) sixMotion34x16
  exact E

private theorem sixMotion34x17 : ([9,7,2]++[5,4,1]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([9,7,2]++[5,4,1]) [9,7,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x23 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x22 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x17
  exact E

private theorem sixPath34x9 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x18 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x24 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion34x18
  exact E

private theorem sixNode34x25 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 3 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x24 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x26 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x10 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x27 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x24 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x28 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x11 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x19 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x29 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x19
  exact E

private theorem sixMotion34x20 : ([6,5,2]++[4,4,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2]++[4,4,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x30 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x29 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x31 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x12 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x21 : ([6,5,2]++[4,4,2]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,5,2]++[4,4,2]) [6,5,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x32 : Both (rowsShape [6,5,4,4,2,2]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x29 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixMotion34x22 : ([6,5,4,4,2,2]++[3,1,1]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([6,5,4,4,2,2]++[3,1,1]) [9,7,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x33 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x32 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x13 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x23 : ([4,3,2]++[4,4,2]).Perm [6,6,4,3] ∨ ConjugateTable ([4,3,2]++[4,4,2]) [6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x34 : Both (rowsShape [6,6,4,3]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x23
  exact E

private theorem sixMotion34x24 : ([6,6,4,3]++[4,2,2,1,1]).Perm [9,7,5,4,2,2] ∨ ConjugateTable ([6,6,4,3]++[4,2,2,1,1]) [9,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x35 : Both (rowsShape [9,7,5,4,2,2]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x34 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion34x24
  exact E

private theorem sixMotion34x25 : ([9,7,5,4,2,2]++[3,1,1]).Perm (finiteSourceRows 24) ∨ ConjugateTable ([9,7,5,4,2,2]++[3,1,1]) (finiteSourceRows 24) :=
  by decide +kernel

private theorem sixPath34x14 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x35 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x26 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x36 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x26
  exact E

private theorem sixMotion34x27 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x37 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x36 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x27
  exact E

private theorem sixNode34x38 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 6 6 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x15 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x28 : ([3,3,2,1,1]++[2,2]).Perm [3,3,2,2,2,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[2,2]) [3,3,2,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x39 : Both (rowsShape [3,3,2,2,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[3,3,2,2,2,1,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x28
  exact E

private theorem sixMotion34x29 : ([3,3,2,2,2,1,1]++[2,2]).Perm [9,7,2] ∨ ConjugateTable ([3,3,2,2,2,1,1]++[2,2]) [9,7,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x40 : Both (rowsShape [9,7,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[9,7,2]) sixNode34x39 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x29
  exact E

private theorem sixNode34x41 : Both (rowsShape [9,7,5,4,2,1]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x40 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x17
  exact E

private theorem sixPath34x16 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x30 : ([5,3,2]++[5,2,2]).Perm [6,6,3,2,2] ∨ ConjugateTable ([5,3,2]++[5,2,2]) [6,6,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x42 : Both (rowsShape [6,6,3,2,2]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[6,6,3,2,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_2_2x2_2_2_2_1 (by decide) sixMotion34x30
  exact E

private theorem sixMotion34x31 : ([6,6,3,2,2]++[4,4,1,1]).Perm [9,7,5,4,2,2] ∨ ConjugateTable ([6,6,3,2,2]++[4,4,1,1]) [9,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x43 : Both (rowsShape [9,7,5,4,2,2]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x42 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion34x31
  exact E

private theorem sixPath34x17 : Both (rowsShape (finiteSourceRows 24)) (six 7 7 7 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x43 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x32 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x44 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion34x32
  exact E

private theorem sixMotion34x33 : ([6,5,4]++[4,2,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,4]++[4,2,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x45 : Both (rowsShape [6,5,4,4,2,1]) (six 6 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x44 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x46 : Both (rowsShape [9,7,5,4,2,1]) (six 7 5 4 4 4 4) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x18 : Both (rowsShape (finiteSourceRows 24)) (six 8 6 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x34 : ([6,4,1]++[5,4,2]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,4,1]++[5,4,2]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x47 : Both (rowsShape [6,5,4,4,2,1]) (six 6 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixAtom6_4_1x4_2_2_1_1_1 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion34x34
  exact E

private theorem sixNode34x48 : Both (rowsShape [9,7,5,4,2,1]) (six 7 5 5 4 4 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x19 : Both (rowsShape (finiteSourceRows 24)) (six 8 6 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x35 : ([3,3,2,1,1]++[2]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1,1]++[2]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x49 : Both (rowsShape [6,4,2]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2x2 (by decide) sixMotion34x35
  exact E

private theorem sixNode34x50 : Both (rowsShape [6,5,4,4,2,1]) (six 6 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x49 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x51 : Both (rowsShape [9,7,5,4,2,1]) (six 7 5 5 5 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x20 : Both (rowsShape (finiteSourceRows 24)) (six 8 6 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x52 : Both (rowsShape [6,5,4,4,2,1]) (six 6 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x49 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x53 : Both (rowsShape [9,7,5,4,2,1]) (six 7 5 5 5 4 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x21 : Both (rowsShape (finiteSourceRows 24)) (six 8 6 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x36 : ([3,3,2,2,1]++[2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,2,1]++[2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x54 : Both (rowsShape [6,5,2]) (six 4 2 2 2 2 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom2x2 (by decide) sixMotion34x36
  exact E

private theorem sixNode34x55 : Both (rowsShape [6,5,4,4,2,2]) (six 6 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x54 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixNode34x56 : Both (rowsShape [9,7,5,4,2,1]) (six 7 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x55 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x22 : Both (rowsShape (finiteSourceRows 24)) (six 8 6 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x57 : Both (rowsShape [6,5,4,4,2,1]) (six 6 5 3 3 3 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x44 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x58 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 4 4 4 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x23 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x59 : Both (rowsShape [6,4,2]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion34x18
  exact E

private theorem sixNode34x60 : Both (rowsShape [6,5,4,4,2,1]) (six 6 5 4 3 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x59 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x61 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 5 4 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x24 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x62 : Both (rowsShape [6,5,4,4,2,1]) (six 6 5 4 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x59 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x63 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 5 4 4 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x25 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x64 : Both (rowsShape [6,5,2]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x19
  exact E

private theorem sixNode34x65 : Both (rowsShape [6,5,4,4,2,1]) (six 6 5 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x64 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x66 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 5 5 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x26 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x67 : Both (rowsShape [6,5,4,4,2,2]) (six 6 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x64 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixNode34x68 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x67 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x27 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x37 : ([5,3,1]++[5,4,1]).Perm [6,4,4,3,2] ∨ ConjugateTable ([5,3,1]++[5,4,1]) [6,4,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x69 : Both (rowsShape [6,4,4,3,2]) (six 5 4 3 3 3 1) := by
  have E := six_join (w:=[6,4,4,3,2]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x37
  exact E

private theorem sixMotion34x38 : ([6,4,4,3,2]++[6,2,1,1]).Perm [9,7,5,4,2,2] ∨ ConjugateTable ([6,4,4,3,2]++[6,2,1,1]) [9,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x70 : Both (rowsShape [9,7,5,4,2,2]) (six 7 6 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x69 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion34x38
  exact E

private theorem sixPath34x28 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x70 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x39 : ([4,4,2]++[4,4,1]).Perm [6,5,4,4] ∨ ConjugateTable ([4,4,2]++[4,4,1]) [6,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x71 : Both (rowsShape [6,5,4,4]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion34x39
  exact E

private theorem sixMotion34x40 : ([6,5,4,4]++[2,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,4,4]++[2,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x72 : Both (rowsShape [6,5,4,4,2,1]) (six 6 5 5 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x71 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x73 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x29 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x73 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x41 : ([3,3,2,2]++[2,1]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,2]++[2,1]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x74 : Both (rowsShape [6,5,2]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion34x41
  exact E

private theorem sixNode34x75 : Both (rowsShape [6,5,4,4,2,1]) (six 6 5 5 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x74 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x76 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 6 4 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x30 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x77 : Both (rowsShape [6,5,4,4,2,2]) (six 6 5 5 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x74 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixNode34x78 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 6 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x77 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x31 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x79 : Both (rowsShape [6,5,2,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x26
  exact E

private theorem sixNode34x80 : Both (rowsShape [6,5,4,4,2,1]) (six 6 5 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x79 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x27
  exact E

private theorem sixNode34x81 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 6 5 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x32 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x82 : Both (rowsShape [6,5,4,4]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x39
  exact E

private theorem sixMotion34x42 : ([6,5,4,4]++[2,2]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,5,4,4]++[2,2]) [6,5,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x83 : Both (rowsShape [6,5,4,4,2,2]) (six 6 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x82 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x42
  exact E

private theorem sixNode34x84 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 6 5 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x83 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x33 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x43 : ([3,3,2,2]++[2,2]).Perm [6,6,2] ∨ ConjugateTable ([3,3,2,2]++[2,2]) [6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x85 : Both (rowsShape [6,6,2]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[6,6,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x43
  exact E

private theorem sixMotion34x44 : ([6,6,2]++[4,4,2]).Perm [6,6,4,4,2,2] ∨ ConjugateTable ([6,6,2]++[4,4,2]) [6,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x86 : Both (rowsShape [6,6,4,4,2,2]) (six 6 5 5 4 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x85 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x44
  exact E

private theorem sixMotion34x45 : ([6,6,4,4,2,2]++[3,1,1]).Perm [9,7,5,4,2,2] ∨ ConjugateTable ([6,6,4,4,2,2]++[3,1,1]) [9,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x87 : Both (rowsShape [9,7,5,4,2,2]) (six 7 6 6 5 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x86 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x34 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x87 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x46 : ([4,3,2,1]++[3,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x88 : Both (rowsShape [6,5,3,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion34x46
  exact E

private theorem sixMotion34x47 : ([6,5,3,1]++[4,4,1]).Perm [6,5,4,4,3,1,1] ∨ ConjugateTable ([6,5,3,1]++[4,4,1]) [6,5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x89 : Both (rowsShape [6,5,4,4,3,1,1]) (six 6 5 5 5 2 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x88 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x47
  exact E

private theorem sixMotion34x48 : ([6,5,4,4,3,1,1]++[2,2]).Perm [9,7,5,4,2,1] ∨ ConjugateTable ([6,5,4,4,3,1,1]++[2,2]) [9,7,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x90 : Both (rowsShape [9,7,5,4,2,1]) (six 7 6 6 6 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x89 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x35 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x49 : ([3,3,2,1,1]++[1]).Perm [6,3,2] ∨ ConjugateTable ([3,3,2,1,1]++[1]) [6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x91 : Both (rowsShape [6,3,2]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[6,3,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion34x49
  exact E

private theorem sixMotion34x50 : ([6,3,2]++[4,4]).Perm [6,4,4,3,2] ∨ ConjugateTable ([6,3,2]++[4,4]) [6,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x92 : Both (rowsShape [6,4,4,3,2]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,3,2]) sixNode34x91 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x50
  exact E

private theorem sixNode34x93 : Both (rowsShape [9,7,5,4,2,2]) (six 7 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x92 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion34x38
  exact E

private theorem sixPath34x36 : Both (rowsShape (finiteSourceRows 24)) (six 8 7 7 7 4 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x93 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x51 : ([3,2,2,1]++[3,1]).Perm [6,4,2] ∨ ConjugateTable ([3,2,2,1]++[3,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x94 : Both (rowsShape [6,4,2]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion34x51
  exact E

private theorem sixNode34x95 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x94 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x96 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 4 4 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x37 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x97 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 3 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x94 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x98 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 4 4 4 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x97 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x38 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x98 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x52 : ([3,3,2]++[2,2,1]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2]++[2,2,1]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x99 : Both (rowsShape [6,5,2]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2_1x2_2_1 (by decide) sixMotion34x52
  exact E

private theorem sixNode34x100 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 4 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x99 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x101 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 5 3 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x39 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x101 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x102 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x99 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x103 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 5 4 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x40 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x104 : Both (rowsShape [6,5,4,4,2,2]) (six 6 6 4 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x99 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixNode34x105 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x104 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x41 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x105 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x106 : Both (rowsShape [6,5,2,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x26
  exact E

private theorem sixNode34x107 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x106 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x27
  exact E

private theorem sixNode34x108 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 5 5 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x42 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x53 : ([4,2,2]++[4,2,1]).Perm [6,5,2,2] ∨ ConjugateTable ([4,2,2]++[4,2,1]) [6,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x109 : Both (rowsShape [6,5,2,2]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[6,5,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion34x53
  exact E

private theorem sixMotion34x54 : ([6,5,2,2]++[4,4]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,5,2,2]++[4,4]) [6,5,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x110 : Both (rowsShape [6,5,4,4,2,2]) (six 6 6 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x109 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x54
  exact E

private theorem sixNode34x111 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 5 5 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x110 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x43 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x55 : ([6,4,3]++[4,1,1]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,3]++[4,1,1]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x112 : Both (rowsShape [6,4,4,3,1,1]) (six 5 5 3 3 2 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode34x14 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion34x55
  exact E

private theorem sixMotion34x56 : ([6,4,4,3,1,1]++[6,2,2]).Perm [9,7,5,4,2,2] ∨ ConjugateTable ([6,4,4,3,1,1]++[6,2,2]) [9,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x113 : Both (rowsShape [9,7,5,4,2,2]) (six 7 7 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x112 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x56
  exact E

private theorem sixPath34x44 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 6 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x113 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x57 : ([3,3,1,1]++[3,3]).Perm [6,4,4] ∨ ConjugateTable ([3,3,1,1]++[3,3]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x114 : Both (rowsShape [6,4,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion34x57
  exact E

private theorem sixMotion34x58 : ([6,4,4]++[5,2,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,4,4]++[5,2,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x115 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 5 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x114 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x116 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 6 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x45 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 7 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x117 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x114 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x118 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 6 4 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x117 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x46 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 7 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x118 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x59 : ([6,4,4]++[5,2,2]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,4,4]++[5,2,2]) [6,5,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x119 : Both (rowsShape [6,5,4,4,2,2]) (six 6 6 5 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x114 sixAtom5_2_2x2_2_2_2_1 (by decide) sixMotion34x59
  exact E

private theorem sixNode34x120 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 6 4 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x119 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x47 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 7 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x60 : ([6,4,4]++[6,2,2]).Perm [6,6,4,4,2,2] ∨ ConjugateTable ([6,4,4]++[6,2,2]) [6,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x121 : Both (rowsShape [6,6,4,4,2,2]) (six 6 6 5 3 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x114 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x60
  exact E

private theorem sixNode34x122 : Both (rowsShape [9,7,5,4,2,2]) (six 7 7 6 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x121 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x48 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 7 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x122 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixNode34x123 : Both (rowsShape [6,5,2,2]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[6,5,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion34x53
  exact E

private theorem sixNode34x124 : Both (rowsShape [6,5,4,4,2,2]) (six 6 6 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x123 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x54
  exact E

private theorem sixNode34x125 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 6 5 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x124 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x49 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 7 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x125 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x61 : ([4,3,1]++[3,3,2]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,1]++[3,3,2]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x126 : Both (rowsShape [6,5,4,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion34x61
  exact E

private theorem sixMotion34x62 : ([6,5,4,1]++[4,3,1]).Perm [6,5,4,4,3,1,1] ∨ ConjugateTable ([6,5,4,1]++[4,3,1]) [6,5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x127 : Both (rowsShape [6,5,4,4,3,1,1]) (six 6 6 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x126 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion34x62
  exact E

private theorem sixNode34x128 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 6 6 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x127 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x50 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 7 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x128 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x63 : ([3,3,2,1]++[3,3]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x129 : Both (rowsShape [6,5,4]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion34x63
  exact E

private theorem sixNode34x130 : Both (rowsShape [6,5,4,4,2,1]) (six 6 6 6 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x129 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x131 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 7 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x51 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 8 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x64 : ([6,5,4]++[4,2,2]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,5,4]++[4,2,2]) [6,5,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x132 : Both (rowsShape [6,5,4,4,2,2]) (six 6 6 6 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x129 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion34x64
  exact E

private theorem sixNode34x133 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 7 3 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x132 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x52 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 8 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x133 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x65 : ([4,2,2,1]++[4,2]).Perm [6,5,2,2] ∨ ConjugateTable ([4,2,2,1]++[4,2]) [6,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x134 : Both (rowsShape [6,5,2,2]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,2,2]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion34x65
  exact E

private theorem sixNode34x135 : Both (rowsShape [6,5,4,4,2,2]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x134 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x54
  exact E

private theorem sixNode34x136 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 7 4 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x135 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x53 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 8 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x66 : ([3,3,2,1]++[4,3]).Perm [6,5,4,1] ∨ ConjugateTable ([3,3,2,1]++[4,3]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x137 : Both (rowsShape [6,5,4,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion34x66
  exact E

private theorem sixNode34x138 : Both (rowsShape [6,5,4,4,3,1,1]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x137 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion34x62
  exact E

private theorem sixNode34x139 : Both (rowsShape [9,7,5,4,2,1]) (six 7 7 7 5 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x138 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x54 : Both (rowsShape (finiteSourceRows 24)) (six 8 8 8 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x140 : Both (rowsShape [6,5,4]) (six 5 3 2 2 2 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion34x32
  exact E

private theorem sixNode34x141 : Both (rowsShape [6,5,4,4,2,1]) (six 7 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x140 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x142 : Both (rowsShape [9,7,5,4,2,1]) (six 8 5 4 4 4 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x55 : Both (rowsShape (finiteSourceRows 24)) (six 9 6 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x142 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x143 : Both (rowsShape [6,4,2]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion34x18
  exact E

private theorem sixNode34x144 : Both (rowsShape [6,5,4,4,2,1]) (six 7 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x143 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x145 : Both (rowsShape [9,7,5,4,2,1]) (six 8 5 5 4 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x144 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x56 : Both (rowsShape (finiteSourceRows 24)) (six 9 6 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x146 : Both (rowsShape [6,5,4,4,2,1]) (six 7 4 4 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x143 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x147 : Both (rowsShape [9,7,5,4,2,1]) (six 8 5 5 4 4 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x57 : Both (rowsShape (finiteSourceRows 24)) (six 9 6 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x148 : Both (rowsShape [6,5,2]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x19
  exact E

private theorem sixNode34x149 : Both (rowsShape [6,5,4,4,2,1]) (six 7 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x148 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x150 : Both (rowsShape [9,7,5,4,2,1]) (six 8 5 5 5 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x149 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x58 : Both (rowsShape (finiteSourceRows 24)) (six 9 6 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x150 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x151 : Both (rowsShape [6,5,4,4,2,2]) (six 7 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x148 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixNode34x152 : Both (rowsShape [9,7,5,4,2,1]) (six 8 5 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x151 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x59 : Both (rowsShape (finiteSourceRows 24)) (six 9 6 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x153 : Both (rowsShape [6,6,4,3]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x23
  exact E

private theorem sixNode34x154 : Both (rowsShape [9,7,5,4,2,2]) (six 8 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x153 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion34x24
  exact E

private theorem sixPath34x60 : Both (rowsShape (finiteSourceRows 24)) (six 9 6 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x154 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x67 : ([3,3,2]++[2,1]).Perm [3,3,2,2,1] ∨ ConjugateTable ([3,3,2]++[2,1]) [3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x155 : Both (rowsShape [3,3,2,2,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,2,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion34x67
  exact E

private theorem sixNode34x156 : Both (rowsShape [6,4,2]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixNode34x155 sixAtom1x1 (by decide) sixMotion34x7
  exact E

private theorem sixNode34x157 : Both (rowsShape [6,5,4,4,2,1]) (six 7 5 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x156 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x158 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 4 4 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x157 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x61 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x159 : Both (rowsShape [6,5,4,4,2,1]) (six 7 5 3 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x156 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x160 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 4 4 4 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x62 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x160 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x161 : Both (rowsShape [6,5,4,4]) (six 6 4 3 2 2 2) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x162 : Both (rowsShape [6,5,4,4,2,1]) (six 7 5 4 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x161 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x163 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 5 3 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x63 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x163 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x164 : Both (rowsShape [6,5,2]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_2x4_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion34x41
  exact E

private theorem sixNode34x165 : Both (rowsShape [6,5,4,4,2,1]) (six 7 5 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x164 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x166 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 5 4 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x64 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x166 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x167 : Both (rowsShape [6,5,4,4,2,2]) (six 7 5 4 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x164 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixNode34x168 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x167 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x65 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x168 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x169 : Both (rowsShape [6,4,4]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion34x57
  exact E

private theorem sixNode34x170 : Both (rowsShape [6,5,4,4,2,1]) (six 7 5 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x169 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x171 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 5 5 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x66 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x172 : Both (rowsShape [6,5,4,4]) (six 6 4 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x173 : Both (rowsShape [6,5,4,4,2,2]) (six 7 5 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x172 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x42
  exact E

private theorem sixNode34x174 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 5 5 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x173 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x67 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x175 : Both (rowsShape [6,6,4,4,2,2]) (six 7 5 4 4 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x169 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x60
  exact E

private theorem sixNode34x176 : Both (rowsShape [9,7,5,4,2,2]) (six 8 6 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x175 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x68 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 6 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x176 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixNode34x177 : Both (rowsShape [6,5,4,4]) (six 6 4 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x3_2_2_1_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x178 : Both (rowsShape [6,5,4,4,2,1]) (six 7 5 5 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x177 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x179 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 6 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x178 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x69 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 7 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x179 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x68 : ([3,3,3,1]++[3,1]).Perm [6,4,4] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x180 : Both (rowsShape [6,4,4]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion34x68
  exact E

private theorem sixNode34x181 : Both (rowsShape [6,5,4,4,2,1]) (six 7 5 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x180 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x182 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 6 4 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x70 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 7 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x182 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x183 : Both (rowsShape [6,5,4,4,2,2]) (six 7 5 5 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x177 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x42
  exact E

private theorem sixNode34x184 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 6 4 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x183 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x71 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 7 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x184 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x185 : Both (rowsShape [6,6,4,4,2,2]) (six 7 5 5 3 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x180 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x60
  exact E

private theorem sixNode34x186 : Both (rowsShape [9,7,5,4,2,2]) (six 8 6 6 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x185 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x72 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 7 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x186 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x69 : ([4,4,2]++[1]).Perm [4,4,2,1] ∨ ConjugateTable ([4,4,2]++[1]) [4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x187 : Both (rowsShape [4,4,2,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion34x69
  exact E

private theorem sixMotion34x70 : ([4,4,2,1]++[4,4]).Perm [6,5,4,4] ∨ ConjugateTable ([4,4,2,1]++[4,4]) [6,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x188 : Both (rowsShape [6,5,4,4]) (six 6 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixNode34x187 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x70
  exact E

private theorem sixNode34x189 : Both (rowsShape [6,5,4,4,2,2]) (six 7 5 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x188 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x42
  exact E

private theorem sixNode34x190 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 6 5 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x189 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x73 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 7 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x190 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x71 : ([4,3,2,1]++[3,3]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x191 : Both (rowsShape [6,5,4,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion34x71
  exact E

private theorem sixNode34x192 : Both (rowsShape [6,5,4,4,3,1,1]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x191 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion34x62
  exact E

private theorem sixNode34x193 : Both (rowsShape [9,7,5,4,2,1]) (six 8 6 6 6 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x192 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x74 : Both (rowsShape (finiteSourceRows 24)) (six 9 7 7 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x193 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x194 : Both (rowsShape [6,5,2]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion34x19
  exact E

private theorem sixNode34x195 : Both (rowsShape [6,5,4,4,2,1]) (six 7 6 3 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x194 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x196 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 4 3 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x195 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x75 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x197 : Both (rowsShape [6,5,4,4,2,1]) (six 7 6 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x194 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x198 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 4 4 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x76 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x198 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x199 : Both (rowsShape [6,5,4,4,2,2]) (six 7 6 3 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x194 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion34x21
  exact E

private theorem sixNode34x200 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x199 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x77 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x201 : Both (rowsShape [6,5,4,4]) (six 6 5 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x202 : Both (rowsShape [6,5,4,4,2,1]) (six 7 6 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x201 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x203 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 5 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x202 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x78 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x203 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x204 : Both (rowsShape [6,4,4]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion34x68
  exact E

private theorem sixNode34x205 : Both (rowsShape [6,5,4,4,2,1]) (six 7 6 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x204 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x206 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 5 4 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x79 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x207 : Both (rowsShape [6,5,4,4,2,2]) (six 7 6 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x201 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x42
  exact E

private theorem sixNode34x208 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 5 4 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x207 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x80 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x208 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x209 : Both (rowsShape [6,6,4,4,2,2]) (six 7 6 4 3 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x204 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x60
  exact E

private theorem sixNode34x210 : Both (rowsShape [9,7,5,4,2,2]) (six 8 7 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x209 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x81 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 6 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x210 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixNode34x211 : Both (rowsShape [6,5,2,2]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[6,5,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_2_1x3_2_1_1 (by decide) sixMotion34x53
  exact E

private theorem sixNode34x212 : Both (rowsShape [6,5,4,4,2,2]) (six 7 6 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x211 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x54
  exact E

private theorem sixNode34x213 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 5 5 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x212 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x82 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x213 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x214 : Both (rowsShape [6,5,4,4]) (six 6 5 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x3_3_2_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x215 : Both (rowsShape [6,5,4,4,2,1]) (six 7 6 5 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x214 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x216 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 6 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x215 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x83 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x216 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x72 : ([4,4,2]++[4,4,2]).Perm [6,6,4,4] ∨ ConjugateTable ([4,4,2]++[4,4,2]) [6,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x217 : Both (rowsShape [6,6,4,4]) (six 6 5 4 2 2 1) := by
  have E := six_join (w:=[6,6,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion34x72
  exact E

private theorem sixMotion34x73 : ([6,6,4,4]++[2,1]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,6,4,4]++[2,1]) [6,5,4,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x218 : Both (rowsShape [6,5,4,4,2,2]) (six 7 6 5 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x217 sixAtom2_1x1_1_1 (by decide) sixMotion34x73
  exact E

private theorem sixNode34x219 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 6 3 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x218 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x84 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 7 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x219 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x220 : Both (rowsShape [6,5,4,4,2,2]) (six 7 6 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x214 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x42
  exact E

private theorem sixNode34x221 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 6 4 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x220 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x85 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 7 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x221 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x222 : Both (rowsShape [6,5,4,1]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion34x66
  exact E

private theorem sixNode34x223 : Both (rowsShape [6,5,4,4,3,1,1]) (six 7 6 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x222 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion34x62
  exact E

private theorem sixNode34x224 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 6 5 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x223 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x86 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 7 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x224 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x225 : Both (rowsShape [6,5,4,4]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x226 : Both (rowsShape [6,5,4,4,2,1]) (six 7 6 6 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x225 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x227 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 7 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x226 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x87 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 8 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x227 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x228 : Both (rowsShape [6,5,4,4,2,2]) (six 7 6 6 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x225 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x42
  exact E

private theorem sixNode34x229 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 7 3 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x228 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x88 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 8 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x229 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x74 : ([4,3,3]++[3,2,1]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,3]++[3,2,1]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x230 : Both (rowsShape [6,5,4,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion34x74
  exact E

private theorem sixNode34x231 : Both (rowsShape [6,5,4,4,3,1,1]) (six 7 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x230 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion34x62
  exact E

private theorem sixNode34x232 : Both (rowsShape [9,7,5,4,2,1]) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x231 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x89 : Both (rowsShape (finiteSourceRows 24)) (six 9 8 8 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x232 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x233 : Both (rowsShape [6,5,4,4,2,1]) (six 7 7 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x94 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x234 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 3 3 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x233 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x90 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x234 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x235 : Both (rowsShape [6,4,4]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion34x68
  exact E

private theorem sixNode34x236 : Both (rowsShape [6,5,4,4,2,1]) (six 7 7 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x235 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x237 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 4 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x236 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x91 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x237 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x238 : Both (rowsShape [6,5,4,4,2,1]) (six 7 7 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x235 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x239 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 4 4 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x238 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x92 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x239 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x240 : Both (rowsShape [6,5,4,4,2,2]) (six 7 7 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x235 sixAtom5_2_2x2_2_2_2_1 (by decide) sixMotion34x59
  exact E

private theorem sixNode34x241 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 4 4 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x240 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x93 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x241 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x242 : Both (rowsShape [6,6,4,4,2,2]) (six 7 7 3 3 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x235 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x60
  exact E

private theorem sixNode34x243 : Both (rowsShape [9,7,5,4,2,2]) (six 8 8 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x242 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x94 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x243 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixMotion34x75 : ([3,3,3,1]++[3,2]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,1]++[3,2]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x244 : Both (rowsShape [6,5,4]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion34x75
  exact E

private theorem sixNode34x245 : Both (rowsShape [6,5,4,4,2,1]) (six 7 7 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x244 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x246 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 5 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x245 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x95 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x246 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x247 : Both (rowsShape [6,5,4,4,2,2]) (six 7 7 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x244 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion34x64
  exact E

private theorem sixNode34x248 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 5 3 3 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x247 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x96 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x248 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x249 : Both (rowsShape [6,5,2,2]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[6,5,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_2_1x3_3_1 (by decide) sixMotion34x53
  exact E

private theorem sixNode34x250 : Both (rowsShape [6,5,4,4,2,2]) (six 7 7 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x249 sixAtom4_4x2_2_2_2 (by decide) sixMotion34x54
  exact E

private theorem sixNode34x251 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 5 4 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x250 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x97 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x251 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x252 : Both (rowsShape [6,5,4,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x2_2_1_1 (by decide) sixMotion34x74
  exact E

private theorem sixNode34x253 : Both (rowsShape [6,5,4,4,3,1,1]) (six 7 7 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x252 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion34x62
  exact E

private theorem sixNode34x254 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 5 5 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x253 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x98 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 6 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x254 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x255 : Both (rowsShape [6,5,4,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion34x74
  exact E

private theorem sixMotion34x76 : ([6,5,4,1]++[4,2]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,4,1]++[4,2]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x256 : Both (rowsShape [6,5,4,4,2,1]) (six 7 7 5 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x255 sixAtom4_2x2_2_2 (by decide) sixMotion34x76
  exact E

private theorem sixNode34x257 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 6 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x256 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x99 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x257 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x77 : ([3,3,2]++[3,3,2]).Perm [6,6,4] ∨ ConjugateTable ([3,3,2]++[3,3,2]) [6,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x258 : Both (rowsShape [6,6,4]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[6,6,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x3_3_2 (by decide) sixMotion34x77
  exact E

private theorem sixMotion34x78 : ([6,6,4]++[4,2,1]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,6,4]++[4,2,1]) [6,5,4,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x259 : Both (rowsShape [6,5,4,4,2,2]) (six 7 7 5 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x258 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion34x78
  exact E

private theorem sixNode34x260 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 6 3 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x259 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x100 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 7 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x260 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x261 : Both (rowsShape [6,5,4,4,3,1,1]) (six 7 7 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x255 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion34x62
  exact E

private theorem sixNode34x262 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 6 4 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x261 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x101 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 7 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x262 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x79 : ([3,3,2]++[4,4,1]).Perm [6,5,4,2] ∨ ConjugateTable ([3,3,2]++[4,4,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x263 : Both (rowsShape [6,5,4,2]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion34x79
  exact E

private theorem sixMotion34x80 : ([6,5,4,2]++[4,2]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([6,5,4,2]++[4,2]) [6,5,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x264 : Both (rowsShape [6,5,4,4,2,2]) (six 7 7 6 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x263 sixAtom4_2x2_2_2 (by decide) sixMotion34x80
  exact E

private theorem sixNode34x265 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 7 2 2 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x264 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x102 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 8 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x265 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x81 : ([4,3,1]++[2,1]).Perm [5,3,2,1] ∨ ConjugateTable ([4,3,1]++[2,1]) [5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x266 : Both (rowsShape [5,3,2,1]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[5,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion34x81
  exact E

private theorem sixMotion34x82 : ([5,3,2,1]++[3,3]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,2,1]++[3,3]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x267 : Both (rowsShape [6,5,4,1,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,1,1]) sixNode34x266 sixAtom3_3x2_2_2 (by decide) sixMotion34x82
  exact E

private theorem sixMotion34x83 : ([6,5,4,1,1]++[4,3]).Perm [6,5,4,4,3,1,1] ∨ ConjugateTable ([6,5,4,1,1]++[4,3]) [6,5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x268 : Both (rowsShape [6,5,4,4,3,1,1]) (six 7 7 6 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x267 sixAtom4_3x2_2_2_1 (by decide) sixMotion34x83
  exact E

private theorem sixNode34x269 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 7 3 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x268 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x103 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 8 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x269 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x84 : ([4,3,2]++[4,4,1]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x270 : Both (rowsShape [6,5,4,3]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion34x84
  exact E

private theorem sixMotion34x85 : ([6,5,4,3]++[4,1,1]).Perm [6,5,4,4,3,1,1] ∨ ConjugateTable ([6,5,4,3]++[4,1,1]) [6,5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x271 : Both (rowsShape [6,5,4,4,3,1,1]) (six 7 7 7 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode34x270 sixAtom4_1_1x2_2_2 (by decide) sixMotion34x85
  exact E

private theorem sixNode34x272 : Both (rowsShape [9,7,5,4,2,1]) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x271 sixAtom2_2x1_1_1_1 (by decide) sixMotion34x48
  exact E

private theorem sixPath34x104 : Both (rowsShape (finiteSourceRows 24)) (six 9 9 9 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x272 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x273 : Both (rowsShape [6,5,4,4]) (six 7 4 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x274 : Both (rowsShape [6,5,4,4,2,1]) (six 8 5 3 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x273 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x275 : Both (rowsShape [9,7,5,4,2,1]) (six 9 6 4 3 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x274 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x105 : Both (rowsShape (finiteSourceRows 24)) (six 10 7 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x275 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x276 : Both (rowsShape [6,5,2]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion34x19
  exact E

private theorem sixNode34x277 : Both (rowsShape [6,5,4,4,2,1]) (six 8 5 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x276 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion34x20
  exact E

private theorem sixNode34x278 : Both (rowsShape [9,7,5,4,2,1]) (six 9 6 4 4 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x277 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x106 : Both (rowsShape (finiteSourceRows 24)) (six 10 7 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x278 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x86 : ([3,3,3,1]++[3]).Perm [5,4,4] ∨ ConjugateTable ([3,3,3,1]++[3]) [5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x279 : Both (rowsShape [5,4,4]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion34x86
  exact E

private theorem sixMotion34x87 : ([5,4,4]++[6,2,2]).Perm [6,5,4,4,2,2] ∨ ConjugateTable ([5,4,4]++[6,2,2]) [6,5,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x280 : Both (rowsShape [6,5,4,4,2,2]) (six 8 5 3 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,2]) sixNode34x279 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x87
  exact E

private theorem sixNode34x281 : Both (rowsShape [9,7,5,4,2,1]) (six 9 6 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x280 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x22
  exact E

private theorem sixPath34x107 : Both (rowsShape (finiteSourceRows 24)) (six 10 7 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x281 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x282 : Both (rowsShape [6,5,4,4]) (six 7 4 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x3_2_2_1_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x283 : Both (rowsShape [6,5,4,4,2,1]) (six 8 5 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x282 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x284 : Both (rowsShape [9,7,5,4,2,1]) (six 9 6 5 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x283 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x108 : Both (rowsShape (finiteSourceRows 24)) (six 10 7 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x284 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x285 : Both (rowsShape [6,4,4]) (six 6 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion34x68
  exact E

private theorem sixNode34x286 : Both (rowsShape [6,5,4,4,2,1]) (six 8 5 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x285 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x287 : Both (rowsShape [9,7,5,4,2,1]) (six 9 6 5 4 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x286 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x109 : Both (rowsShape (finiteSourceRows 24)) (six 10 7 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x287 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x288 : Both (rowsShape [6,6,4,4,2,2]) (six 8 5 4 3 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x285 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x60
  exact E

private theorem sixNode34x289 : Both (rowsShape [9,7,5,4,2,2]) (six 9 6 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x288 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x110 : Both (rowsShape (finiteSourceRows 24)) (six 10 7 6 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x289 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixNode34x290 : Both (rowsShape [6,5,4,4]) (six 7 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x4_2_2_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x291 : Both (rowsShape [6,5,4,4,2,1]) (six 8 5 5 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x290 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x292 : Both (rowsShape [9,7,5,4,2,1]) (six 9 6 6 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x291 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x111 : Both (rowsShape (finiteSourceRows 24)) (six 10 7 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x292 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x293 : Both (rowsShape [6,5,4,4,2,1]) (six 8 6 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x156 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion34x8
  exact E

private theorem sixNode34x294 : Both (rowsShape [9,7,5,4,2,1]) (six 9 7 3 3 3 3) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x293 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x112 : Both (rowsShape (finiteSourceRows 24)) (six 10 8 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x294 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x295 : Both (rowsShape [6,5,4,4]) (six 7 5 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x296 : Both (rowsShape [6,5,4,4,2,1]) (six 8 6 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x295 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x297 : Both (rowsShape [9,7,5,4,2,1]) (six 9 7 4 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x296 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x113 : Both (rowsShape (finiteSourceRows 24)) (six 10 8 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x297 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x298 : Both (rowsShape [6,4,4]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion34x68
  exact E

private theorem sixNode34x299 : Both (rowsShape [6,5,4,4,2,1]) (six 8 6 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x298 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x300 : Both (rowsShape [9,7,5,4,2,1]) (six 9 7 4 4 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x299 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x114 : Both (rowsShape (finiteSourceRows 24)) (six 10 8 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x300 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x301 : Both (rowsShape [6,6,4,4,2,2]) (six 8 6 3 3 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,2]) sixNode34x298 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion34x60
  exact E

private theorem sixNode34x302 : Both (rowsShape [9,7,5,4,2,2]) (six 9 7 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,4,2,2]) sixNode34x301 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x45
  exact E

private theorem sixPath34x115 : Both (rowsShape (finiteSourceRows 24)) (six 10 8 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x302 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion34x25
  exact E

private theorem sixNode34x303 : Both (rowsShape [6,5,4,4]) (six 7 5 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x3_3_2_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x304 : Both (rowsShape [6,5,4,4,2,1]) (six 8 6 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x303 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x305 : Both (rowsShape [9,7,5,4,2,1]) (six 9 7 5 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x304 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x116 : Both (rowsShape (finiteSourceRows 24)) (six 10 8 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x305 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x306 : Both (rowsShape [6,5,4,4]) (six 7 5 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x307 : Both (rowsShape [6,5,4,4,2,1]) (six 8 6 5 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x306 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x308 : Both (rowsShape [9,7,5,4,2,1]) (six 9 7 6 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x307 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x117 : Both (rowsShape (finiteSourceRows 24)) (six 10 8 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x308 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x309 : Both (rowsShape [6,5,4]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion34x75
  exact E

private theorem sixNode34x310 : Both (rowsShape [6,5,4,4,2,1]) (six 8 7 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x309 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x311 : Both (rowsShape [9,7,5,4,2,1]) (six 9 8 3 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x310 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x118 : Both (rowsShape (finiteSourceRows 24)) (six 10 9 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x311 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x312 : Both (rowsShape [6,5,4,4,2,1]) (six 8 7 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x309 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x313 : Both (rowsShape [9,7,5,4,2,1]) (six 9 8 4 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x312 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x119 : Both (rowsShape (finiteSourceRows 24)) (six 10 9 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x313 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x314 : Both (rowsShape [6,5,4,4]) (six 7 6 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x4_4_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x315 : Both (rowsShape [6,5,4,4,2,1]) (six 8 7 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x314 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x316 : Both (rowsShape [9,7,5,4,2,1]) (six 9 8 5 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x315 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x120 : Both (rowsShape (finiteSourceRows 24)) (six 10 9 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x316 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x317 : Both (rowsShape [6,5,4,4,2,1]) (six 8 8 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x235 sixAtom5_2_1x3_3_1_1 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x318 : Both (rowsShape [9,7,5,4,2,1]) (six 9 9 3 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x317 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x121 : Both (rowsShape (finiteSourceRows 24)) (six 10 10 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x318 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x319 : Both (rowsShape [6,5,4,1]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x3_3 (by decide) sixMotion34x74
  exact E

private theorem sixNode34x320 : Both (rowsShape [6,5,4,4,2,1]) (six 8 8 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x319 sixAtom4_2x2_2_2 (by decide) sixMotion34x76
  exact E

private theorem sixNode34x321 : Both (rowsShape [9,7,5,4,2,1]) (six 9 9 4 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x320 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x122 : Both (rowsShape (finiteSourceRows 24)) (six 10 10 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x321 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x88 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode34x322 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion34x88
  exact E

private theorem sixMotion34x89 : ([3,3,3,2]++[3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,2]++[3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x323 : Both (rowsShape [6,5,4]) (six 7 4 1 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixNode34x322 sixAtom3_1x2_2 (by decide) sixMotion34x89
  exact E

private theorem sixNode34x324 : Both (rowsShape [6,5,4,4,2,1]) (six 9 6 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x323 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x325 : Both (rowsShape [9,7,5,4,2,1]) (six 10 7 3 3 3 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x324 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x123 : Both (rowsShape (finiteSourceRows 24)) (six 11 8 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x325 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x326 : Both (rowsShape [4,4,2,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,2,1]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion34x69
  exact E

private theorem sixNode34x327 : Both (rowsShape [6,5,4,4]) (six 8 5 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixNode34x326 sixAtom4_4x3_3_1_1 (by decide) sixMotion34x70
  exact E

private theorem sixNode34x328 : Both (rowsShape [6,5,4,4,2,1]) (six 9 6 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x327 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x329 : Both (rowsShape [9,7,5,4,2,1]) (six 10 7 4 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x328 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x124 : Both (rowsShape (finiteSourceRows 24)) (six 11 8 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x329 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixMotion34x90 : ([4,3,3]++[3]).Perm [4,4,4,1] ∨ ConjugateTable ([4,3,3]++[3]) [4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x330 : Both (rowsShape [4,4,4,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion34x90
  exact E

private theorem sixMotion34x91 : ([4,4,4,1]++[4,2]).Perm [6,5,4,4] ∨ ConjugateTable ([4,4,4,1]++[4,2]) [6,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode34x331 : Both (rowsShape [6,5,4,4]) (six 8 5 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixNode34x330 sixAtom4_2x2_2_2 (by decide) sixMotion34x91
  exact E

private theorem sixNode34x332 : Both (rowsShape [6,5,4,4,2,1]) (six 9 6 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x331 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x333 : Both (rowsShape [9,7,5,4,2,1]) (six 10 7 5 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x332 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x125 : Both (rowsShape (finiteSourceRows 24)) (six 11 8 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x333 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x334 : Both (rowsShape [6,5,4,4,2,1]) (six 9 7 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x298 sixAtom5_2_1x3_3_1_1 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x335 : Both (rowsShape [9,7,5,4,2,1]) (six 10 8 3 3 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x334 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x126 : Both (rowsShape (finiteSourceRows 24)) (six 11 9 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x335 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x336 : Both (rowsShape [6,5,4,4]) (six 8 6 2 1 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_4_1x4_4_1 (by decide) sixMotion34x39
  exact E

private theorem sixNode34x337 : Both (rowsShape [6,5,4,4,2,1]) (six 9 7 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x336 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x338 : Both (rowsShape [9,7,5,4,2,1]) (six 10 8 4 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x337 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x127 : Both (rowsShape (finiteSourceRows 24)) (six 11 9 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x339 : Both (rowsShape [6,5,4,4,2,1]) (six 9 8 2 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x309 sixAtom4_2_1x3_3_1 (by decide) sixMotion34x33
  exact E

private theorem sixNode34x340 : Both (rowsShape [9,7,5,4,2,1]) (six 10 9 3 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x339 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x128 : Both (rowsShape (finiteSourceRows 24)) (six 11 10 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x340 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x341 : Both (rowsShape [6,5,4,4,2,1]) (six 9 9 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x235 sixAtom5_2_1x4_4 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x342 : Both (rowsShape [9,7,5,4,2,1]) (six 10 10 2 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x341 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x129 : Both (rowsShape (finiteSourceRows 24)) (six 11 11 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x342 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x343 : Both (rowsShape [6,5,4,4]) (six 9 6 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,4]) sixNode34x326 sixAtom4_4x4_4 (by decide) sixMotion34x70
  exact E

private theorem sixNode34x344 : Both (rowsShape [6,5,4,4,2,1]) (six 10 7 2 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x343 sixAtom2_1x1_1_1 (by decide) sixMotion34x40
  exact E

private theorem sixNode34x345 : Both (rowsShape [9,7,5,4,2,1]) (six 11 8 3 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x344 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x130 : Both (rowsShape (finiteSourceRows 24)) (six 12 9 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x345 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

private theorem sixNode34x346 : Both (rowsShape [6,5,4,4,2,1]) (six 10 8 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode34x298 sixAtom5_2_1x4_4 (by decide) sixMotion34x58
  exact E

private theorem sixNode34x347 : Both (rowsShape [9,7,5,4,2,1]) (six 11 9 2 2 2 2) := by
  have E := six_join (w:=[9,7,5,4,2,1]) sixNode34x346 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x6
  exact E

private theorem sixPath34x131 : Both (rowsShape (finiteSourceRows 24)) (six 12 10 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 24)) sixNode34x347 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion34x2
  exact E

theorem sixEx34_valid : ∀ x ∈ sixEx34, SixLabel.valid 24 x := by
  simp only [sixEx34,List.forall_mem_cons]
  exact ⟨sixPath34x0,
    sixPath34x1,
    sixPath34x2,
    sixPath34x3,
    sixPath34x4,
    sixPath34x5,
    sixPath34x6,
    sixPath34x7,
    sixPath34x8,
    sixPath34x9,
    sixPath34x10,
    sixPath34x11,
    sixPath34x12,
    sixPath34x13,
    sixPath34x14,
    sixPath34x15,
    sixPath34x16,
    sixPath34x17,
    sixPath34x18,
    sixPath34x19,
    sixPath34x20,
    sixPath34x21,
    sixPath34x22,
    sixPath34x23,
    sixPath34x24,
    sixPath34x25,
    sixPath34x26,
    sixPath34x27,
    sixPath34x28,
    sixPath34x29,
    sixPath34x30,
    sixPath34x31,
    sixPath34x32,
    sixPath34x33,
    sixPath34x34,
    sixPath34x35,
    sixPath34x36,
    sixPath34x37,
    sixPath34x38,
    sixPath34x39,
    sixPath34x40,
    sixPath34x41,
    sixPath34x42,
    sixPath34x43,
    sixPath34x44,
    sixPath34x45,
    sixPath34x46,
    sixPath34x47,
    sixPath34x48,
    sixPath34x49,
    sixPath34x50,
    sixPath34x51,
    sixPath34x52,
    sixPath34x53,
    sixPath34x54,
    sixPath34x55,
    sixPath34x56,
    sixPath34x57,
    sixPath34x58,
    sixPath34x59,
    sixPath34x60,
    sixPath34x61,
    sixPath34x62,
    sixPath34x63,
    sixPath34x64,
    sixPath34x65,
    sixPath34x66,
    sixPath34x67,
    sixPath34x68,
    sixPath34x69,
    sixPath34x70,
    sixPath34x71,
    sixPath34x72,
    sixPath34x73,
    sixPath34x74,
    sixPath34x75,
    sixPath34x76,
    sixPath34x77,
    sixPath34x78,
    sixPath34x79,
    sixPath34x80,
    sixPath34x81,
    sixPath34x82,
    sixPath34x83,
    sixPath34x84,
    sixPath34x85,
    sixPath34x86,
    sixPath34x87,
    sixPath34x88,
    sixPath34x89,
    sixPath34x90,
    sixPath34x91,
    sixPath34x92,
    sixPath34x93,
    sixPath34x94,
    sixPath34x95,
    sixPath34x96,
    sixPath34x97,
    sixPath34x98,
    sixPath34x99,
    sixPath34x100,
    sixPath34x101,
    sixPath34x102,
    sixPath34x103,
    sixPath34x104,
    sixPath34x105,
    sixPath34x106,
    sixPath34x107,
    sixPath34x108,
    sixPath34x109,
    sixPath34x110,
    sixPath34x111,
    sixPath34x112,
    sixPath34x113,
    sixPath34x114,
    sixPath34x115,
    sixPath34x116,
    sixPath34x117,
    sixPath34x118,
    sixPath34x119,
    sixPath34x120,
    sixPath34x121,
    sixPath34x122,
    sixPath34x123,
    sixPath34x124,
    sixPath34x125,
    sixPath34x126,
    sixPath34x127,
    sixPath34x128,
    sixPath34x129,
    sixPath34x130,
    sixPath34x131,by simp⟩

#print axioms sixEx34_valid
end
end KiwiLean.S0047.FiniteCore
