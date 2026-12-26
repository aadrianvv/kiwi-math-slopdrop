import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion30
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 31. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion31x0 : ([4,3,3,1,1]++[1]).Perm [6,3,3,1] ∨ ConjugateTable ([4,3,3,1,1]++[1]) [6,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x0 : Both (rowsShape [6,3,3,1]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[6,3,3,1]) sixAtom4_3_3_1_1x2_2_2_2_2_2 sixAtom1x1 (by decide) sixMotion31x0
  exact E

private theorem sixMotion31x1 : ([6,3,3,1]++[4,4,2,1,1]).Perm [9,6,5,3,1,1] ∨ ConjugateTable ([6,3,3,1]++[4,4,2,1,1]) [9,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x1 : Both (rowsShape [9,6,5,3,1,1]) (six 5 4 4 4 4 4) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x0 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion31x1
  exact E

private theorem sixMotion31x2 : ([9,6,5,3,1,1]++[3,2,1]).Perm (finiteSourceRows 21) ∨ ConjugateTable ([9,6,5,3,1,1]++[3,2,1]) (finiteSourceRows 21) :=
  by decide +kernel

private theorem sixPath31x0 : Both (rowsShape (finiteSourceRows 21)) (six 6 5 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x3 : ([4,3,1]++[3,2,1]).Perm [6,4,3,1] ∨ ConjugateTable ([4,3,1]++[3,2,1]) [6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x2 : Both (rowsShape [6,4,3,1]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x3
  exact E

private theorem sixMotion31x4 : ([6,4,3,1]++[4,3,2,1,1]).Perm [9,6,5,3,1,1] ∨ ConjugateTable ([6,4,3,1]++[4,3,2,1,1]) [9,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x3 : Both (rowsShape [9,6,5,3,1,1]) (six 5 5 4 4 4 3) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x2 ⟨true,sixAtom4_3_2_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion31x4
  exact E

private theorem sixPath31x1 : Both (rowsShape (finiteSourceRows 21)) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x5 : ([4,3,1,1]++[2,2]).Perm [6,4,2,1] ∨ ConjugateTable ([4,3,1,1]++[2,2]) [6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x4 : Both (rowsShape [6,4,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,4,2,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion31x5
  exact E

private theorem sixMotion31x6 : ([6,4,2,1]++[4,3,3,1,1]).Perm [9,6,5,3,1,1] ∨ ConjugateTable ([6,4,2,1]++[4,3,3,1,1]) [9,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x5 : Both (rowsShape [9,6,5,3,1,1]) (six 5 5 5 4 3 3) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x4 ⟨true,sixAtom4_3_3_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion31x6
  exact E

private theorem sixPath31x2 : Both (rowsShape (finiteSourceRows 21)) (six 6 6 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x7 : ([3,3,2,1]++[3,3,3,1,1]).Perm [9,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3,1,1]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x6 : Both (rowsShape [9,6,5]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion31x7
  exact E

private theorem sixMotion31x8 : ([9,6,5]++[3,1,1]).Perm [9,6,5,3,1,1] ∨ ConjugateTable ([9,6,5]++[3,1,1]) [9,6,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x7 : Both (rowsShape [9,6,5,3,1,1]) (six 5 5 5 4 4 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x6 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x3 : Both (rowsShape (finiteSourceRows 21)) (six 6 6 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x9 : ([3,3,2,1,1]++[3,3,3,1]).Perm [9,6,5] ∨ ConjugateTable ([3,3,2,1,1]++[3,3,3,1]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x8 : Both (rowsShape [9,6,5]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion31x9
  exact E

private theorem sixNode31x9 : Both (rowsShape [9,6,5,3,1,1]) (six 5 5 5 5 3 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x8 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x4 : Both (rowsShape (finiteSourceRows 21)) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x10 : Both (rowsShape [9,6,5]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion31x9
  exact E

private theorem sixNode31x11 : Both (rowsShape [9,6,5,3,1,1]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x10 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x5 : Both (rowsShape (finiteSourceRows 21)) (six 6 6 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x10 : ([5,4,2]++[3,1,1]).Perm [6,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,1,1]) [6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x12 : Both (rowsShape [6,4,3,2,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[6,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x10
  exact E

private theorem sixMotion31x11 : ([6,4,3,2,1]++[5,3,1,1]).Perm [9,6,5,3,2,1] ∨ ConjugateTable ([6,4,3,2,1]++[5,3,1,1]) [9,6,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x13 : Both (rowsShape [9,6,5,3,2,1]) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=[9,6,5,3,2,1]) sixNode31x12 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion31x11
  exact E

private theorem sixMotion31x12 : ([9,6,5,3,2,1]++[3,1,1]).Perm (finiteSourceRows 21) ∨ ConjugateTable ([9,6,5,3,2,1]++[3,1,1]) (finiteSourceRows 21) :=
  by decide +kernel

private theorem sixPath31x6 : Both (rowsShape (finiteSourceRows 21)) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x13 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x12
  exact E

private theorem sixMotion31x13 : ([4,3,1]++[5,4,1]).Perm [6,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[5,4,1]) [6,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x14 : Both (rowsShape [6,4,4,3,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[6,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion31x13
  exact E

private theorem sixMotion31x14 : ([6,4,4,3,1]++[1]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,4,3,1]++[1]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x15 : Both (rowsShape [6,4,4,3,1,1]) (six 5 4 3 3 2 2) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x14 sixAtom1x1 (by decide) sixMotion31x14
  exact E

private theorem sixMotion31x15 : ([6,4,4,3,1,1]++[3,2,1]).Perm [9,6,5,3,1,1] ∨ ConjugateTable ([6,4,4,3,1,1]++[3,2,1]) [9,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x16 : Both (rowsShape [9,6,5,3,1,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x7 : Both (rowsShape (finiteSourceRows 21)) (six 7 6 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x17 : Both (rowsShape [6,4,4,3,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[6,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion31x13
  exact E

private theorem sixNode31x18 : Both (rowsShape [6,4,4,3,1,1]) (six 5 4 3 3 3 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x17 sixAtom1x1 (by decide) sixMotion31x14
  exact E

private theorem sixNode31x19 : Both (rowsShape [9,6,5,3,1,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x8 : Both (rowsShape (finiteSourceRows 21)) (six 7 6 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x16 : ([5,4,1]++[3,2,1]).Perm [6,4,3,2,1] ∨ ConjugateTable ([5,4,1]++[3,2,1]) [6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x20 : Both (rowsShape [6,4,3,2,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[6,4,3,2,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x16
  exact E

private theorem sixMotion31x17 : ([6,4,3,2,1]++[4,3,1,1]).Perm [9,6,5,3,1,1] ∨ ConjugateTable ([6,4,3,2,1]++[4,3,1,1]) [9,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x21 : Both (rowsShape [9,6,5,3,1,1]) (six 6 5 5 3 3 3) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x20 ⟨true,sixAtom4_3_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion31x17
  exact E

private theorem sixPath31x9 : Both (rowsShape (finiteSourceRows 21)) (six 7 6 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x22 : Both (rowsShape [9,6,5]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1_1x3_2_2_1_1_1 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion31x9
  exact E

private theorem sixNode31x23 : Both (rowsShape [9,6,5,3,1,1]) (six 6 5 5 4 3 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x22 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x10 : Both (rowsShape (finiteSourceRows 21)) (six 7 6 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x24 : Both (rowsShape [9,6,5]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1_1x3_2_2_1_1_1 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion31x9
  exact E

private theorem sixNode31x25 : Both (rowsShape [9,6,5,3,1,1]) (six 6 5 5 4 4 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x24 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x11 : Both (rowsShape (finiteSourceRows 21)) (six 7 6 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x18 : ([4,2,2,1,1]++[1]).Perm [6,3,1,1] ∨ ConjugateTable ([4,2,2,1,1]++[1]) [6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x26 : Both (rowsShape [6,3,1,1]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[6,3,1,1]) sixAtom4_2_2_1_1x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion31x18
  exact E

private theorem sixMotion31x19 : ([6,3,1,1]++[4,4]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,3,1,1]++[4,4]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x27 : Both (rowsShape [6,4,4,3,1,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x26 sixAtom4_4x2_2_2_2 (by decide) sixMotion31x19
  exact E

private theorem sixNode31x28 : Both (rowsShape [9,6,5,3,1,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x12 : Both (rowsShape (finiteSourceRows 21)) (six 7 6 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x29 : Both (rowsShape [9,6,5]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_3_1x3_2_2_2_1 (by decide) sixMotion31x9
  exact E

private theorem sixNode31x30 : Both (rowsShape [9,6,5,3,1,1]) (six 6 5 5 5 3 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x29 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x13 : Both (rowsShape (finiteSourceRows 21)) (six 7 6 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x20 : ([3,2,2,1]++[2,1]).Perm [6,4,1] ∨ ConjugateTable ([3,2,2,1]++[2,1]) [6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x31 : Both (rowsShape [6,4,1]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion31x20
  exact E

private theorem sixMotion31x21 : ([6,4,1]++[4,3,1]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,1]++[4,3,1]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x32 : Both (rowsShape [6,4,4,3,1,1]) (six 5 5 3 2 2 2) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x31 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion31x21
  exact E

private theorem sixNode31x33 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 4 3 3 3) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x14 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x22 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x34 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x22
  exact E

private theorem sixMotion31x23 : ([6,4,3]++[4,1,1]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,3]++[4,1,1]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x35 : Both (rowsShape [6,4,4,3,1,1]) (six 5 5 3 3 2 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x34 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion31x23
  exact E

private theorem sixNode31x36 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 4 4 3 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x15 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x24 : ([3,3,2]++[3,3,1]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x37 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion31x24
  exact E

private theorem sixMotion31x25 : ([3,3,3,3,2,1]++[3,1,1]).Perm [9,6,5] ∨ ConjugateTable ([3,3,3,3,2,1]++[3,1,1]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x38 : Both (rowsShape [9,6,5]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x37 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x25
  exact E

private theorem sixNode31x39 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x38 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x16 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x26 : ([3,3,1,1]++[3,3]).Perm [6,4,4] ∨ ConjugateTable ([3,3,1,1]++[3,3]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x40 : Both (rowsShape [6,4,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion31x26
  exact E

private theorem sixMotion31x27 : ([6,4,4]++[3,1,1]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,4]++[3,1,1]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x41 : Both (rowsShape [6,4,4,3,1,1]) (six 5 5 4 2 2 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x40 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x27
  exact E

private theorem sixNode31x42 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 5 3 3 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x17 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x43 : Both (rowsShape [6,4,4,3,1,1]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x31 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion31x21
  exact E

private theorem sixNode31x44 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 5 4 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x18 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x45 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion31x24
  exact E

private theorem sixNode31x46 : Both (rowsShape [9,6,5]) (six 5 5 4 3 2 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x45 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x25
  exact E

private theorem sixNode31x47 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 5 4 3 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x46 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x19 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x48 : Both (rowsShape [9,6,5]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_3_1x3_3_2_2 (by decide) sixMotion31x9
  exact E

private theorem sixNode31x49 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 5 5 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x48 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x20 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x28 : ([4,2,2,1]++[2,1]).Perm [6,4,1,1] ∨ ConjugateTable ([4,2,2,1]++[2,1]) [6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x50 : Both (rowsShape [6,4,1,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion31x28
  exact E

private theorem sixMotion31x29 : ([6,4,1,1]++[4,3]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,1,1]++[4,3]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x51 : Both (rowsShape [6,4,4,3,1,1]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x50 sixAtom4_3x2_2_2_1 (by decide) sixMotion31x29
  exact E

private theorem sixNode31x52 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 6 3 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x21 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x30 : ([3,3,2,1]++[3,3]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x53 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion31x30
  exact E

private theorem sixNode31x54 : Both (rowsShape [9,6,5]) (six 5 5 5 2 2 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x25
  exact E

private theorem sixNode31x55 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x54 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x22 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 7 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x56 : Both (rowsShape [9,6,5]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_3_1x3_3_3_1 (by decide) sixMotion31x9
  exact E

private theorem sixNode31x57 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 6 4 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x56 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x23 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 7 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x31 : ([4,3,1,1]++[4,4]).Perm [6,4,4,3] ∨ ConjugateTable ([4,3,1,1]++[4,4]) [6,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x58 : Both (rowsShape [6,4,4,3]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,4,4,3]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion31x31
  exact E

private theorem sixMotion31x32 : ([6,4,4,3]++[3,2,1,1,1]).Perm [9,6,5,3,1,1] ∨ ConjugateTable ([6,4,4,3]++[3,2,1,1,1]) [9,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x59 : Both (rowsShape [9,6,5,3,1,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x58 sixAtom3_2_1_1_1x2_2_2_2 (by decide) sixMotion31x32
  exact E

private theorem sixPath31x24 : Both (rowsShape (finiteSourceRows 21)) (six 7 7 7 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x60 : Both (rowsShape [6,4,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[6,4,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion31x20
  exact E

private theorem sixNode31x61 : Both (rowsShape [6,4,4,3,1,1]) (six 6 5 2 2 2 2) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x60 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion31x21
  exact E

private theorem sixNode31x62 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 3 3 3 3) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x25 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x33 : ([3,3,3,1]++[3,1]).Perm [6,4,4] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x63 : Both (rowsShape [6,4,4]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion31x33
  exact E

private theorem sixNode31x64 : Both (rowsShape [6,4,4,3,1,1]) (six 6 5 3 2 2 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x63 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x27
  exact E

private theorem sixNode31x65 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 4 3 3 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x26 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x66 : Both (rowsShape [6,4,4,3,1,1]) (six 6 5 3 3 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x60 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion31x21
  exact E

private theorem sixNode31x67 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 4 4 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x27 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x34 : ([3,3,3,1]++[3,2]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,1]++[3,2]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x68 : Both (rowsShape [3,3,3,3,2,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion31x34
  exact E

private theorem sixNode31x69 : Both (rowsShape [9,6,5]) (six 6 5 3 3 2 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x68 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x25
  exact E

private theorem sixNode31x70 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 4 4 3 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x69 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x28 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x71 : Both (rowsShape [6,4,1,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion31x28
  exact E

private theorem sixNode31x72 : Both (rowsShape [6,4,4,3,1,1]) (six 6 5 4 2 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x71 sixAtom4_3x2_2_2_1 (by decide) sixMotion31x29
  exact E

private theorem sixNode31x73 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 5 3 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x29 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x73 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x74 : Both (rowsShape [3,3,3,3,2,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion31x30
  exact E

private theorem sixNode31x75 : Both (rowsShape [9,6,5]) (six 6 5 4 2 2 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x25
  exact E

private theorem sixNode31x76 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 5 3 3 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x75 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x30 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x35 : ([3,3,1,1]++[3,1]).Perm [3,3,3,1,1,1] ∨ ConjugateTable ([3,3,1,1]++[3,1]) [3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x77 : Both (rowsShape [3,3,3,1,1,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion31x35
  exact E

private theorem sixMotion31x36 : ([3,3,3,1,1,1]++[3,3,2]).Perm [9,6,5] ∨ ConjugateTable ([3,3,3,1,1,1]++[3,3,2]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x78 : Both (rowsShape [9,6,5]) (six 6 5 4 3 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x77 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion31x36
  exact E

private theorem sixNode31x79 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 5 4 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x78 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x31 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x37 : ([3,3,3,1]++[2,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,3,1]++[2,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x80 : Both (rowsShape [6,4,3]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion31x37
  exact E

private theorem sixNode31x81 : Both (rowsShape [6,4,4,3,1,1]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x80 sixAtom4_1_1x2_2_2 (by decide) sixMotion31x23
  exact E

private theorem sixNode31x82 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 6 2 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x32 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x38 : ([3,3,3,1]++[3,3,1]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[3,3,1]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x83 : Both (rowsShape [3,3,3,3,3,1,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion31x38
  exact E

private theorem sixMotion31x39 : ([3,3,3,3,3,1,1]++[2,1]).Perm [9,6,5] ∨ ConjugateTable ([3,3,3,3,3,1,1]++[2,1]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x84 : Both (rowsShape [9,6,5]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x83 sixAtom2_1x1_1_1 (by decide) sixMotion31x39
  exact E

private theorem sixNode31x85 : Both (rowsShape [9,6,5,3,1,1]) (six 7 6 6 3 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x84 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x33 : Both (rowsShape (finiteSourceRows 21)) (six 8 7 7 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x86 : Both (rowsShape [6,4,4]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion31x33
  exact E

private theorem sixNode31x87 : Both (rowsShape [6,4,4,3,1,1]) (six 6 6 2 2 2 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x86 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x27
  exact E

private theorem sixNode31x88 : Both (rowsShape [9,6,5,3,1,1]) (six 7 7 3 3 3 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x34 : Both (rowsShape (finiteSourceRows 21)) (six 8 8 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x40 : ([4,2,1,1]++[2,2]).Perm [6,4,1,1] ∨ ConjugateTable ([4,2,1,1]++[2,2]) [6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x89 : Both (rowsShape [6,4,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion31x40
  exact E

private theorem sixNode31x90 : Both (rowsShape [6,4,4,3,1,1]) (six 6 6 3 2 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x89 sixAtom4_3x2_2_2_1 (by decide) sixMotion31x29
  exact E

private theorem sixNode31x91 : Both (rowsShape [9,6,5,3,1,1]) (six 7 7 4 3 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x35 : Both (rowsShape (finiteSourceRows 21)) (six 8 8 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x91 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x92 : Both (rowsShape [3,3,3,3,2,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion31x34
  exact E

private theorem sixNode31x93 : Both (rowsShape [9,6,5]) (six 6 6 3 2 2 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x92 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x25
  exact E

private theorem sixNode31x94 : Both (rowsShape [9,6,5,3,1,1]) (six 7 7 4 3 3 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x93 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x36 : Both (rowsShape (finiteSourceRows 21)) (six 8 8 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x95 : Both (rowsShape [3,3,3,1,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion31x35
  exact E

private theorem sixNode31x96 : Both (rowsShape [9,6,5]) (six 6 6 3 3 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x95 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion31x36
  exact E

private theorem sixNode31x97 : Both (rowsShape [9,6,5,3,1,1]) (six 7 7 4 4 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x96 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x37 : Both (rowsShape (finiteSourceRows 21)) (six 8 8 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x97 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x98 : Both (rowsShape [6,4,3]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion31x37
  exact E

private theorem sixNode31x99 : Both (rowsShape [6,4,4,3,1,1]) (six 6 6 4 1 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x98 sixAtom4_1_1x2_2_2 (by decide) sixMotion31x23
  exact E

private theorem sixNode31x100 : Both (rowsShape [9,6,5,3,1,1]) (six 7 7 5 2 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x38 : Both (rowsShape (finiteSourceRows 21)) (six 8 8 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x101 : Both (rowsShape [3,3,3,3,3,1,1]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion31x38
  exact E

private theorem sixNode31x102 : Both (rowsShape [9,6,5]) (six 6 6 4 2 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x101 sixAtom2_1x1_1_1 (by decide) sixMotion31x39
  exact E

private theorem sixNode31x103 : Both (rowsShape [9,6,5,3,1,1]) (six 7 7 5 3 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x102 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x39 : Both (rowsShape (finiteSourceRows 21)) (six 8 8 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x41 : ([3,3,1,1]++[3,3,3]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,1,1]++[3,3,3]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x104 : Both (rowsShape [3,3,3,3,3,1,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion31x41
  exact E

private theorem sixNode31x105 : Both (rowsShape [9,6,5]) (six 6 6 5 1 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x104 sixAtom2_1x1_1_1 (by decide) sixMotion31x39
  exact E

private theorem sixNode31x106 : Both (rowsShape [9,6,5,3,1,1]) (six 7 7 6 2 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x105 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x40 : Both (rowsShape (finiteSourceRows 21)) (six 8 8 7 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x42 : ([3,3,2,1]++[3,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2,1]++[3,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x107 : Both (rowsShape [6,4,3]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion31x42
  exact E

private theorem sixNode31x108 : Both (rowsShape [6,4,4,3,1,1]) (six 7 6 2 2 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x107 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion31x23
  exact E

private theorem sixNode31x109 : Both (rowsShape [9,6,5,3,1,1]) (six 8 7 3 3 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x41 : Both (rowsShape (finiteSourceRows 21)) (six 9 8 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x110 : Both (rowsShape [3,3,3,3,2,1]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion31x34
  exact E

private theorem sixNode31x111 : Both (rowsShape [9,6,5]) (six 7 6 2 2 2 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x110 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x25
  exact E

private theorem sixNode31x112 : Both (rowsShape [9,6,5,3,1,1]) (six 8 7 3 3 3 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x111 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x42 : Both (rowsShape (finiteSourceRows 21)) (six 9 8 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x113 : Both (rowsShape [6,4,4,3,1,1]) (six 7 6 3 1 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x107 sixAtom4_1_1x2_2_2 (by decide) sixMotion31x23
  exact E

private theorem sixNode31x114 : Both (rowsShape [9,6,5,3,1,1]) (six 8 7 4 2 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x43 : Both (rowsShape (finiteSourceRows 21)) (six 9 8 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x114 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x115 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 5 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x3_2_1_1 (by decide) sixMotion31x38
  exact E

private theorem sixNode31x116 : Both (rowsShape [9,6,5]) (six 7 6 3 2 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x115 sixAtom2_1x1_1_1 (by decide) sixMotion31x39
  exact E

private theorem sixNode31x117 : Both (rowsShape [9,6,5,3,1,1]) (six 8 7 4 3 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x116 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x44 : Both (rowsShape (finiteSourceRows 21)) (six 9 8 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x117 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x43 : ([3,3,3,1]++[1]).Perm [3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[1]) [3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x118 : Both (rowsShape [3,3,3,1,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion31x43
  exact E

private theorem sixMotion31x44 : ([3,3,3,1,1]++[3,3]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1,1]++[3,3]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x119 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 5 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixNode31x118 sixAtom3_3x2_2_2 (by decide) sixMotion31x44
  exact E

private theorem sixNode31x120 : Both (rowsShape [9,6,5]) (six 7 6 4 1 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x119 sixAtom2_1x1_1_1 (by decide) sixMotion31x39
  exact E

private theorem sixNode31x121 : Both (rowsShape [9,6,5,3,1,1]) (six 8 7 5 2 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x120 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x45 : Both (rowsShape (finiteSourceRows 21)) (six 9 8 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x121 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x122 : Both (rowsShape [6,4,4,3,1,1]) (six 7 7 2 1 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x86 sixAtom3_1_1x2_2_1 (by decide) sixMotion31x27
  exact E

private theorem sixNode31x123 : Both (rowsShape [9,6,5,3,1,1]) (six 8 8 3 2 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x46 : Both (rowsShape (finiteSourceRows 21)) (six 9 9 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x45 : ([3,3,3,1]++[3,1]).Perm [3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x124 : Both (rowsShape [3,3,3,3,1,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion31x45
  exact E

private theorem sixMotion31x46 : ([3,3,3,3,1,1]++[3,2,1]).Perm [9,6,5] ∨ ConjugateTable ([3,3,3,3,1,1]++[3,2,1]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x125 : Both (rowsShape [9,6,5]) (six 7 7 2 2 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x124 sixAtom3_2_1x2_2_1_1 (by decide) sixMotion31x46
  exact E

private theorem sixNode31x126 : Both (rowsShape [9,6,5,3,1,1]) (six 8 8 3 3 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x125 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x47 : Both (rowsShape (finiteSourceRows 21)) (six 9 9 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x126 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x127 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 6 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x3_3_1 (by decide) sixMotion31x38
  exact E

private theorem sixNode31x128 : Both (rowsShape [9,6,5]) (six 7 7 3 1 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x127 sixAtom2_1x1_1_1 (by decide) sixMotion31x39
  exact E

private theorem sixNode31x129 : Both (rowsShape [9,6,5,3,1,1]) (six 8 8 4 2 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x128 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x48 : Both (rowsShape (finiteSourceRows 21)) (six 9 9 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x129 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x47 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x130 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion31x47
  exact E

private theorem sixMotion31x48 : ([4,3,3,1]++[3,1]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,1]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x131 : Both (rowsShape [6,4,4,1]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixNode31x130 sixAtom3_1x2_2 (by decide) sixMotion31x48
  exact E

private theorem sixMotion31x49 : ([6,4,4,1]++[3,1]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,4,1]++[3,1]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x132 : Both (rowsShape [6,4,4,3,1,1]) (six 8 7 1 1 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode31x131 sixAtom3_1x2_2 (by decide) sixMotion31x49
  exact E

private theorem sixNode31x133 : Both (rowsShape [9,6,5,3,1,1]) (six 9 8 2 2 2 2) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x132 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x15
  exact E

private theorem sixPath31x49 : Both (rowsShape (finiteSourceRows 21)) (six 10 9 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x133 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixNode31x134 : Both (rowsShape [3,3,3,3,3,1,1]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x4_3 (by decide) sixMotion31x38
  exact E

private theorem sixNode31x135 : Both (rowsShape [9,6,5]) (six 8 7 2 1 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x134 sixAtom2_1x1_1_1 (by decide) sixMotion31x39
  exact E

private theorem sixNode31x136 : Both (rowsShape [9,6,5,3,1,1]) (six 9 8 3 2 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x135 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x50 : Both (rowsShape (finiteSourceRows 21)) (six 10 9 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

private theorem sixMotion31x50 : ([3,3,2]++[3,1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x137 : Both (rowsShape [3,3,3,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion31x50
  exact E

private theorem sixMotion31x51 : ([3,3,3,2,1]++[3,1]).Perm [3,3,3,3,2,1,1] ∨ ConjugateTable ([3,3,3,2,1]++[3,1]) [3,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode31x138 : Both (rowsShape [3,3,3,3,2,1,1]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1,1]) sixNode31x137 sixAtom3_1x2_2 (by decide) sixMotion31x51
  exact E

private theorem sixMotion31x52 : ([3,3,3,3,2,1,1]++[3,1]).Perm [9,6,5] ∨ ConjugateTable ([3,3,3,3,2,1,1]++[3,1]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode31x139 : Both (rowsShape [9,6,5]) (six 8 8 1 1 1 1) := by
  have E := six_join (w:=[9,6,5]) sixNode31x138 sixAtom3_1x2_2 (by decide) sixMotion31x52
  exact E

private theorem sixNode31x140 : Both (rowsShape [9,6,5,3,1,1]) (six 9 9 2 2 2 1) := by
  have E := six_join (w:=[9,6,5,3,1,1]) sixNode31x139 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion31x8
  exact E

private theorem sixPath31x51 : Both (rowsShape (finiteSourceRows 21)) (six 10 10 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 21)) sixNode31x140 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion31x2
  exact E

theorem sixEx31_valid : ∀ x ∈ sixEx31, SixLabel.valid 21 x := by
  simp only [sixEx31,List.forall_mem_cons]
  exact ⟨sixPath31x0,
    sixPath31x1,
    sixPath31x2,
    sixPath31x3,
    sixPath31x4,
    sixPath31x5,
    sixPath31x6,
    sixPath31x7,
    sixPath31x8,
    sixPath31x9,
    sixPath31x10,
    sixPath31x11,
    sixPath31x12,
    sixPath31x13,
    sixPath31x14,
    sixPath31x15,
    sixPath31x16,
    sixPath31x17,
    sixPath31x18,
    sixPath31x19,
    sixPath31x20,
    sixPath31x21,
    sixPath31x22,
    sixPath31x23,
    sixPath31x24,
    sixPath31x25,
    sixPath31x26,
    sixPath31x27,
    sixPath31x28,
    sixPath31x29,
    sixPath31x30,
    sixPath31x31,
    sixPath31x32,
    sixPath31x33,
    sixPath31x34,
    sixPath31x35,
    sixPath31x36,
    sixPath31x37,
    sixPath31x38,
    sixPath31x39,
    sixPath31x40,
    sixPath31x41,
    sixPath31x42,
    sixPath31x43,
    sixPath31x44,
    sixPath31x45,
    sixPath31x46,
    sixPath31x47,
    sixPath31x48,
    sixPath31x49,
    sixPath31x50,
    sixPath31x51,by simp⟩

#print axioms sixEx31_valid
end
end KiwiLean.S0047.FiniteCore
