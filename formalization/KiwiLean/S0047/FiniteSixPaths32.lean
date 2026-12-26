import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion30
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 32. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion32x0 : ([4,3,1]++[3,2,1]).Perm [6,4,3,1] ∨ ConjugateTable ([4,3,1]++[3,2,1]) [6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x0 : Both (rowsShape [6,4,3,1]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x0
  exact E

private theorem sixMotion32x1 : ([6,4,3,1]++[4,4,2,1,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,3,1]++[4,4,2,1,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x1 : Both (rowsShape [9,6,5,4,1,1]) (six 5 5 4 4 4 4) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x0 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion32x1
  exact E

private theorem sixMotion32x2 : ([9,6,5,4,1,1]++[3,2,1]).Perm (finiteSourceRows 22) ∨ ConjugateTable ([9,6,5,4,1,1]++[3,2,1]) (finiteSourceRows 22) :=
  by decide +kernel

private theorem sixPath32x0 : Both (rowsShape (finiteSourceRows 22)) (six 6 6 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x3 : ([4,3,2]++[3,1,1]).Perm [6,4,3,1] ∨ ConjugateTable ([4,3,2]++[3,1,1]) [6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x2 : Both (rowsShape [6,4,3,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x3
  exact E

private theorem sixNode32x3 : Both (rowsShape [9,6,5,4,1,1]) (six 5 5 5 4 4 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x2 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion32x1
  exact E

private theorem sixPath32x1 : Both (rowsShape (finiteSourceRows 22)) (six 6 6 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x4 : ([5,3,1,1]++[2,2]).Perm [6,4,2,1,1] ∨ ConjugateTable ([5,3,1,1]++[2,2]) [6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x4 : Both (rowsShape [6,4,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,4,2,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x4
  exact E

private theorem sixMotion32x5 : ([6,4,2,1,1]++[4,4,3,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,2,1,1]++[4,4,3,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x5 : Both (rowsShape [9,6,5,4,1,1]) (six 5 5 5 5 3 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x4 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion32x5
  exact E

private theorem sixPath32x2 : Both (rowsShape (finiteSourceRows 22)) (six 6 6 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x6 : ([6,3,1,1]++[2,2]).Perm [6,4,2,1,1,1] ∨ ConjugateTable ([6,3,1,1]++[2,2]) [6,4,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x6 : Both (rowsShape [6,4,2,1,1,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[6,4,2,1,1,1]) sixAtom6_3_1_1x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x6
  exact E

private theorem sixMotion32x7 : ([6,4,2,1,1,1]++[4,4,3]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,2,1,1,1]++[4,4,3]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x7 : Both (rowsShape [9,6,5,4,1,1]) (six 5 5 5 5 4 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x6 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion32x7
  exact E

private theorem sixPath32x3 : Both (rowsShape (finiteSourceRows 22)) (six 6 6 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x8 : ([5,4,2]++[3,1,1]).Perm [6,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,1,1]) [6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x8 : Both (rowsShape [6,4,3,2,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[6,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x8
  exact E

private theorem sixMotion32x9 : ([6,4,3,2,1]++[4,4,1,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,3,2,1]++[4,4,1,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x9 : Both (rowsShape [9,6,5,4,1,1]) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x8 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion32x9
  exact E

private theorem sixPath32x4 : Both (rowsShape (finiteSourceRows 22)) (six 6 6 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x10 : ([4,3,1]++[4,2,1]).Perm [6,4,3,2] ∨ ConjugateTable ([4,3,1]++[4,2,1]) [6,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x10 : Both (rowsShape [6,4,3,2]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,4,3,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion32x10
  exact E

private theorem sixMotion32x11 : ([6,4,3,2]++[4,4,1,1,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,3,2]++[4,4,1,1,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x11 : Both (rowsShape [9,6,5,4,1,1]) (six 6 5 4 4 4 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x10 sixAtom4_4_1_1_1x2_2_2_2_2_1 (by decide) sixMotion32x11
  exact E

private theorem sixPath32x5 : Both (rowsShape (finiteSourceRows 22)) (six 7 6 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x12 : ([5,4,1]++[3,2,1]).Perm [6,4,3,2,1] ∨ ConjugateTable ([5,4,1]++[3,2,1]) [6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x12 : Both (rowsShape [6,4,3,2,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[6,4,3,2,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x12
  exact E

private theorem sixNode32x13 : Both (rowsShape [9,6,5,4,1,1]) (six 6 5 5 4 3 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x12 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion32x9
  exact E

private theorem sixPath32x6 : Both (rowsShape (finiteSourceRows 22)) (six 7 6 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x14 : Both (rowsShape [9,6,5,4,1,1]) (six 6 5 5 4 4 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x12 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion32x9
  exact E

private theorem sixPath32x7 : Both (rowsShape (finiteSourceRows 22)) (six 7 6 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x13 : ([5,3,2]++[4,1,1]).Perm [6,4,3,2,1] ∨ ConjugateTable ([5,3,2]++[4,1,1]) [6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x15 : Both (rowsShape [6,4,3,2,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[6,4,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion32x13
  exact E

private theorem sixNode32x16 : Both (rowsShape [9,6,5,4,1,1]) (six 6 5 5 5 3 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x15 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion32x9
  exact E

private theorem sixPath32x8 : Both (rowsShape (finiteSourceRows 22)) (six 7 6 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x17 : Both (rowsShape [9,6,5,4,1,1]) (six 6 5 5 5 4 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x15 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion32x9
  exact E

private theorem sixPath32x9 : Both (rowsShape (finiteSourceRows 22)) (six 7 6 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x14 : ([3,3,2,2,1]++[1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,2,1]++[1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x18 : Both (rowsShape [6,4,2]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion32x14
  exact E

private theorem sixMotion32x15 : ([6,4,2]++[5,4,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,4,2]++[5,4,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x19 : Both (rowsShape [6,5,4,4,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode32x18 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion32x15
  exact E

private theorem sixMotion32x16 : ([6,5,4,4,2,1]++[3,1,1]).Perm [9,6,5,4,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[3,1,1]) [9,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x20 : Both (rowsShape [9,6,5,4,2,1]) (six 6 5 5 5 5 1) := by
  have E := six_join (w:=[9,6,5,4,2,1]) sixNode32x19 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x16
  exact E

private theorem sixMotion32x17 : ([9,6,5,4,2,1]++[3,1,1]).Perm (finiteSourceRows 22) ∨ ConjugateTable ([9,6,5,4,2,1]++[3,1,1]) (finiteSourceRows 22) :=
  by decide +kernel

private theorem sixPath32x10 : Both (rowsShape (finiteSourceRows 22)) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x20 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x17
  exact E

private theorem sixMotion32x18 : ([4,3,1]++[4,3,1]).Perm [6,4,4,2] ∨ ConjugateTable ([4,3,1]++[4,3,1]) [6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x21 : Both (rowsShape [6,4,4,2]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[6,4,4,2]) sixAtom4_3_1x2_2_1_1_1_1 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion32x18
  exact E

private theorem sixMotion32x19 : ([6,4,4,2]++[4,3,1,1,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,4,2]++[4,3,1,1,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x22 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 4 4 3 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x21 ⟨true,sixAtom4_3_1_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion32x19
  exact E

private theorem sixPath32x11 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x23 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 4 4 4 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x21 sixAtom4_3_1_1_1x2_2_2_2_2 (by decide) sixMotion32x19
  exact E

private theorem sixPath32x12 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x20 : ([3,2,2,1]++[2,1]).Perm [6,4,1] ∨ ConjugateTable ([3,2,2,1]++[2,1]) [6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x24 : Both (rowsShape [6,4,1]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion32x20
  exact E

private theorem sixMotion32x21 : ([6,4,1]++[4,4,1]).Perm [6,4,4,4,1,1] ∨ ConjugateTable ([6,4,1]++[4,4,1]) [6,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x25 : Both (rowsShape [6,4,4,4,1,1]) (six 5 5 4 2 2 2) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x24 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion32x21
  exact E

private theorem sixMotion32x22 : ([6,4,4,4,1,1]++[3,2,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,4,4,1,1]++[3,2,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x26 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 5 3 3 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x13 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x27 : Both (rowsShape [6,4,4,4,1,1]) (six 5 5 4 3 2 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x24 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion32x21
  exact E

private theorem sixNode32x28 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 5 4 3 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x14 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x23 : ([6,4,1]++[4,4,2]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,4,1]++[4,4,2]) [6,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x29 : Both (rowsShape [6,4,4,4,2,1]) (six 5 5 4 3 3 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x24 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion32x23
  exact E

private theorem sixMotion32x24 : ([6,4,4,4,2,1]++[3,1,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,4,4,2,1]++[3,1,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x30 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 5 4 4 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x29 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x15 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x25 : ([4,2,1,1]++[2,2]).Perm [6,4,1,1] ∨ ConjugateTable ([4,2,1,1]++[2,2]) [6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x31 : Both (rowsShape [6,4,1,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x25
  exact E

private theorem sixMotion32x26 : ([6,4,1,1]++[4,4]).Perm [6,4,4,4,1,1] ∨ ConjugateTable ([6,4,1,1]++[4,4]) [6,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x32 : Both (rowsShape [6,4,4,4,1,1]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x31 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x26
  exact E

private theorem sixNode32x33 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 5 5 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x16 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x27 : ([3,3,1,1]++[2,2]).Perm [6,4,2] ∨ ConjugateTable ([3,3,1,1]++[2,2]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x34 : Both (rowsShape [6,4,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x27
  exact E

private theorem sixMotion32x28 : ([6,4,2]++[4,4,1]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,4,2]++[4,4,1]) [6,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x35 : Both (rowsShape [6,4,4,4,2,1]) (six 5 5 4 4 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x34 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion32x28
  exact E

private theorem sixNode32x36 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 5 5 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x35 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x17 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x37 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode32x34 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion32x15
  exact E

private theorem sixNode32x38 : Both (rowsShape [9,6,5,4,2,1]) (six 6 6 5 5 4 1) := by
  have E := six_join (w:=[9,6,5,4,2,1]) sixNode32x37 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x16
  exact E

private theorem sixPath32x18 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 6 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x38 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x17
  exact E

private theorem sixMotion32x29 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x39 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion32x29
  exact E

private theorem sixNode32x40 : Both (rowsShape [6,4,4,4,2,1]) (six 5 5 5 2 2 2) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x39 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion32x28
  exact E

private theorem sixNode32x41 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 6 3 3 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x40 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x19 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x30 : ([4,2,2,1]++[2,1]).Perm [6,4,1,1] ∨ ConjugateTable ([4,2,2,1]++[2,1]) [6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x42 : Both (rowsShape [6,4,1,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion32x30
  exact E

private theorem sixNode32x43 : Both (rowsShape [6,4,4,4,1,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x42 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x26
  exact E

private theorem sixNode32x44 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 6 4 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x20 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x45 : Both (rowsShape [6,4,4,4,2,1]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x39 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion32x28
  exact E

private theorem sixNode32x46 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 6 4 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x45 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x21 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x47 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode32x39 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion32x15
  exact E

private theorem sixNode32x48 : Both (rowsShape [9,6,5,4,2,1]) (six 6 6 6 4 4 1) := by
  have E := six_join (w:=[9,6,5,4,2,1]) sixNode32x47 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x16
  exact E

private theorem sixPath32x22 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x48 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x17
  exact E

private theorem sixMotion32x31 : ([4,3,1,1]++[2,2]).Perm [6,4,2,1] ∨ ConjugateTable ([4,3,1,1]++[2,2]) [6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x49 : Both (rowsShape [6,4,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,4,2,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x31
  exact E

private theorem sixMotion32x32 : ([6,4,2,1]++[4,4]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,4,2,1]++[4,4]) [6,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x50 : Both (rowsShape [6,4,4,4,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x49 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x32
  exact E

private theorem sixNode32x51 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 6 5 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x50 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x23 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x33 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x52 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x33
  exact E

private theorem sixMotion32x34 : ([6,5,2]++[4,4,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2]++[4,4,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x53 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode32x52 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion32x34
  exact E

private theorem sixNode32x54 : Both (rowsShape [9,6,5,4,2,1]) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=[9,6,5,4,2,1]) sixNode32x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x16
  exact E

private theorem sixPath32x24 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x54 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x17
  exact E

private theorem sixMotion32x35 : ([5,3,1,1]++[4,4]).Perm [6,4,4,3,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [6,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x55 : Both (rowsShape [6,4,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,3,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x35
  exact E

private theorem sixMotion32x36 : ([6,4,4,3,1]++[4,2,1,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,4,3,1]++[4,2,1,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x56 : Both (rowsShape [9,6,5,4,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x55 sixAtom4_2_1_1x2_2_2_2 (by decide) sixMotion32x36
  exact E

private theorem sixPath32x25 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x37 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x57 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x37
  exact E

private theorem sixMotion32x38 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x58 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode32x57 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x38
  exact E

private theorem sixNode32x59 : Both (rowsShape [9,6,5,4,2,1]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[9,6,5,4,2,1]) sixNode32x58 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x16
  exact E

private theorem sixPath32x26 : Both (rowsShape (finiteSourceRows 22)) (six 7 7 7 7 3 1) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x59 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x17
  exact E

private theorem sixNode32x60 : Both (rowsShape [6,4,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[6,4,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion32x20
  exact E

private theorem sixNode32x61 : Both (rowsShape [6,4,4,4,1,1]) (six 6 5 3 2 2 2) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x60 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion32x21
  exact E

private theorem sixNode32x62 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 4 3 3 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x27 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x63 : Both (rowsShape [6,4,4,4,1,1]) (six 6 5 3 3 2 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x60 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion32x21
  exact E

private theorem sixNode32x64 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 4 4 3 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x28 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x65 : Both (rowsShape [6,4,4,4,2,1]) (six 6 5 3 3 3 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x60 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion32x23
  exact E

private theorem sixNode32x66 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 4 4 4 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x65 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x29 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x39 : ([3,3,1,1]++[3,3]).Perm [6,4,4] ∨ ConjugateTable ([3,3,1,1]++[3,3]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x67 : Both (rowsShape [6,4,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion32x39
  exact E

private theorem sixMotion32x40 : ([6,4,4]++[4,1,1]).Perm [6,4,4,4,1,1] ∨ ConjugateTable ([6,4,4]++[4,1,1]) [6,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x68 : Both (rowsShape [6,4,4,4,1,1]) (six 6 5 4 2 2 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x67 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x69 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 5 3 3 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x30 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x69 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x70 : Both (rowsShape [6,4,1,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion32x30
  exact E

private theorem sixNode32x71 : Both (rowsShape [6,4,4,4,1,1]) (six 6 5 4 3 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x70 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x26
  exact E

private theorem sixNode32x72 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 5 4 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x31 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x73 : Both (rowsShape [6,4,2]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion32x29
  exact E

private theorem sixNode32x74 : Both (rowsShape [6,4,4,4,2,1]) (six 6 5 4 3 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x73 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion32x28
  exact E

private theorem sixNode32x75 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 5 4 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x32 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x76 : Both (rowsShape [6,4,2,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[6,4,2,1]) sixAtom4_3_1_1x3_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion32x31
  exact E

private theorem sixNode32x77 : Both (rowsShape [6,4,4,4,2,1]) (six 6 5 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x76 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x32
  exact E

private theorem sixNode32x78 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 5 5 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x77 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x33 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x41 : ([4,4,1,1]++[6,4]).Perm [6,4,4,4,1,1] ∨ ConjugateTable ([4,4,1,1]++[6,4]) [6,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x79 : Both (rowsShape [6,4,4,4,1,1]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom6_4x3_3_3_1 (by decide) sixMotion32x41
  exact E

private theorem sixNode32x80 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 6 3 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x34 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x42 : ([4,3,3]++[3,1,1]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,3]++[3,1,1]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x81 : Both (rowsShape [6,4,4,1]) (six 4 3 3 2 2 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x42
  exact E

private theorem sixMotion32x43 : ([6,4,4,1]++[4,2]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,4,4,1]++[4,2]) [6,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x82 : Both (rowsShape [6,4,4,4,2,1]) (six 6 5 5 2 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x81 sixAtom4_2x2_2_2 (by decide) sixMotion32x43
  exact E

private theorem sixNode32x83 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 6 3 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x82 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x35 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 7 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x44 : ([4,3,2,1]++[2,1]).Perm [6,4,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,1]) [6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x84 : Both (rowsShape [6,4,2,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion32x44
  exact E

private theorem sixNode32x85 : Both (rowsShape [6,4,4,4,2,1]) (six 6 5 5 3 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x84 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x32
  exact E

private theorem sixNode32x86 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 6 4 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x85 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x36 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 7 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x45 : ([6,2,1,1]++[4,4]).Perm [6,4,4,2,1,1] ∨ ConjugateTable ([6,2,1,1]++[4,4]) [6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x87 : Both (rowsShape [6,4,4,2,1,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[6,4,4,2,1,1]) sixAtom6_2_1_1x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x45
  exact E

private theorem sixMotion32x46 : ([6,4,4,2,1,1]++[4,3,1]).Perm [9,6,5,4,1,1] ∨ ConjugateTable ([6,4,4,2,1,1]++[4,3,1]) [9,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x88 : Both (rowsShape [9,6,5,4,1,1]) (six 7 6 6 5 1 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x87 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion32x46
  exact E

private theorem sixPath32x37 : Both (rowsShape (finiteSourceRows 22)) (six 8 7 7 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x47 : ([6,4,3,1]++[3,1]).Perm [6,4,4,2,1,1] ∨ ConjugateTable ([6,4,3,1]++[3,1]) [6,4,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x89 : Both (rowsShape [6,4,4,2,1,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[6,4,4,2,1,1]) sixNode32x0 sixAtom3_1x2_2 (by decide) sixMotion32x47
  exact E

private theorem sixNode32x90 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 3 3 3 3) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x89 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion32x46
  exact E

private theorem sixPath32x38 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x91 : Both (rowsShape [6,4,4,4,1,1]) (six 6 6 3 2 2 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x24 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion32x21
  exact E

private theorem sixNode32x92 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 4 3 3 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x91 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x39 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x93 : Both (rowsShape [6,4,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion32x25
  exact E

private theorem sixNode32x94 : Both (rowsShape [6,4,4,4,1,1]) (six 6 6 3 3 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x93 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x26
  exact E

private theorem sixNode32x95 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 4 4 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x40 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x48 : ([3,2,2,1]++[3,1]).Perm [6,4,2] ∨ ConjugateTable ([3,2,2,1]++[3,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x96 : Both (rowsShape [6,4,2]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion32x48
  exact E

private theorem sixNode32x97 : Both (rowsShape [6,4,4,4,2,1]) (six 6 6 3 3 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x96 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion32x28
  exact E

private theorem sixNode32x98 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 4 4 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x97 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x41 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x98 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x99 : Both (rowsShape [6,4,4,4,1,1]) (six 6 6 4 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom6_4x3_3_3_1 (by decide) sixMotion32x41
  exact E

private theorem sixNode32x100 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 5 3 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x42 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x101 : Both (rowsShape [6,4,4,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x42
  exact E

private theorem sixNode32x102 : Both (rowsShape [6,4,4,4,2,1]) (six 6 6 4 2 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x101 sixAtom4_2x2_2_2 (by decide) sixMotion32x43
  exact E

private theorem sixNode32x103 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 5 3 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x102 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x43 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x104 : Both (rowsShape [6,4,2,1]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[6,4,2,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion32x44
  exact E

private theorem sixNode32x105 : Both (rowsShape [6,4,4,4,2,1]) (six 6 6 4 3 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x104 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x32
  exact E

private theorem sixNode32x106 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 5 4 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x105 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x44 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x107 : Both (rowsShape [6,4,4,2,1,1]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[6,4,4,2,1,1]) sixAtom6_2_1_1x3_3_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x45
  exact E

private theorem sixNode32x108 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 5 5 1 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x107 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion32x46
  exact E

private theorem sixPath32x45 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 6 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x109 : Both (rowsShape [6,4,4,4,1,1]) (six 6 6 5 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x67 sixAtom4_1_1x2_2_2 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x110 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 6 2 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x46 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x49 : ([6,4,4]++[4,2,1]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,4,4]++[4,2,1]) [6,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x111 : Both (rowsShape [6,4,4,4,2,1]) (six 6 6 5 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x67 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion32x49
  exact E

private theorem sixNode32x112 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 6 3 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x111 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x47 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 7 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x50 : ([4,3,1,1]++[3,3]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,1,1]++[3,3]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x113 : Both (rowsShape [6,4,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion32x50
  exact E

private theorem sixNode32x114 : Both (rowsShape [6,4,4,4,2,1]) (six 6 6 6 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x113 sixAtom4_2x2_2_2 (by decide) sixMotion32x43
  exact E

private theorem sixNode32x115 : Both (rowsShape [9,6,5,4,1,1]) (six 7 7 7 2 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x114 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x48 : Both (rowsShape (finiteSourceRows 22)) (six 8 8 8 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x116 : Both (rowsShape [6,4,4,4,1,1]) (six 7 6 2 2 2 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x60 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion32x21
  exact E

private theorem sixNode32x117 : Both (rowsShape [9,6,5,4,1,1]) (six 8 7 3 3 3 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x49 : Both (rowsShape (finiteSourceRows 22)) (six 9 8 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x117 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x51 : ([3,3,3,1]++[3,1]).Perm [6,4,4] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x118 : Both (rowsShape [6,4,4]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion32x51
  exact E

private theorem sixNode32x119 : Both (rowsShape [6,4,4,4,1,1]) (six 7 6 3 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x118 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x120 : Both (rowsShape [9,6,5,4,1,1]) (six 8 7 4 3 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x50 : Both (rowsShape (finiteSourceRows 22)) (six 9 8 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x121 : Both (rowsShape [6,4,4,4,2,1]) (six 7 6 3 2 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x118 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion32x49
  exact E

private theorem sixNode32x122 : Both (rowsShape [9,6,5,4,1,1]) (six 8 7 4 3 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x121 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x51 : Both (rowsShape (finiteSourceRows 22)) (six 9 8 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x52 : ([4,2,2,1]++[3,1]).Perm [6,4,2,1] ∨ ConjugateTable ([4,2,2,1]++[3,1]) [6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x123 : Both (rowsShape [6,4,2,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,2,1]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion32x52
  exact E

private theorem sixNode32x124 : Both (rowsShape [6,4,4,4,2,1]) (six 7 6 3 3 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x123 sixAtom4_4x2_2_2_2 (by decide) sixMotion32x32
  exact E

private theorem sixNode32x125 : Both (rowsShape [9,6,5,4,1,1]) (six 8 7 4 4 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x124 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x52 : Both (rowsShape (finiteSourceRows 22)) (six 9 8 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x125 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x126 : Both (rowsShape [6,4,4,4,1,1]) (six 7 6 4 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x118 sixAtom4_1_1x2_2_2 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x127 : Both (rowsShape [9,6,5,4,1,1]) (six 8 7 5 2 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x126 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x53 : Both (rowsShape (finiteSourceRows 22)) (six 9 8 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x53 : ([4,4,1,1]++[4,4]).Perm [6,4,4,4] ∨ ConjugateTable ([4,4,1,1]++[4,4]) [6,4,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x128 : Both (rowsShape [6,4,4,4]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[6,4,4,4]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion32x53
  exact E

private theorem sixMotion32x54 : ([6,4,4,4]++[2,1]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,4,4,4]++[2,1]) [6,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode32x129 : Both (rowsShape [6,4,4,4,2,1]) (six 7 6 4 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x128 sixAtom2_1x1_1_1 (by decide) sixMotion32x54
  exact E

private theorem sixNode32x130 : Both (rowsShape [9,6,5,4,1,1]) (six 8 7 5 3 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x129 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x54 : Both (rowsShape (finiteSourceRows 22)) (six 9 8 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x131 : Both (rowsShape [6,4,4,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1_1x3_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion32x50
  exact E

private theorem sixNode32x132 : Both (rowsShape [6,4,4,4,2,1]) (six 7 6 5 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x131 sixAtom4_2x2_2_2 (by decide) sixMotion32x43
  exact E

private theorem sixNode32x133 : Both (rowsShape [9,6,5,4,1,1]) (six 8 7 6 2 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x132 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x55 : Both (rowsShape (finiteSourceRows 22)) (six 9 8 7 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x133 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x134 : Both (rowsShape [6,4,4]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion32x51
  exact E

private theorem sixNode32x135 : Both (rowsShape [6,4,4,4,1,1]) (six 7 7 2 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x134 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x136 : Both (rowsShape [9,6,5,4,1,1]) (six 8 8 3 3 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x56 : Both (rowsShape (finiteSourceRows 22)) (six 9 9 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x137 : Both (rowsShape [6,4,4,4,2,1]) (six 7 7 2 2 2 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x134 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion32x49
  exact E

private theorem sixNode32x138 : Both (rowsShape [9,6,5,4,1,1]) (six 8 8 3 3 3 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x137 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x57 : Both (rowsShape (finiteSourceRows 22)) (six 9 9 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x138 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x139 : Both (rowsShape [6,4,4,4,1,1]) (six 7 7 3 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x134 sixAtom4_1_1x2_2_2 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x140 : Both (rowsShape [9,6,5,4,1,1]) (six 8 8 4 2 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x58 : Both (rowsShape (finiteSourceRows 22)) (six 9 9 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x140 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x141 : Both (rowsShape [6,4,4,4]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[6,4,4,4]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion32x53
  exact E

private theorem sixNode32x142 : Both (rowsShape [6,4,4,4,2,1]) (six 7 7 3 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x141 sixAtom2_1x1_1_1 (by decide) sixMotion32x54
  exact E

private theorem sixNode32x143 : Both (rowsShape [9,6,5,4,1,1]) (six 8 8 4 3 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x142 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x59 : Both (rowsShape (finiteSourceRows 22)) (six 9 9 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x144 : Both (rowsShape [6,4,4,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_1_1x2_2_1 (by decide) sixMotion32x42
  exact E

private theorem sixNode32x145 : Both (rowsShape [6,4,4,4,2,1]) (six 7 7 4 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x144 sixAtom4_2x2_2_2 (by decide) sixMotion32x43
  exact E

private theorem sixNode32x146 : Both (rowsShape [9,6,5,4,1,1]) (six 8 8 5 2 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x145 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x60 : Both (rowsShape (finiteSourceRows 22)) (six 9 9 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x147 : Both (rowsShape [6,4,4,4,1,1]) (six 8 7 2 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x118 sixAtom4_1_1x3_3 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x148 : Both (rowsShape [9,6,5,4,1,1]) (six 9 8 3 2 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x61 : Both (rowsShape (finiteSourceRows 22)) (six 10 9 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixMotion32x55 : ([3,3,3,1]++[3,2]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,1]++[3,2]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x149 : Both (rowsShape [6,5,4]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion32x55
  exact E

private theorem sixMotion32x56 : ([6,5,4]++[4,1,1]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,5,4]++[4,1,1]) [6,4,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode32x150 : Both (rowsShape [6,4,4,4,2,1]) (six 8 7 2 2 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x149 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion32x56
  exact E

private theorem sixNode32x151 : Both (rowsShape [9,6,5,4,1,1]) (six 9 8 3 3 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x150 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x62 : Both (rowsShape (finiteSourceRows 22)) (six 10 9 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x152 : Both (rowsShape [6,4,4,4]) (six 7 6 2 1 1 1) := by
  have E := six_join (w:=[6,4,4,4]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_4x4_4 (by decide) sixMotion32x53
  exact E

private theorem sixNode32x153 : Both (rowsShape [6,4,4,4,2,1]) (six 8 7 3 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x152 sixAtom2_1x1_1_1 (by decide) sixMotion32x54
  exact E

private theorem sixNode32x154 : Both (rowsShape [9,6,5,4,1,1]) (six 9 8 4 2 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x153 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x63 : Both (rowsShape (finiteSourceRows 22)) (six 10 9 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x154 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x155 : Both (rowsShape [6,4,4,4,1,1]) (six 8 8 1 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode32x134 sixAtom4_1_1x3_3 (by decide) sixMotion32x40
  exact E

private theorem sixNode32x156 : Both (rowsShape [9,6,5,4,1,1]) (six 9 9 2 2 2 2) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x22
  exact E

private theorem sixPath32x64 : Both (rowsShape (finiteSourceRows 22)) (six 10 10 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x157 : Both (rowsShape [6,4,4,4]) (six 7 7 1 1 1 1) := by
  have E := six_join (w:=[6,4,4,4]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_4x4_4 (by decide) sixMotion32x53
  exact E

private theorem sixNode32x158 : Both (rowsShape [6,4,4,4,2,1]) (six 8 8 2 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x157 sixAtom2_1x1_1_1 (by decide) sixMotion32x54
  exact E

private theorem sixNode32x159 : Both (rowsShape [9,6,5,4,1,1]) (six 9 9 3 2 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x158 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x65 : Both (rowsShape (finiteSourceRows 22)) (six 10 10 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

private theorem sixNode32x160 : Both (rowsShape [6,4,4,4,2,1]) (six 9 8 1 1 1 1) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode32x149 sixAtom4_1_1x3_3 (by decide) sixMotion32x56
  exact E

private theorem sixNode32x161 : Both (rowsShape [9,6,5,4,1,1]) (six 10 9 2 2 2 1) := by
  have E := six_join (w:=[9,6,5,4,1,1]) sixNode32x160 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion32x24
  exact E

private theorem sixPath32x66 : Both (rowsShape (finiteSourceRows 22)) (six 11 10 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 22)) sixNode32x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion32x2
  exact E

theorem sixEx32_valid : ∀ x ∈ sixEx32, SixLabel.valid 22 x := by
  simp only [sixEx32,List.forall_mem_cons]
  exact ⟨sixPath32x0,
    sixPath32x1,
    sixPath32x2,
    sixPath32x3,
    sixPath32x4,
    sixPath32x5,
    sixPath32x6,
    sixPath32x7,
    sixPath32x8,
    sixPath32x9,
    sixPath32x10,
    sixPath32x11,
    sixPath32x12,
    sixPath32x13,
    sixPath32x14,
    sixPath32x15,
    sixPath32x16,
    sixPath32x17,
    sixPath32x18,
    sixPath32x19,
    sixPath32x20,
    sixPath32x21,
    sixPath32x22,
    sixPath32x23,
    sixPath32x24,
    sixPath32x25,
    sixPath32x26,
    sixPath32x27,
    sixPath32x28,
    sixPath32x29,
    sixPath32x30,
    sixPath32x31,
    sixPath32x32,
    sixPath32x33,
    sixPath32x34,
    sixPath32x35,
    sixPath32x36,
    sixPath32x37,
    sixPath32x38,
    sixPath32x39,
    sixPath32x40,
    sixPath32x41,
    sixPath32x42,
    sixPath32x43,
    sixPath32x44,
    sixPath32x45,
    sixPath32x46,
    sixPath32x47,
    sixPath32x48,
    sixPath32x49,
    sixPath32x50,
    sixPath32x51,
    sixPath32x52,
    sixPath32x53,
    sixPath32x54,
    sixPath32x55,
    sixPath32x56,
    sixPath32x57,
    sixPath32x58,
    sixPath32x59,
    sixPath32x60,
    sixPath32x61,
    sixPath32x62,
    sixPath32x63,
    sixPath32x64,
    sixPath32x65,
    sixPath32x66,by simp⟩

#print axioms sixEx32_valid
end
end KiwiLean.S0047.FiniteCore
