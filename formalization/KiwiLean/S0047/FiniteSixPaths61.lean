import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion60
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixAtoms56Middle
import KiwiLean.S0047.FiniteSixAtoms60Low
import KiwiLean.S0047.FiniteSixAtoms60Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 61. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion61x0 : ([4,3,2,2,1]++[1]).Perm [4,3,2,2,1,1] ∨ ConjugateTable ([4,3,2,2,1]++[1]) [4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x0 : Both (rowsShape [4,3,2,2,1,1]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[4,3,2,2,1,1]) sixAtom4_3_2_2_1x2_2_2_2_2_2 sixAtom1x1 (by decide) sixMotion61x0
  exact E

private theorem sixMotion61x1 : ([4,3,2,2,1,1]++[4,4,4]).Perm [4,4,4,4,3,2,2,1,1] ∨ ConjugateTable ([4,3,2,2,1,1]++[4,4,4]) [4,4,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x1 : Both (rowsShape [4,4,4,4,3,2,2,1,1]) (six 5 4 4 4 4 4) := by
  have E := six_join (w:=[4,4,4,4,3,2,2,1,1]) sixNode61x0 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion61x1
  exact E

private theorem sixMotion61x2 : ([4,4,4,4,3,2,2,1,1]++[4,4,4]).Perm [12,10,8,7] ∨ ConjugateTable ([4,4,4,4,3,2,2,1,1]++[4,4,4]) [12,10,8,7] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x2 : Both (rowsShape [12,10,8,7]) (six 7 6 6 6 6 6) := by
  have E := six_join (w:=[12,10,8,7]) sixNode61x1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion61x2
  exact E

private theorem sixMotion61x3 : ([12,10,8,7]++[6,4,1,1]).Perm [12,10,8,7,6,4,1,1] ∨ ConjugateTable ([12,10,8,7]++[6,4,1,1]) [12,10,8,7,6,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x3 : Both (rowsShape [12,10,8,7,6,4,1,1]) (six 9 8 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,4,1,1]) sixNode61x2 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion61x3
  exact E

private theorem sixMotion61x4 : ([12,10,8,7,6,4,1,1]++[5,3,2,2]).Perm (finiteSourceRows 51) ∨ ConjugateTable ([12,10,8,7,6,4,1,1]++[5,3,2,2]) (finiteSourceRows 51) :=
  by decide +kernel

private theorem sixPath61x0 : Both (rowsShape (finiteSourceRows 51)) (six 11 10 10 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x3 ⟨true,sixAtom5_3_2_2x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x4
  exact E

private theorem sixMotion61x5 : ([4,3,1]++[4,4,3]).Perm [6,5,5,3] ∨ ConjugateTable ([4,3,1]++[4,4,3]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x4 : Both (rowsShape [6,5,5,3]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion61x5
  exact E

private theorem sixMotion61x6 : ([6,5,5,3]++[5,4,2,1]).Perm [6,5,5,5,4,3,2,1] ∨ ConjugateTable ([6,5,5,3]++[5,4,2,1]) [6,5,5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x5 : Both (rowsShape [6,5,5,5,4,3,2,1]) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1]) sixNode61x4 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x6
  exact E

private theorem sixMotion61x7 : ([6,5,5,5,4,3,2,1]++[5,4,2,1]).Perm [12,10,8,7,5,1] ∨ ConjugateTable ([6,5,5,5,4,3,2,1]++[5,4,2,1]) [12,10,8,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x6 : Both (rowsShape [12,10,8,7,5,1]) (six 8 8 7 7 7 6) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x5 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x7
  exact E

private theorem sixMotion61x8 : ([12,10,8,7,5,1]++[6,4,2]).Perm [12,10,8,7,6,5,4,2,1] ∨ ConjugateTable ([12,10,8,7,5,1]++[6,4,2]) [12,10,8,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x7 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 10 10 9 9 9 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x6 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixMotion61x9 : ([12,10,8,7,6,5,4,2,1]++[3,2,1]).Perm (finiteSourceRows 51) ∨ ConjugateTable ([12,10,8,7,6,5,4,2,1]++[3,2,1]) (finiteSourceRows 51) :=
  by decide +kernel

private theorem sixPath61x1 : Both (rowsShape (finiteSourceRows 51)) (six 11 11 10 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x10 : ([5,3,3,1]++[4,3]).Perm [6,5,5,2,1] ∨ ConjugateTable ([5,3,3,1]++[4,3]) [6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x8 : Both (rowsShape [6,5,5,2,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,2,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom4_3x2_2_2_1 (by decide) sixMotion61x10
  exact E

private theorem sixMotion61x11 : ([6,5,5,2,1]++[5,4,3]).Perm [6,5,5,5,4,3,2,1] ∨ ConjugateTable ([6,5,5,2,1]++[5,4,3]) [6,5,5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x9 : Both (rowsShape [6,5,5,5,4,3,2,1]) (six 6 6 6 5 4 4) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1]) sixNode61x8 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion61x11
  exact E

private theorem sixNode61x10 : Both (rowsShape [12,10,8,7,5,1]) (six 8 8 8 7 6 6) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x9 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x7
  exact E

private theorem sixNode61x11 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 10 10 10 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x10 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixPath61x2 : Both (rowsShape (finiteSourceRows 51)) (six 11 11 11 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x12 : ([4,3,2]++[5,4,1]).Perm [6,5,4,3,1] ∨ ConjugateTable ([4,3,2]++[5,4,1]) [6,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x12 : Both (rowsShape [6,5,4,3,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[6,5,4,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x12
  exact E

private theorem sixMotion61x13 : ([6,5,4,3,1]++[5,5,2]).Perm [6,5,5,5,4,3,2,1] ∨ ConjugateTable ([6,5,4,3,1]++[5,5,2]) [6,5,5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x13 : Both (rowsShape [6,5,5,5,4,3,2,1]) (six 6 6 6 5 5 3) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1]) sixNode61x12 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x13
  exact E

private theorem sixNode61x14 : Both (rowsShape [12,10,8,7,5,1]) (six 8 8 8 7 7 5) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x13 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x7
  exact E

private theorem sixNode61x15 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 10 10 10 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x14 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixPath61x3 : Both (rowsShape (finiteSourceRows 51)) (six 11 11 11 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x14 : ([4,3,3,1]++[4,4]).Perm [6,5,5,3] ∨ ConjugateTable ([4,3,3,1]++[4,4]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x16 : Both (rowsShape [6,5,5,3]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x14
  exact E

private theorem sixNode61x17 : Both (rowsShape [6,5,5,5,4,3,2,1]) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1]) sixNode61x16 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x6
  exact E

private theorem sixNode61x18 : Both (rowsShape [12,10,8,7,5,1]) (six 8 8 8 8 6 5) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x17 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x7
  exact E

private theorem sixNode61x19 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 10 10 10 10 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x18 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixPath61x4 : Both (rowsShape (finiteSourceRows 51)) (six 11 11 11 11 9 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x15 : ([5,4,2]++[4,4,1]).Perm [6,5,4,4,1] ∨ ConjugateTable ([5,4,2]++[4,4,1]) [6,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x20 : Both (rowsShape [6,5,4,4,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion61x15
  exact E

private theorem sixMotion61x16 : ([6,5,4,4,1]++[5,3,2,1]).Perm [6,5,5,4,4,3,2,1,1] ∨ ConjugateTable ([6,5,4,4,1]++[5,3,2,1]) [6,5,5,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x21 : Both (rowsShape [6,5,5,4,4,3,2,1,1]) (six 6 6 6 6 5 2) := by
  have E := six_join (w:=[6,5,5,4,4,3,2,1,1]) sixNode61x20 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x16
  exact E

private theorem sixMotion61x17 : ([6,5,5,4,4,3,2,1,1]++[5,5,2]).Perm [12,10,8,7,5,1] ∨ ConjugateTable ([6,5,5,4,4,3,2,1,1]++[5,5,2]) [12,10,8,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x22 : Both (rowsShape [12,10,8,7,5,1]) (six 8 8 8 8 7 4) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x21 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x17
  exact E

private theorem sixNode61x23 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 10 10 10 10 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x22 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixPath61x5 : Both (rowsShape (finiteSourceRows 51)) (six 11 11 11 11 10 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x18 : ([5,4,2]++[5,4,1]).Perm [6,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [6,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x24 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x18
  exact E

private theorem sixMotion61x19 : ([6,5,4,4,2]++[5,3,1,1]).Perm [6,5,5,4,4,3,2,1,1] ∨ ConjugateTable ([6,5,4,4,2]++[5,3,1,1]) [6,5,5,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x25 : Both (rowsShape [6,5,5,4,4,3,2,1,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[6,5,5,4,4,3,2,1,1]) sixNode61x24 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion61x19
  exact E

private theorem sixNode61x26 : Both (rowsShape [12,10,8,7,5,1]) (six 8 8 8 8 8 3) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x25 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x17
  exact E

private theorem sixNode61x27 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 10 10 10 10 10 5) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x26 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixPath61x6 : Both (rowsShape (finiteSourceRows 51)) (six 11 11 11 11 11 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x20 : ([5,4,3]++[3,3,1]).Perm [6,5,5,2,1] ∨ ConjugateTable ([5,4,3]++[3,3,1]) [6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x28 : Both (rowsShape [6,5,5,2,1]) (six 5 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion61x20
  exact E

private theorem sixNode61x29 : Both (rowsShape [6,5,5,5,4,3,2,1]) (six 7 5 5 5 5 4) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1]) sixNode61x28 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion61x11
  exact E

private theorem sixNode61x30 : Both (rowsShape [12,10,8,7,5,1]) (six 9 7 7 7 7 6) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x29 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x7
  exact E

private theorem sixNode61x31 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 9 9 9 9 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x30 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixPath61x7 : Both (rowsShape (finiteSourceRows 51)) (six 12 10 10 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x21 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x32 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion61x21
  exact E

private theorem sixMotion61x22 : ([6,5,4]++[5,4,1]).Perm [6,5,5,4,4,1] ∨ ConjugateTable ([6,5,4]++[5,4,1]) [6,5,5,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x33 : Both (rowsShape [6,5,5,4,4,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x32 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x22
  exact E

private theorem sixMotion61x23 : ([6,5,5,4,4,1]++[5,5,2]).Perm [9,8,7,7,5,1] ∨ ConjugateTable ([6,5,5,4,4,1]++[5,5,2]) [9,8,7,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x34 : Both (rowsShape [9,8,7,7,5,1]) (six 8 7 6 6 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x33 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixMotion61x24 : ([9,8,7,7,5,1]++[6,4,2]).Perm [9,8,7,7,6,5,4,2,1] ∨ ConjugateTable ([9,8,7,7,5,1]++[6,4,2]) [9,8,7,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x35 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 9 8 8 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x34 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixMotion61x25 : ([9,8,7,7,6,5,4,2,1]++[3,2,1]).Perm [12,10,8,7,6,5,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,5,4,2,1]++[3,2,1]) [12,10,8,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x36 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 9 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x8 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x37 : Both (rowsShape [6,5,5,4,4,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x32 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x38 : Both (rowsShape [9,8,7,7,5,1]) (six 8 7 6 6 6 4) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x37 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x39 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 9 8 8 8 6) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x38 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x40 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 9 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x9 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x26 : ([5,4,1]++[5,3,1]).Perm [5,5,4,3,1,1] ∨ ConjugateTable ([5,4,1]++[5,3,1]) [5,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x41 : Both (rowsShape [5,5,4,3,1,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[5,5,4,3,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion61x26
  exact E

private theorem sixMotion61x27 : ([5,5,4,3,1,1]++[5,5,2]).Perm [5,5,5,5,4,3,2,1,1] ∨ ConjugateTable ([5,5,4,3,1,1]++[5,5,2]) [5,5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x42 : Both (rowsShape [5,5,5,5,4,3,2,1,1]) (six 7 6 6 4 4 4) := by
  have E := six_join (w:=[5,5,5,5,4,3,2,1,1]) sixNode61x41 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x27
  exact E

private theorem sixMotion61x28 : ([5,5,5,5,4,3,2,1,1]++[5,5,2]).Perm [12,10,8,7,6] ∨ ConjugateTable ([5,5,5,5,4,3,2,1,1]++[5,5,2]) [12,10,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x43 : Both (rowsShape [12,10,8,7,6]) (six 9 8 8 6 6 6) := by
  have E := six_join (w:=[12,10,8,7,6]) sixNode61x42 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x28
  exact E

private theorem sixMotion61x29 : ([12,10,8,7,6]++[5,4,2,1]).Perm [12,10,8,7,6,5,4,2,1] ∨ ConjugateTable ([12,10,8,7,6]++[5,4,2,1]) [12,10,8,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x44 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 10 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x43 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x29
  exact E

private theorem sixPath61x10 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 11 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x30 : ([5,4,3]++[4,3]).Perm [5,5,5,3,1] ∨ ConjugateTable ([5,4,3]++[4,3]) [5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x45 : Both (rowsShape [5,5,5,3,1]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[5,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion61x30
  exact E

private theorem sixMotion61x31 : ([5,5,5,3,1]++[5,5,2]).Perm [5,5,5,5,5,3,2,1] ∨ ConjugateTable ([5,5,5,3,1]++[5,5,2]) [5,5,5,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x46 : Both (rowsShape [5,5,5,5,5,3,2,1]) (six 7 6 6 5 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,2,1]) sixNode61x45 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x31
  exact E

private theorem sixMotion61x32 : ([5,5,5,5,5,3,2,1]++[5,4,2,1]).Perm [12,10,8,7,6] ∨ ConjugateTable ([5,5,5,5,5,3,2,1]++[5,4,2,1]) [12,10,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x47 : Both (rowsShape [12,10,8,7,6]) (six 9 8 8 7 6 5) := by
  have E := six_join (w:=[12,10,8,7,6]) sixNode61x46 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x32
  exact E

private theorem sixNode61x48 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 10 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x47 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x29
  exact E

private theorem sixPath61x11 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 11 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x33 : ([5,5,2]++[5,3,1]).Perm [5,5,5,3,2,1] ∨ ConjugateTable ([5,5,2]++[5,3,1]) [5,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x49 : Both (rowsShape [5,5,5,3,2,1]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[5,5,5,3,2,1]) sixAtom5_5_2x3_2_2_2_2_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion61x33
  exact E

private theorem sixMotion61x34 : ([5,5,5,3,2,1]++[5,4,1]).Perm [5,5,5,5,4,3,2,1,1] ∨ ConjugateTable ([5,5,5,3,2,1]++[5,4,1]) [5,5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x50 : Both (rowsShape [5,5,5,5,4,3,2,1,1]) (six 7 6 6 5 5 2) := by
  have E := six_join (w:=[5,5,5,5,4,3,2,1,1]) sixNode61x49 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x34
  exact E

private theorem sixNode61x51 : Both (rowsShape [12,10,8,7,6]) (six 9 8 8 7 7 4) := by
  have E := six_join (w:=[12,10,8,7,6]) sixNode61x50 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x28
  exact E

private theorem sixNode61x52 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 10 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x51 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x29
  exact E

private theorem sixPath61x12 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 11 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x35 : ([5,3,3]++[4,4]).Perm [5,5,5,3,1] ∨ ConjugateTable ([5,3,3]++[4,4]) [5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x53 : Both (rowsShape [5,5,5,3,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,5,3,1]) sixAtom5_3_3x3_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x35
  exact E

private theorem sixNode61x54 : Both (rowsShape [5,5,5,5,5,3,2,1]) (six 7 6 6 6 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,2,1]) sixNode61x53 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x31
  exact E

private theorem sixNode61x55 : Both (rowsShape [12,10,8,7,6]) (six 9 8 8 8 5 5) := by
  have E := six_join (w:=[12,10,8,7,6]) sixNode61x54 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x32
  exact E

private theorem sixNode61x56 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 10 10 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x55 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x29
  exact E

private theorem sixPath61x13 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 11 11 8 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x36 : ([6,3,3]++[4,4]).Perm [5,5,5,3,1,1] ∨ ConjugateTable ([6,3,3]++[4,4]) [5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x57 : Both (rowsShape [5,5,5,3,1,1]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[5,5,5,3,1,1]) sixAtom6_3_3x3_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x36
  exact E

private theorem sixMotion61x37 : ([5,5,5,3,1,1]++[5,4,2]).Perm [5,5,5,5,4,3,2,1,1] ∨ ConjugateTable ([5,5,5,3,1,1]++[5,4,2]) [5,5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x58 : Both (rowsShape [5,5,5,5,4,3,2,1,1]) (six 7 6 6 6 4 2) := by
  have E := six_join (w:=[5,5,5,5,4,3,2,1,1]) sixNode61x57 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x37
  exact E

private theorem sixNode61x59 : Both (rowsShape [12,10,8,7,6]) (six 9 8 8 8 6 4) := by
  have E := six_join (w:=[12,10,8,7,6]) sixNode61x58 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x28
  exact E

private theorem sixNode61x60 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 10 10 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x59 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x29
  exact E

private theorem sixPath61x14 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 11 11 9 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x38 : ([5,4,2]++[5,3,3]).Perm [6,6,5,3,2] ∨ ConjugateTable ([5,4,2]++[5,3,3]) [6,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x61 : Both (rowsShape [6,6,5,3,2]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion61x38
  exact E

private theorem sixMotion61x39 : ([6,6,5,3,2]++[5,4,2]).Perm [8,8,6,5,4,2] ∨ ConjugateTable ([6,6,5,3,2]++[5,4,2]) [8,8,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x62 : Both (rowsShape [8,8,6,5,4,2]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[8,8,6,5,4,2]) sixNode61x61 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x39
  exact E

private theorem sixMotion61x40 : ([8,8,6,5,4,2]++[6,4,1]).Perm [9,8,7,7,5,4,2,2] ∨ ConjugateTable ([8,8,6,5,4,2]++[6,4,1]) [9,8,7,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x63 : Both (rowsShape [9,8,7,7,5,4,2,2]) (six 9 8 8 8 7 4) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,2]) sixNode61x62 sixAtom6_4_1x3_2_2_2_1_1 (by decide) sixMotion61x40
  exact E

private theorem sixMotion61x41 : ([9,8,7,7,5,4,2,2]++[6,3,1,1]).Perm [12,10,8,7,6,5,4,2,1] ∨ ConjugateTable ([9,8,7,7,5,4,2,2]++[6,3,1,1]) [12,10,8,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x64 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 10 10 9 5) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x63 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x41
  exact E

private theorem sixPath61x15 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 11 11 10 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x65 : Both (rowsShape [9,8,7,7,5,4,2,2]) (six 9 8 8 8 8 3) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,2]) sixNode61x62 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion61x40
  exact E

private theorem sixNode61x66 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 10 10 10 10 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x65 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x41
  exact E

private theorem sixPath61x16 : Both (rowsShape (finiteSourceRows 51)) (six 12 11 11 11 11 5) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x42 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x67 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x42
  exact E

private theorem sixMotion61x43 : ([6,5,3]++[5,5,1]).Perm [6,5,5,4,4,1] ∨ ConjugateTable ([6,5,3]++[5,5,1]) [6,5,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x68 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x67 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion61x43
  exact E

private theorem sixNode61x69 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 6 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x68 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x70 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 8 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x69 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x71 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x17 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x72 : Both (rowsShape [6,5,4]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion61x21
  exact E

private theorem sixNode61x73 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 4 4 3 2) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x72 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x74 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 6 6 5 4) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x73 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x75 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 8 8 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x74 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x76 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 9 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x18 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 10 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x77 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x72 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x78 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 6 6 6 3) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x77 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x79 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 8 8 8 5) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x78 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x80 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 9 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x19 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 10 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x81 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 5 3 3 2) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x67 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion61x43
  exact E

private theorem sixNode61x82 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 7 5 5 4) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x81 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x83 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 9 7 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x82 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x84 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 8 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x20 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x44 : ([3,3,3,3]++[2,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,3]++[2,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x85 : Both (rowsShape [6,5,4]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion61x44
  exact E

private theorem sixNode61x86 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x85 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x87 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 7 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x86 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x88 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 9 8 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x87 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x89 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x21 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x45 : ([6,5,3]++[4,4,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,3]++[4,4,1]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x90 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode61x67 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion61x45
  exact E

private theorem sixMotion61x46 : ([6,5,5,4,2,1]++[5,4,1]).Perm [9,7,6,6,4,1] ∨ ConjugateTable ([6,5,5,4,2,1]++[5,4,1]) [9,7,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x91 : Both (rowsShape [9,7,6,6,4,1]) (six 7 7 6 5 4 4) := by
  have E := six_join (w:=[9,7,6,6,4,1]) sixNode61x90 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x46
  exact E

private theorem sixMotion61x47 : ([9,7,6,6,4,1]++[5,4,2]).Perm [9,8,7,7,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,4,1]++[5,4,2]) [9,8,7,7,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x92 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 8 7 6 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x91 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x47
  exact E

private theorem sixMotion61x48 : ([9,8,7,7,5,4,2,1,1]++[6,3,2]).Perm [12,10,8,7,6,5,4,2,1] ∨ ConjugateTable ([9,8,7,7,5,4,2,1,1]++[6,3,2]) [12,10,8,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x93 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 9 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x92 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x22 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x94 : Both (rowsShape [9,8,7,7,5,4,2,2]) (six 9 9 8 7 7 4) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,2]) sixNode61x62 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion61x40
  exact E

private theorem sixNode61x95 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 9 9 5) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x94 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x41
  exact E

private theorem sixPath61x23 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x49 : ([6,5,3]++[4,4,2]).Perm [6,6,5,4,2,1] ∨ ConjugateTable ([6,5,3]++[4,4,2]) [6,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x96 : Both (rowsShape [6,6,5,4,2,1]) (six 5 5 4 4 3 3) := by
  have E := six_join (w:=[6,6,5,4,2,1]) sixNode61x67 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion61x49
  exact E

private theorem sixMotion61x50 : ([6,6,5,4,2,1]++[5,4,1]).Perm [9,7,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,2,1]++[5,4,1]) [9,7,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x97 : Both (rowsShape [9,7,6,6,4,2]) (six 7 7 6 6 4 4) := by
  have E := six_join (w:=[9,7,6,6,4,2]) sixNode61x96 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x50
  exact E

private theorem sixMotion61x51 : ([9,7,6,6,4,2]++[5,4,1]).Perm [9,8,7,7,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,4,2]++[5,4,1]) [9,8,7,7,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x98 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 8 8 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x97 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x51
  exact E

private theorem sixNode61x99 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 10 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x98 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x24 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 11 8 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x52 : ([3,3,2]++[2,2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2]++[2,2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x100 : Both (rowsShape [5,5,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion61x52
  exact E

private theorem sixMotion61x53 : ([5,5,2]++[4,4,3]).Perm [6,6,5,4,2] ∨ ConjugateTable ([5,5,2]++[4,4,3]) [6,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x101 : Both (rowsShape [6,6,5,4,2]) (six 5 5 4 4 3 2) := by
  have E := six_join (w:=[6,6,5,4,2]) sixNode61x100 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion61x53
  exact E

private theorem sixMotion61x54 : ([6,6,5,4,2]++[5,4,2]).Perm [8,8,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,2]++[5,4,2]) [8,8,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x102 : Both (rowsShape [8,8,6,6,4,2]) (six 7 7 6 6 5 3) := by
  have E := six_join (w:=[8,8,6,6,4,2]) sixNode61x101 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x54
  exact E

private theorem sixMotion61x55 : ([8,8,6,6,4,2]++[5,4,1]).Perm [9,8,7,7,5,4,2,2] ∨ ConjugateTable ([8,8,6,6,4,2]++[5,4,1]) [9,8,7,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x103 : Both (rowsShape [9,8,7,7,5,4,2,2]) (six 9 9 8 8 6 4) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,2]) sixNode61x102 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x55
  exact E

private theorem sixNode61x104 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 10 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x103 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x41
  exact E

private theorem sixPath61x25 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 11 9 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x105 : Both (rowsShape [9,8,7,7,5,4,2,2]) (six 9 9 8 8 7 3) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,2]) sixNode61x102 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x55
  exact E

private theorem sixNode61x106 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 10 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x105 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x41
  exact E

private theorem sixPath61x26 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 11 10 5) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x56 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x107 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion61x56
  exact E

private theorem sixMotion61x57 : ([6,4,3]++[5,4,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,4,3]++[5,4,1]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x108 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode61x107 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x57
  exact E

private theorem sixNode61x109 : Both (rowsShape [9,7,6,6,4,1]) (six 7 7 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,6,4,1]) sixNode61x108 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x46
  exact E

private theorem sixNode61x110 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 8 8 8 2) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x109 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x47
  exact E

private theorem sixNode61x111 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 10 10 10 3) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x110 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x27 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 11 11 11 4) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x58 : ([3,3,2,1]++[3,3]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x112 : Both (rowsShape [6,5,4]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion61x58
  exact E

private theorem sixNode61x113 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 6 3 2 2) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x112 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x114 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 8 5 4 4) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x113 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x115 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 10 7 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x114 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x116 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 8 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x28 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x117 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x112 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x118 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 8 5 5 3) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x117 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x119 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 10 7 7 5) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x118 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x120 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 8 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x29 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x59 : ([4,3,3,1]++[3,3]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x121 : Both (rowsShape [6,5,5,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3x2_2_2 (by decide) sixMotion61x59
  exact E

private theorem sixMotion61x60 : ([6,5,5,1]++[4,4]).Perm [6,5,5,4,4,1] ∨ ConjugateTable ([6,5,5,1]++[4,4]) [6,5,5,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x122 : Both (rowsShape [6,5,5,4,4,1]) (six 6 6 6 4 2 1) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x121 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x60
  exact E

private theorem sixNode61x123 : Both (rowsShape [9,8,7,7,5,1]) (six 8 8 8 6 4 3) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x122 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x124 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 10 8 6 5) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x123 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x125 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 9 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x124 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x30 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 10 8 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x125 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x61 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x126 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion61x61
  exact E

private theorem sixMotion61x62 : ([6,4,2]++[4,4,3]).Perm [6,6,5,4,1,1] ∨ ConjugateTable ([6,4,2]++[4,4,3]) [6,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x127 : Both (rowsShape [6,6,5,4,1,1]) (six 5 5 5 3 3 2) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode61x126 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion61x62
  exact E

private theorem sixMotion61x63 : ([6,6,5,4,1,1]++[5,4,2]).Perm [9,7,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,1,1]++[5,4,2]) [9,7,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x128 : Both (rowsShape [9,7,6,6,4,2]) (six 7 7 7 5 5 3) := by
  have E := six_join (w:=[9,7,6,6,4,2]) sixNode61x127 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x63
  exact E

private theorem sixNode61x129 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 9 7 6 4) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x128 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x51
  exact E

private theorem sixNode61x130 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 9 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x129 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x31 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 10 9 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x131 : Both (rowsShape [9,8,7,7,5,4,2,2]) (six 9 9 9 7 7 3) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,2]) sixNode61x62 sixAtom6_4_1x3_3_3_1_1 (by decide) sixMotion61x40
  exact E

private theorem sixNode61x132 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 9 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x131 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x41
  exact E

private theorem sixPath61x32 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x132 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x64 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x133 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion61x64
  exact E

private theorem sixMotion61x65 : ([6,5,2]++[4,4,4]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,2]++[4,4,4]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x134 : Both (rowsShape [6,6,5,5,2,1]) (six 5 5 5 4 3 3) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode61x133 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion61x65
  exact E

private theorem sixMotion61x66 : ([6,6,5,5,2,1]++[4,4,4]).Perm [9,8,7,7,4,2] ∨ ConjugateTable ([6,6,5,5,2,1]++[4,4,4]) [9,8,7,7,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x135 : Both (rowsShape [9,8,7,7,4,2]) (six 7 7 7 6 5 5) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode61x134 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion61x66
  exact E

private theorem sixMotion61x67 : ([9,8,7,7,4,2]++[6,5,1]).Perm [9,8,7,7,6,5,4,2,1] ∨ ConjugateTable ([9,8,7,7,4,2]++[6,5,1]) [9,8,7,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x136 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 10 10 10 9 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x135 sixAtom6_5_1x3_3_3_3 (by decide) sixMotion61x67
  exact E

private theorem sixNode61x137 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 10 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x33 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 11 7 7) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x137 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x68 : ([6,5,2]++[5,4,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,2]++[5,4,1]) [6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x138 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode61x133 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x68
  exact E

private theorem sixNode61x139 : Both (rowsShape [9,7,6,6,4,1]) (six 7 7 7 6 3 3) := by
  have E := six_join (w:=[9,7,6,6,4,1]) sixNode61x138 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x46
  exact E

private theorem sixNode61x140 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 9 8 5 4) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x139 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x47
  exact E

private theorem sixNode61x141 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 10 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x140 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x34 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 11 8 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x69 : ([3,3,2,2,1]++[4,3,3,1]).Perm [9,7,5,1] ∨ ConjugateTable ([3,3,2,2,1]++[4,3,3,1]) [9,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x142 : Both (rowsShape [9,7,5,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[9,7,5,1]) sixAtom3_3_2_2_1x2_2_2_2_2_1 ⟨true,sixAtom4_3_3_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x69
  exact E

private theorem sixMotion61x70 : ([9,7,5,1]++[6,5]).Perm [6,5,5,5,5,3,2,1,1] ∨ ConjugateTable ([9,7,5,1]++[6,5]) [6,5,5,5,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x143 : Both (rowsShape [6,5,5,5,5,3,2,1,1]) (six 7 7 7 6 4 2) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1,1]) sixNode61x142 sixAtom6_5x3_3_3_2 (by decide) sixMotion61x70
  exact E

private theorem sixMotion61x71 : ([6,5,5,5,5,3,2,1,1]++[5,4,2]).Perm [12,10,8,7,6,1] ∨ ConjugateTable ([6,5,5,5,5,3,2,1,1]++[5,4,2]) [12,10,8,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x144 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 9 8 6 3) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode61x143 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x71
  exact E

private theorem sixMotion61x72 : ([12,10,8,7,6,1]++[5,4,2]).Perm [12,10,8,7,6,5,4,2,1] ∨ ConjugateTable ([12,10,8,7,6,1]++[5,4,2]) [12,10,8,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x145 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 10 8 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x144 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x72
  exact E

private theorem sixPath61x35 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 11 9 5) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x146 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode61x133 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x68
  exact E

private theorem sixNode61x147 : Both (rowsShape [9,7,6,6,4,1]) (six 7 7 7 6 5 1) := by
  have E := six_join (w:=[9,7,6,6,4,1]) sixNode61x146 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x46
  exact E

private theorem sixNode61x148 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 9 8 7 2) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x147 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x47
  exact E

private theorem sixNode61x149 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 10 9 3) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x148 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x36 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 11 10 4) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x149 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x73 : ([4,3,2]++[4,4,2]).Perm [4,4,4,3,2,2] ∨ ConjugateTable ([4,3,2]++[4,4,2]) [4,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x150 : Both (rowsShape [4,4,4,3,2,2]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[4,4,4,3,2,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion61x73
  exact E

private theorem sixMotion61x74 : ([4,4,4,3,2,2]++[5,4,1]).Perm [5,4,4,4,4,3,2,2,1] ∨ ConjugateTable ([4,4,4,3,2,2]++[5,4,1]) [5,4,4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x151 : Both (rowsShape [5,4,4,4,4,3,2,2,1]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[5,4,4,4,4,3,2,2,1]) sixNode61x150 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x74
  exact E

private theorem sixMotion61x75 : ([5,4,4,4,4,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,2] ∨ ConjugateTable ([5,4,4,4,4,3,2,2,1]++[5,4,1]) [12,10,8,7,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x152 : Both (rowsShape [12,10,8,7,2]) (six 8 8 8 7 7 1) := by
  have E := six_join (w:=[12,10,8,7,2]) sixNode61x151 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x75
  exact E

private theorem sixMotion61x76 : ([12,10,8,7,2]++[5,4,2]).Perm [12,10,8,7,5,4,2,2] ∨ ConjugateTable ([12,10,8,7,2]++[5,4,2]) [12,10,8,7,5,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x153 : Both (rowsShape [12,10,8,7,5,4,2,2]) (six 10 10 10 9 9 2) := by
  have E := six_join (w:=[12,10,8,7,5,4,2,2]) sixNode61x152 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x76
  exact E

private theorem sixMotion61x77 : ([12,10,8,7,5,4,2,2]++[6,3,1,1]).Perm (finiteSourceRows 51) ∨ ConjugateTable ([12,10,8,7,5,4,2,2]++[6,3,1,1]) (finiteSourceRows 51) :=
  by decide +kernel

private theorem sixPath61x37 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 11 11 3) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x153 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x77
  exact E

private theorem sixMotion61x78 : ([5,3,2]++[4,4,2]).Perm [5,4,4,3,2,2] ∨ ConjugateTable ([5,3,2]++[4,4,2]) [5,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x154 : Both (rowsShape [5,4,4,3,2,2]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[5,4,4,3,2,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion61x78
  exact E

private theorem sixMotion61x79 : ([5,4,4,3,2,2]++[5,4,1]).Perm [9,8,6,5,2] ∨ ConjugateTable ([5,4,4,3,2,2]++[5,4,1]) [9,8,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x155 : Both (rowsShape [9,8,6,5,2]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[9,8,6,5,2]) sixNode61x154 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x79
  exact E

private theorem sixMotion61x80 : ([9,8,6,5,2]++[4,4,2]).Perm [8,8,6,6,4,3,2,2,1] ∨ ConjugateTable ([9,8,6,5,2]++[4,4,2]) [8,8,6,6,4,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x156 : Both (rowsShape [8,8,6,6,4,3,2,2,1]) (six 8 8 8 8 4 4) := by
  have E := six_join (w:=[8,8,6,6,4,3,2,2,1]) sixNode61x155 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion61x80
  exact E

private theorem sixMotion61x81 : ([8,8,6,6,4,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,5,4,2,2] ∨ ConjugateTable ([8,8,6,6,4,3,2,2,1]++[5,4,1]) [12,10,8,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x157 : Both (rowsShape [12,10,8,7,5,4,2,2]) (six 10 10 10 10 5 5) := by
  have E := six_join (w:=[12,10,8,7,5,4,2,2]) sixNode61x156 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x81
  exact E

private theorem sixPath61x38 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 12 7 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x157 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x77
  exact E

private theorem sixMotion61x82 : ([4,3,3,1]++[2,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,3,1]++[2,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x158 : Both (rowsShape [6,5,3,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion61x82
  exact E

private theorem sixMotion61x83 : ([6,5,3,1]++[4,4]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,3,1]++[4,4]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x159 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 5 5 2 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode61x158 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x83
  exact E

private theorem sixNode61x160 : Both (rowsShape [9,7,6,6,4,1]) (six 7 7 7 7 3 2) := by
  have E := six_join (w:=[9,7,6,6,4,1]) sixNode61x159 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x46
  exact E

private theorem sixNode61x161 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 9 9 5 3) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x160 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x47
  exact E

private theorem sixNode61x162 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 11 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x161 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x39 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 12 8 5) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x163 : Both (rowsShape [9,7,6,6,4,1]) (six 7 7 7 7 4 1) := by
  have E := six_join (w:=[9,7,6,6,4,1]) sixNode61x159 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x46
  exact E

private theorem sixNode61x164 : Both (rowsShape [9,8,7,7,5,4,2,1,1]) (six 9 9 9 9 6 2) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,1,1]) sixNode61x163 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x47
  exact E

private theorem sixNode61x165 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 11 11 11 11 8 3) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x164 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion61x48
  exact E

private theorem sixPath61x40 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 12 9 4) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x84 : ([4,4,2,1]++[4,4]).Perm [4,4,4,4,2,1] ∨ ConjugateTable ([4,4,2,1]++[4,4]) [4,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x166 : Both (rowsShape [4,4,4,4,2,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[4,4,4,4,2,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x84
  exact E

private theorem sixMotion61x85 : ([4,4,4,4,2,1]++[5,3,2]).Perm [5,4,4,4,4,3,2,2,1] ∨ ConjugateTable ([4,4,4,4,2,1]++[5,3,2]) [5,4,4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x167 : Both (rowsShape [5,4,4,4,4,3,2,2,1]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[5,4,4,4,4,3,2,2,1]) sixNode61x166 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion61x85
  exact E

private theorem sixNode61x168 : Both (rowsShape [12,10,8,7,2]) (six 8 8 8 8 6 1) := by
  have E := six_join (w:=[12,10,8,7,2]) sixNode61x167 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x75
  exact E

private theorem sixNode61x169 : Both (rowsShape [12,10,8,7,5,4,2,2]) (six 10 10 10 10 8 2) := by
  have E := six_join (w:=[12,10,8,7,5,4,2,2]) sixNode61x168 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x76
  exact E

private theorem sixPath61x41 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 12 10 3) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x169 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x77
  exact E

private theorem sixMotion61x86 : ([5,3,2]++[5,4,1]).Perm [6,5,4,3,2] ∨ ConjugateTable ([5,3,2]++[5,4,1]) [6,5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x170 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x86
  exact E

private theorem sixMotion61x87 : ([6,5,4,3,2]++[5,3,2]).Perm [8,8,6,4,3,1] ∨ ConjugateTable ([6,5,4,3,2]++[5,3,2]) [8,8,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x171 : Both (rowsShape [8,8,6,4,3,1]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[8,8,6,4,3,1]) sixNode61x170 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion61x87
  exact E

private theorem sixMotion61x88 : ([8,8,6,4,3,1]++[6,2,2]).Perm [8,8,6,6,4,3,2,2,1] ∨ ConjugateTable ([8,8,6,4,3,1]++[6,2,2]) [8,8,6,6,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x172 : Both (rowsShape [8,8,6,6,4,3,2,2,1]) (six 8 8 8 8 7 1) := by
  have E := six_join (w:=[8,8,6,6,4,3,2,2,1]) sixNode61x171 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion61x88
  exact E

private theorem sixNode61x173 : Both (rowsShape [12,10,8,7,5,4,2,2]) (six 10 10 10 10 9 1) := by
  have E := six_join (w:=[12,10,8,7,5,4,2,2]) sixNode61x172 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x81
  exact E

private theorem sixPath61x42 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 12 11 2) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x173 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x77
  exact E

private theorem sixMotion61x89 : ([5,4,2]++[5,4,1]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x174 : Both (rowsShape [5,5,4,4,2,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x89
  exact E

private theorem sixMotion61x90 : ([5,5,4,4,2,1]++[5,3,2]).Perm [9,8,6,5,3] ∨ ConjugateTable ([5,5,4,4,2,1]++[5,3,2]) [9,8,6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x175 : Both (rowsShape [9,8,6,5,3]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[9,8,6,5,3]) sixNode61x174 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion61x90
  exact E

private theorem sixMotion61x91 : ([9,8,6,5,3]++[5,4,1]).Perm [8,7,7,6,5,3,2,2,1] ∨ ConjugateTable ([9,8,6,5,3]++[5,4,1]) [8,7,7,6,5,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x176 : Both (rowsShape [8,7,7,6,5,3,2,2,1]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,2,1]) sixNode61x175 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x91
  exact E

private theorem sixMotion61x92 : ([8,7,7,6,5,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,6,4,3,1] ∨ ConjugateTable ([8,7,7,6,5,3,2,2,1]++[5,4,1]) [12,10,8,7,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x177 : Both (rowsShape [12,10,8,7,6,4,3,1]) (six 10 10 10 10 10 1) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1]) sixNode61x176 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x92
  exact E

private theorem sixMotion61x93 : ([12,10,8,7,6,4,3,1]++[5,2,2,1]).Perm (finiteSourceRows 51) ∨ ConjugateTable ([12,10,8,7,6,4,3,1]++[5,2,2,1]) (finiteSourceRows 51) :=
  by decide +kernel

private theorem sixPath61x43 : Both (rowsShape (finiteSourceRows 51)) (six 12 12 12 12 12 1) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x177 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion61x93
  exact E

private theorem sixMotion61x94 : ([4,4,3]++[4,3,1]).Perm [6,5,5,3] ∨ ConjugateTable ([4,4,3]++[4,3,1]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x178 : Both (rowsShape [6,5,5,3]) (six 6 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion61x94
  exact E

private theorem sixNode61x179 : Both (rowsShape [6,5,5,5,4,3,2,1]) (six 8 5 5 5 4 4) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1]) sixNode61x178 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x6
  exact E

private theorem sixNode61x180 : Both (rowsShape [12,10,8,7,5,1]) (six 10 7 7 7 6 6) := by
  have E := six_join (w:=[12,10,8,7,5,1]) sixNode61x179 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x7
  exact E

private theorem sixNode61x181 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 9 9 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x180 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x8
  exact E

private theorem sixPath61x44 : Both (rowsShape (finiteSourceRows 51)) (six 13 10 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x95 : ([5,5,2]++[5,1,1]).Perm [5,5,5,2,1,1] ∨ ConjugateTable ([5,5,2]++[5,1,1]) [5,5,5,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x182 : Both (rowsShape [5,5,5,2,1,1]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[5,5,5,2,1,1]) sixAtom5_5_2x3_2_2_2_2_1 sixAtom5_1_1x3_1_1_1_1 (by decide) sixMotion61x95
  exact E

private theorem sixMotion61x96 : ([5,5,5,2,1,1]++[5,5,2]).Perm [5,5,5,5,5,2,2,1,1] ∨ ConjugateTable ([5,5,5,2,1,1]++[5,5,2]) [5,5,5,5,5,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x183 : Both (rowsShape [5,5,5,5,5,2,2,1,1]) (six 8 5 5 5 5 3) := by
  have E := six_join (w:=[5,5,5,5,5,2,2,1,1]) sixNode61x182 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x96
  exact E

private theorem sixMotion61x97 : ([5,5,5,5,5,2,2,1,1]++[5,4,3]).Perm [12,10,8,7,6] ∨ ConjugateTable ([5,5,5,5,5,2,2,1,1]++[5,4,3]) [12,10,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x184 : Both (rowsShape [12,10,8,7,6]) (six 10 7 7 7 7 5) := by
  have E := six_join (w:=[12,10,8,7,6]) sixNode61x183 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion61x97
  exact E

private theorem sixNode61x185 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 9 9 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x184 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion61x29
  exact E

private theorem sixPath61x45 : Both (rowsShape (finiteSourceRows 51)) (six 13 10 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x185 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x186 : Both (rowsShape [6,5,5,4,4,1]) (six 7 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x32 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion61x22
  exact E

private theorem sixNode61x187 : Both (rowsShape [9,8,7,7,5,1]) (six 9 7 6 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x186 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x188 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 11 9 8 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x187 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x189 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 10 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x188 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x46 : Both (rowsShape (finiteSourceRows 51)) (six 13 11 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x189 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x98 : ([3,3,3,1]++[3,2]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,1]++[3,2]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x190 : Both (rowsShape [6,5,4]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion61x98
  exact E

private theorem sixNode61x191 : Both (rowsShape [6,5,5,4,4,1]) (six 7 5 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x190 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x192 : Both (rowsShape [9,8,7,7,5,1]) (six 9 7 7 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x191 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x193 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 11 9 9 8 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x192 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x194 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 10 10 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x193 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x47 : Both (rowsShape (finiteSourceRows 51)) (six 13 11 11 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x194 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x195 : Both (rowsShape [6,5,5,4,4,1]) (six 7 6 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x32 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x196 : Both (rowsShape [9,8,7,7,5,1]) (six 9 8 5 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x195 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x197 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 11 10 7 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x196 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x198 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 11 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x48 : Both (rowsShape (finiteSourceRows 51)) (six 13 12 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x198 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x99 : ([3,3,2,1,1]++[1]).Perm [6,3,2] ∨ ConjugateTable ([3,3,2,1,1]++[1]) [6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x199 : Both (rowsShape [6,3,2]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[6,3,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion61x99
  exact E

private theorem sixMotion61x100 : ([6,3,2]++[4,4,2]).Perm [6,4,4,3,2,2] ∨ ConjugateTable ([6,3,2]++[4,4,2]) [6,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x200 : Both (rowsShape [6,4,4,3,2,2]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[6,4,4,3,2,2]) sixNode61x199 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion61x100
  exact E

private theorem sixMotion61x101 : ([6,4,4,3,2,2]++[5,4,1]).Perm [9,8,6,5,2,1] ∨ ConjugateTable ([6,4,4,3,2,2]++[5,4,1]) [9,8,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x201 : Both (rowsShape [9,8,6,5,2,1]) (six 7 6 6 6 3 3) := by
  have E := six_join (w:=[9,8,6,5,2,1]) sixNode61x200 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x101
  exact E

private theorem sixMotion61x102 : ([9,8,6,5,2,1]++[5,3,2]).Perm [9,8,6,5,5,3,2,2,1] ∨ ConjugateTable ([9,8,6,5,2,1]++[5,3,2]) [9,8,6,5,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x202 : Both (rowsShape [9,8,6,5,5,3,2,2,1]) (six 9 8 8 8 4 4) := by
  have E := six_join (w:=[9,8,6,5,5,3,2,2,1]) sixNode61x201 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion61x102
  exact E

private theorem sixMotion61x103 : ([9,8,6,5,5,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,6,3,2,2,1] ∨ ConjugateTable ([9,8,6,5,5,3,2,2,1]++[5,4,1]) [12,10,8,7,6,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x203 : Both (rowsShape [12,10,8,7,6,3,2,2,1]) (six 11 10 10 10 5 5) := by
  have E := six_join (w:=[12,10,8,7,6,3,2,2,1]) sixNode61x202 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x103
  exact E

private theorem sixMotion61x104 : ([12,10,8,7,6,3,2,2,1]++[5,4,1]).Perm (finiteSourceRows 51) ∨ ConjugateTable ([12,10,8,7,6,3,2,2,1]++[5,4,1]) (finiteSourceRows 51) :=
  by decide +kernel

private theorem sixPath61x49 : Both (rowsShape (finiteSourceRows 51)) (six 13 12 12 12 6 6) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x203 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x104
  exact E

private theorem sixNode61x204 : Both (rowsShape [6,5,5,4,4,1]) (six 7 7 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,4,4,1]) sixNode61x72 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion61x22
  exact E

private theorem sixNode61x205 : Both (rowsShape [9,8,7,7,5,1]) (six 9 9 5 5 5 4) := by
  have E := six_join (w:=[9,8,7,7,5,1]) sixNode61x204 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion61x23
  exact E

private theorem sixNode61x206 : Both (rowsShape [9,8,7,7,6,5,4,2,1]) (six 11 11 7 7 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,5,4,2,1]) sixNode61x205 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion61x24
  exact E

private theorem sixNode61x207 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 12 8 8 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x25
  exact E

private theorem sixPath61x50 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x207 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x105 : ([3,3,2]++[3,1]).Perm [5,4,3] ∨ ConjugateTable ([3,3,2]++[3,1]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x208 : Both (rowsShape [5,4,3]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion61x105
  exact E

private theorem sixMotion61x106 : ([5,4,3]++[5,4,1]).Perm [6,5,5,4,2] ∨ ConjugateTable ([5,4,3]++[5,4,1]) [6,5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x209 : Both (rowsShape [6,5,5,4,2]) (six 6 6 3 3 3 1) := by
  have E := six_join (w:=[6,5,5,4,2]) sixNode61x208 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x106
  exact E

private theorem sixMotion61x107 : ([6,5,5,4,2]++[5,4,2]).Perm [8,8,6,6,4,1] ∨ ConjugateTable ([6,5,5,4,2]++[5,4,2]) [8,8,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x210 : Both (rowsShape [8,8,6,6,4,1]) (six 8 8 5 5 5 2) := by
  have E := six_join (w:=[8,8,6,6,4,1]) sixNode61x209 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x107
  exact E

private theorem sixMotion61x108 : ([8,8,6,6,4,1]++[5,4,2]).Perm [9,8,7,7,5,4,2,2] ∨ ConjugateTable ([8,8,6,6,4,1]++[5,4,2]) [9,8,7,7,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x211 : Both (rowsShape [9,8,7,7,5,4,2,2]) (six 10 10 7 7 7 3) := by
  have E := six_join (w:=[9,8,7,7,5,4,2,2]) sixNode61x210 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x108
  exact E

private theorem sixNode61x212 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 12 9 9 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x211 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion61x41
  exact E

private theorem sixPath61x51 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 10 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x109 : ([6,5,4]++[5,4,1]).Perm [6,5,5,5,3,1] ∨ ConjugateTable ([6,5,4]++[5,4,1]) [6,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x213 : Both (rowsShape [6,5,5,5,3,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode61x72 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x109
  exact E

private theorem sixMotion61x110 : ([6,5,5,5,3,1]++[6,2,2]).Perm [6,6,5,5,5,3,2,2,1] ∨ ConjugateTable ([6,5,5,5,3,1]++[6,2,2]) [6,6,5,5,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x214 : Both (rowsShape [6,6,5,5,5,3,2,2,1]) (six 8 8 6 6 6 1) := by
  have E := six_join (w:=[6,6,5,5,5,3,2,2,1]) sixNode61x213 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion61x110
  exact E

private theorem sixMotion61x111 : ([6,6,5,5,5,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,6,2] ∨ ConjugateTable ([6,6,5,5,5,3,2,2,1]++[5,4,1]) [12,10,8,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x215 : Both (rowsShape [12,10,8,7,6,2]) (six 10 10 8 8 8 1) := by
  have E := six_join (w:=[12,10,8,7,6,2]) sixNode61x214 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x111
  exact E

private theorem sixMotion61x112 : ([12,10,8,7,6,2]++[5,4,1]).Perm [12,10,8,7,6,5,4,2,1] ∨ ConjugateTable ([12,10,8,7,6,2]++[5,4,1]) [12,10,8,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x216 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 12 10 10 10 1) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x215 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x112
  exact E

private theorem sixPath61x52 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 11 11 11 2) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x216 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x113 : ([4,3,2]++[4,3,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x217 : Both (rowsShape [6,5,4,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion61x113
  exact E

private theorem sixMotion61x114 : ([6,5,4,2]++[4,4]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,4,2]++[4,4]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x218 : Both (rowsShape [6,6,5,5,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode61x217 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x114
  exact E

private theorem sixMotion61x115 : ([6,6,5,5,2,1]++[5,3,2]).Perm [6,6,5,5,5,3,2,2,1] ∨ ConjugateTable ([6,6,5,5,2,1]++[5,3,2]) [6,6,5,5,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x219 : Both (rowsShape [6,6,5,5,5,3,2,2,1]) (six 8 8 8 7 2 2) := by
  have E := six_join (w:=[6,6,5,5,5,3,2,2,1]) sixNode61x218 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion61x115
  exact E

private theorem sixNode61x220 : Both (rowsShape [12,10,8,7,6,2]) (six 10 10 10 9 3 3) := by
  have E := six_join (w:=[12,10,8,7,6,2]) sixNode61x219 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x111
  exact E

private theorem sixNode61x221 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 12 12 11 4 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x220 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x112
  exact E

private theorem sixPath61x53 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 12 5 5) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x221 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x222 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 12 12 11 5 3) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x220 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x112
  exact E

private theorem sixPath61x54 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 12 6 4) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x222 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x223 : Both (rowsShape [12,10,8,7,6,2]) (six 10 10 10 9 4 2) := by
  have E := six_join (w:=[12,10,8,7,6,2]) sixNode61x219 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x111
  exact E

private theorem sixNode61x224 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 12 12 11 6 2) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x223 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x112
  exact E

private theorem sixPath61x55 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 12 7 3) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x224 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixNode61x225 : Both (rowsShape [6,6,5,5,5,3,2,2,1]) (six 8 8 8 7 3 1) := by
  have E := six_join (w:=[6,6,5,5,5,3,2,2,1]) sixNode61x218 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion61x115
  exact E

private theorem sixNode61x226 : Both (rowsShape [12,10,8,7,6,2]) (six 10 10 10 9 5 1) := by
  have E := six_join (w:=[12,10,8,7,6,2]) sixNode61x225 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x111
  exact E

private theorem sixNode61x227 : Both (rowsShape [12,10,8,7,6,5,4,2,1]) (six 12 12 12 11 7 1) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,1]) sixNode61x226 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x112
  exact E

private theorem sixPath61x56 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 12 8 2) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x227 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion61x9
  exact E

private theorem sixMotion61x116 : ([4,3,2]++[4,4,1]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x228 : Both (rowsShape [4,4,4,3,2,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion61x116
  exact E

private theorem sixMotion61x117 : ([4,4,4,3,2,1]++[4,4,2]).Perm [9,8,6,5] ∨ ConjugateTable ([4,4,4,3,2,1]++[4,4,2]) [9,8,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x229 : Both (rowsShape [9,8,6,5]) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=[9,8,6,5]) sixNode61x228 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion61x117
  exact E

private theorem sixMotion61x118 : ([9,8,6,5]++[4,4]).Perm [6,6,6,6,4,3,2,2,1] ∨ ConjugateTable ([9,8,6,5]++[4,4]) [6,6,6,6,4,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x230 : Both (rowsShape [6,6,6,6,4,3,2,2,1]) (six 8 8 8 7 4 1) := by
  have E := six_join (w:=[6,6,6,6,4,3,2,2,1]) sixNode61x229 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x118
  exact E

private theorem sixMotion61x119 : ([6,6,6,6,4,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,5,4] ∨ ConjugateTable ([6,6,6,6,4,3,2,2,1]++[5,4,1]) [12,10,8,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x231 : Both (rowsShape [12,10,8,7,5,4]) (six 10 10 10 9 6 1) := by
  have E := six_join (w:=[12,10,8,7,5,4]) sixNode61x230 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x119
  exact E

private theorem sixMotion61x120 : ([12,10,8,7,5,4]++[6,2,2]).Perm [12,10,8,7,6,5,4,2,2] ∨ ConjugateTable ([12,10,8,7,5,4]++[6,2,2]) [12,10,8,7,6,5,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x232 : Both (rowsShape [12,10,8,7,6,5,4,2,2]) (six 12 12 12 11 8 1) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,2]) sixNode61x231 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion61x120
  exact E

private theorem sixMotion61x121 : ([12,10,8,7,6,5,4,2,2]++[3,1,1]).Perm (finiteSourceRows 51) ∨ ConjugateTable ([12,10,8,7,6,5,4,2,2]++[3,1,1]) (finiteSourceRows 51) :=
  by decide +kernel

private theorem sixPath61x57 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 12 9 1) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x232 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion61x121
  exact E

private theorem sixMotion61x122 : ([4,3,2,1]++[4,4]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x233 : Both (rowsShape [6,5,4,3]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x122
  exact E

private theorem sixMotion61x123 : ([6,5,4,3]++[4,4,1]).Perm [7,6,6,5,2,1] ∨ ConjugateTable ([6,5,4,3]++[4,4,1]) [7,6,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x234 : Both (rowsShape [7,6,6,5,2,1]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[7,6,6,5,2,1]) sixNode61x233 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion61x123
  exact E

private theorem sixMotion61x124 : ([7,6,6,5,2,1]++[5,3,2]).Perm [7,6,6,5,5,3,2,2,1] ∨ ConjugateTable ([7,6,6,5,2,1]++[5,3,2]) [7,6,6,5,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x235 : Both (rowsShape [7,6,6,5,5,3,2,2,1]) (six 8 8 8 8 3 2) := by
  have E := six_join (w:=[7,6,6,5,5,3,2,2,1]) sixNode61x234 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion61x124
  exact E

private theorem sixMotion61x125 : ([7,6,6,5,5,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,6,3,1] ∨ ConjugateTable ([7,6,6,5,5,3,2,2,1]++[5,4,1]) [12,10,8,7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode61x236 : Both (rowsShape [12,10,8,7,6,3,1]) (six 10 10 10 10 4 3) := by
  have E := six_join (w:=[12,10,8,7,6,3,1]) sixNode61x235 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x125
  exact E

private theorem sixMotion61x126 : ([12,10,8,7,6,3,1]++[5,4,1]).Perm [12,10,8,7,6,5,4,3,1,1] ∨ ConjugateTable ([12,10,8,7,6,3,1]++[5,4,1]) [12,10,8,7,6,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x237 : Both (rowsShape [12,10,8,7,6,5,4,3,1,1]) (six 12 12 12 12 5 4) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,3,1,1]) sixNode61x236 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x126
  exact E

private theorem sixMotion61x127 : ([12,10,8,7,6,5,4,3,1,1]++[2,2]).Perm (finiteSourceRows 51) ∨ ConjugateTable ([12,10,8,7,6,5,4,3,1,1]++[2,2]) (finiteSourceRows 51) :=
  by decide +kernel

private theorem sixPath61x58 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 13 5 4) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x237 sixAtom2_2x1_1_1_1 (by decide) sixMotion61x127
  exact E

private theorem sixMotion61x128 : ([4,3,2,1]++[4,4]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode61x238 : Both (rowsShape [4,4,4,3,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x128
  exact E

private theorem sixNode61x239 : Both (rowsShape [9,8,6,5]) (six 6 6 6 6 2 2) := by
  have E := six_join (w:=[9,8,6,5]) sixNode61x238 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion61x117
  exact E

private theorem sixNode61x240 : Both (rowsShape [6,6,6,6,4,3,2,2,1]) (six 8 8 8 8 2 2) := by
  have E := six_join (w:=[6,6,6,6,4,3,2,2,1]) sixNode61x239 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x118
  exact E

private theorem sixNode61x241 : Both (rowsShape [12,10,8,7,5,4]) (six 10 10 10 10 3 3) := by
  have E := six_join (w:=[12,10,8,7,5,4]) sixNode61x240 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion61x119
  exact E

private theorem sixNode61x242 : Both (rowsShape [12,10,8,7,6,5,4,2,2]) (six 12 12 12 12 5 3) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,2]) sixNode61x241 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion61x120
  exact E

private theorem sixPath61x59 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 13 6 3) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x242 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion61x121
  exact E

private theorem sixNode61x243 : Both (rowsShape [12,10,8,7,5,4]) (six 10 10 10 10 4 2) := by
  have E := six_join (w:=[12,10,8,7,5,4]) sixNode61x240 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x119
  exact E

private theorem sixNode61x244 : Both (rowsShape [12,10,8,7,6,5,4,2,2]) (six 12 12 12 12 6 2) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,2]) sixNode61x243 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion61x120
  exact E

private theorem sixPath61x60 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 13 7 2) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x244 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion61x121
  exact E

private theorem sixNode61x245 : Both (rowsShape [9,8,6,5]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[9,8,6,5]) sixNode61x238 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion61x117
  exact E

private theorem sixNode61x246 : Both (rowsShape [6,6,6,6,4,3,2,2,1]) (six 8 8 8 8 3 1) := by
  have E := six_join (w:=[6,6,6,6,4,3,2,2,1]) sixNode61x245 sixAtom4_4x2_2_2_2 (by decide) sixMotion61x118
  exact E

private theorem sixNode61x247 : Both (rowsShape [12,10,8,7,5,4]) (six 10 10 10 10 5 1) := by
  have E := six_join (w:=[12,10,8,7,5,4]) sixNode61x246 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion61x119
  exact E

private theorem sixNode61x248 : Both (rowsShape [12,10,8,7,6,5,4,2,2]) (six 12 12 12 12 7 1) := by
  have E := six_join (w:=[12,10,8,7,6,5,4,2,2]) sixNode61x247 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion61x120
  exact E

private theorem sixPath61x61 : Both (rowsShape (finiteSourceRows 51)) (six 13 13 13 13 8 1) := by
  have E := six_join (w:=(finiteSourceRows 51)) sixNode61x248 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion61x121
  exact E

theorem sixEx61_valid : ∀ x ∈ sixEx61, SixLabel.valid 51 x := by
  simp only [sixEx61,List.forall_mem_cons]
  exact ⟨sixPath61x0,
    sixPath61x1,
    sixPath61x2,
    sixPath61x3,
    sixPath61x4,
    sixPath61x5,
    sixPath61x6,
    sixPath61x7,
    sixPath61x8,
    sixPath61x9,
    sixPath61x10,
    sixPath61x11,
    sixPath61x12,
    sixPath61x13,
    sixPath61x14,
    sixPath61x15,
    sixPath61x16,
    sixPath61x17,
    sixPath61x18,
    sixPath61x19,
    sixPath61x20,
    sixPath61x21,
    sixPath61x22,
    sixPath61x23,
    sixPath61x24,
    sixPath61x25,
    sixPath61x26,
    sixPath61x27,
    sixPath61x28,
    sixPath61x29,
    sixPath61x30,
    sixPath61x31,
    sixPath61x32,
    sixPath61x33,
    sixPath61x34,
    sixPath61x35,
    sixPath61x36,
    sixPath61x37,
    sixPath61x38,
    sixPath61x39,
    sixPath61x40,
    sixPath61x41,
    sixPath61x42,
    sixPath61x43,
    sixPath61x44,
    sixPath61x45,
    sixPath61x46,
    sixPath61x47,
    sixPath61x48,
    sixPath61x49,
    sixPath61x50,
    sixPath61x51,
    sixPath61x52,
    sixPath61x53,
    sixPath61x54,
    sixPath61x55,
    sixPath61x56,
    sixPath61x57,
    sixPath61x58,
    sixPath61x59,
    sixPath61x60,
    sixPath61x61,by simp⟩

#print axioms sixEx61_valid
end
end KiwiLean.S0047.FiniteCore
