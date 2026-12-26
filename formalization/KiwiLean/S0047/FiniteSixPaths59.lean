import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion56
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

/-! Explicit six-row paths at degree 59. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion59x0 : ([5,4,2]++[3,2,1]).Perm [6,5,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,2,1]) [6,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x0 : Both (rowsShape [6,5,3,2,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x0
  exact E

private theorem sixMotion59x1 : ([6,5,3,2,1]++[4,4,4]).Perm [8,7,6,5,2,1] ∨ ConjugateTable ([6,5,3,2,1]++[4,4,4]) [8,7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x1 : Both (rowsShape [8,7,6,5,2,1]) (six 5 5 5 5 5 4) := by
  have E := six_join (w:=[8,7,6,5,2,1]) sixNode59x0 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x1
  exact E

private theorem sixMotion59x2 : ([8,7,6,5,2,1]++[4,4,4]).Perm [9,8,7,7,4,3,2,1] ∨ ConjugateTable ([8,7,6,5,2,1]++[4,4,4]) [9,8,7,7,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x2 : Both (rowsShape [9,8,7,7,4,3,2,1]) (six 7 7 7 7 7 6) := by
  have E := six_join (w:=[9,8,7,7,4,3,2,1]) sixNode59x1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x2
  exact E

private theorem sixMotion59x3 : ([9,8,7,7,4,3,2,1]++[5,4,2,1]).Perm [12,10,8,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,4,3,2,1]++[5,4,2,1]) [12,10,8,7,5,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x3 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 9 9 9 9 9 8) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x2 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x3
  exact E

private theorem sixMotion59x4 : ([12,10,8,7,5,4,4,2,1]++[3,2,1]).Perm (finiteSourceRows 49) ∨ ConjugateTable ([12,10,8,7,5,4,4,2,1]++[3,2,1]) (finiteSourceRows 49) :=
  by decide +kernel

private theorem sixPath59x0 : Both (rowsShape (finiteSourceRows 49)) (six 10 10 10 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x5 : ([5,3,3]++[3,2,1]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,3]++[3,2,1]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x4 : Both (rowsShape [6,5,4,1,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,1,1]) sixAtom5_3_3x3_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x5
  exact E

private theorem sixMotion59x6 : ([6,5,4,1,1]++[4,4,4]).Perm [8,6,6,6,2,1] ∨ ConjugateTable ([6,5,4,1,1]++[4,4,4]) [8,6,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x5 : Both (rowsShape [8,6,6,6,2,1]) (six 6 5 5 5 4 4) := by
  have E := six_join (w:=[8,6,6,6,2,1]) sixNode59x4 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x6
  exact E

private theorem sixMotion59x7 : ([8,6,6,6,2,1]++[4,4,4]).Perm [9,8,7,7,4,4,1,1] ∨ ConjugateTable ([8,6,6,6,2,1]++[4,4,4]) [9,8,7,7,4,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x6 : Both (rowsShape [9,8,7,7,4,4,1,1]) (six 8 7 7 7 6 6) := by
  have E := six_join (w:=[9,8,7,7,4,4,1,1]) sixNode59x5 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x7
  exact E

private theorem sixMotion59x8 : ([9,8,7,7,4,4,1,1]++[5,3,2,2]).Perm [12,10,8,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,4,4,1,1]++[5,3,2,2]) [12,10,8,7,5,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x7 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 9 9 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x6 ⟨true,sixAtom5_3_2_2x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x8
  exact E

private theorem sixPath59x1 : Both (rowsShape (finiteSourceRows 49)) (six 11 10 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x9 : ([5,4,2]++[4,1,1]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,4,2]++[4,1,1]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x8 : Both (rowsShape [5,4,4,2,1,1]) (six 4 3 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion59x9
  exact E

private theorem sixMotion59x10 : ([5,4,4,2,1,1]++[5,4,3]).Perm [5,5,4,4,4,3,2,1,1] ∨ ConjugateTable ([5,4,4,2,1,1]++[5,4,3]) [5,5,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x9 : Both (rowsShape [5,5,4,4,4,3,2,1,1]) (six 6 5 5 5 5 3) := by
  have E := six_join (w:=[5,5,4,4,4,3,2,1,1]) sixNode59x8 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion59x10
  exact E

private theorem sixMotion59x11 : ([5,5,4,4,4,3,2,1,1]++[5,5,2]).Perm [12,10,8,7,4] ∨ ConjugateTable ([5,5,4,4,4,3,2,1,1]++[5,5,2]) [12,10,8,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x10 : Both (rowsShape [12,10,8,7,4]) (six 8 7 7 7 7 5) := by
  have E := six_join (w:=[12,10,8,7,4]) sixNode59x9 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x11
  exact E

private theorem sixMotion59x12 : ([12,10,8,7,4]++[5,4,2,1]).Perm [12,10,8,7,5,4,4,2,1] ∨ ConjugateTable ([12,10,8,7,4]++[5,4,2,1]) [12,10,8,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x11 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 9 9 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x10 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x12
  exact E

private theorem sixPath59x2 : Both (rowsShape (finiteSourceRows 49)) (six 11 10 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x13 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x12 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x13
  exact E

private theorem sixMotion59x14 : ([6,5,3]++[5,5,2]).Perm [6,6,5,4,4,1] ∨ ConjugateTable ([6,5,3]++[5,5,2]) [6,6,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x13 : Both (rowsShape [6,6,5,4,4,1]) (six 5 5 4 4 4 4) := by
  have E := six_join (w:=[6,6,5,4,4,1]) sixNode59x12 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x14
  exact E

private theorem sixMotion59x15 : ([6,6,5,4,4,1]++[5,5,2]).Perm [9,8,7,7,5,2] ∨ ConjugateTable ([6,6,5,4,4,1]++[5,5,2]) [9,8,7,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x14 : Both (rowsShape [9,8,7,7,5,2]) (six 7 7 6 6 6 6) := by
  have E := six_join (w:=[9,8,7,7,5,2]) sixNode59x13 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x15
  exact E

private theorem sixMotion59x16 : ([9,8,7,7,5,2]++[4,4,1]).Perm [9,8,7,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,5,2]++[4,4,1]) [9,8,7,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x15 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 9 9 8 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x14 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion59x16
  exact E

private theorem sixMotion59x17 : ([9,8,7,7,5,4,4,2,1]++[3,2,1]).Perm [12,10,8,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,5,4,4,2,1]++[3,2,1]) [12,10,8,7,5,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x16 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x3 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x18 : ([6,5,1]++[5,5,2]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,1]++[5,5,2]) [6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x17 : Both (rowsShape [6,5,5,5,2,1]) (six 5 5 4 4 3 3) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixAtom6_5_1x3_3_2_2_1_1 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x18
  exact E

private theorem sixMotion59x19 : ([6,5,5,5,2,1]++[4,4,4]).Perm [9,8,7,7,4,1] ∨ ConjugateTable ([6,5,5,5,2,1]++[4,4,4]) [9,8,7,7,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x18 : Both (rowsShape [9,8,7,7,4,1]) (six 7 7 6 6 5 5) := by
  have E := six_join (w:=[9,8,7,7,4,1]) sixNode59x17 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x19
  exact E

private theorem sixMotion59x20 : ([9,8,7,7,4,1]++[5,4,2]).Perm [9,8,7,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,4,1]++[5,4,2]) [9,8,7,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x19 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 9 9 8 8 7 6) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x18 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x20
  exact E

private theorem sixNode59x20 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 9 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x4 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 10 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x21 : ([6,6,5,4,4,1]++[5,4,2]).Perm [9,8,7,7,4,2] ∨ ConjugateTable ([6,6,5,4,4,1]++[5,4,2]) [9,8,7,7,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x21 : Both (rowsShape [9,8,7,7,4,2]) (six 7 7 6 6 6 5) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x13 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x21
  exact E

private theorem sixMotion59x22 : ([9,8,7,7,4,2]++[5,4,1]).Perm [9,8,7,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,4,2]++[5,4,1]) [9,8,7,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x22 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 9 9 8 8 8 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x21 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x23 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 9 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x5 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 10 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x23 : ([5,4,2]++[5,4,3]).Perm [6,6,5,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,3]) [6,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x24 : Both (rowsShape [6,6,5,4,2]) (six 4 4 4 4 4 3) := by
  have E := six_join (w:=[6,6,5,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion59x23
  exact E

private theorem sixMotion59x24 : ([6,6,5,4,2]++[5,3,3,1]).Perm [9,8,7,5,4,2] ∨ ConjugateTable ([6,6,5,4,2]++[5,3,3,1]) [9,8,7,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x25 : Both (rowsShape [9,8,7,5,4,2]) (six 6 6 6 6 6 5) := by
  have E := six_join (w:=[9,8,7,5,4,2]) sixNode59x24 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion59x24
  exact E

private theorem sixMotion59x25 : ([9,8,7,5,4,2]++[7,4,1]).Perm [9,8,7,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,5,4,2]++[7,4,1]) [9,8,7,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x26 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 9 9 9 7 7 6) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x25 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion59x25
  exact E

private theorem sixNode59x27 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 8 8 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x6 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x26 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x28 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion59x26
  exact E

private theorem sixMotion59x27 : ([6,5,2]++[4,4,4]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,2]++[4,4,4]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x29 : Both (rowsShape [6,6,5,5,2,1]) (six 5 5 5 4 3 3) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode59x28 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x27
  exact E

private theorem sixMotion59x28 : ([6,6,5,5,2,1]++[4,4,4]).Perm [9,8,7,7,4,2] ∨ ConjugateTable ([6,6,5,5,2,1]++[4,4,4]) [9,8,7,7,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x30 : Both (rowsShape [9,8,7,7,4,2]) (six 7 7 7 6 5 5) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x29 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x28
  exact E

private theorem sixNode59x31 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 9 9 9 8 6 6) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x30 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x32 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x7 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixNode59x33 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 9 9 9 8 7 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x30 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x34 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 9 8 6) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x8 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x29 : ([5,4,2]++[4,4,1]).Perm [6,5,4,4,1] ∨ ConjugateTable ([5,4,2]++[4,4,1]) [6,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x35 : Both (rowsShape [6,5,4,4,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,4,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion59x29
  exact E

private theorem sixMotion59x30 : ([6,5,4,4,1]++[5,3,2,1]).Perm [6,5,5,4,4,3,2,1,1] ∨ ConjugateTable ([6,5,4,4,1]++[5,3,2,1]) [6,5,5,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x36 : Both (rowsShape [6,5,5,4,4,3,2,1,1]) (six 6 6 6 5 5 3) := by
  have E := six_join (w:=[6,5,5,4,4,3,2,1,1]) sixNode59x35 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x30
  exact E

private theorem sixMotion59x31 : ([6,5,5,4,4,3,2,1,1]++[5,4,2]).Perm [12,10,8,7,4,1] ∨ ConjugateTable ([6,5,5,4,4,3,2,1,1]++[5,4,2]) [12,10,8,7,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x37 : Both (rowsShape [12,10,8,7,4,1]) (six 8 8 8 7 7 4) := by
  have E := six_join (w:=[12,10,8,7,4,1]) sixNode59x36 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x31
  exact E

private theorem sixMotion59x32 : ([12,10,8,7,4,1]++[5,4,2]).Perm [12,10,8,7,5,4,4,2,1] ∨ ConjugateTable ([12,10,8,7,4,1]++[5,4,2]) [12,10,8,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x38 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 9 9 5) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x37 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x32
  exact E

private theorem sixPath59x9 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x33 : ([4,3,3,1]++[2,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,3,1]++[2,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x39 : Both (rowsShape [6,5,3,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion59x33
  exact E

private theorem sixMotion59x34 : ([6,5,3,1]++[5,5,2]).Perm [7,6,5,4,4,1] ∨ ConjugateTable ([6,5,3,1]++[5,5,2]) [7,6,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x40 : Both (rowsShape [7,6,5,4,4,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[7,6,5,4,4,1]) sixNode59x39 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x34
  exact E

private theorem sixMotion59x35 : ([7,6,5,4,4,1]++[5,5,2]).Perm [9,8,7,7,5,2,1] ∨ ConjugateTable ([7,6,5,4,4,1]++[5,5,2]) [9,8,7,7,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x41 : Both (rowsShape [9,8,7,7,5,2,1]) (six 7 7 7 7 6 5) := by
  have E := six_join (w:=[9,8,7,7,5,2,1]) sixNode59x40 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x35
  exact E

private theorem sixMotion59x36 : ([9,8,7,7,5,2,1]++[4,4]).Perm [9,8,7,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,5,2,1]++[4,4]) [9,8,7,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x42 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 9 9 9 9 6 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x41 sixAtom4_4x2_2_2_2 (by decide) sixMotion59x36
  exact E

private theorem sixNode59x43 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 10 7 6) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x10 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 11 8 7) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x37 : ([5,3,2]++[5,4,1]).Perm [6,5,4,3,2] ∨ ConjugateTable ([5,3,2]++[5,4,1]) [6,5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x44 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x37
  exact E

private theorem sixMotion59x38 : ([6,5,4,3,2]++[5,4,1,1]).Perm [6,5,5,4,4,3,2,1,1] ∨ ConjugateTable ([6,5,4,3,2]++[5,4,1,1]) [6,5,5,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x45 : Both (rowsShape [6,5,5,4,4,3,2,1,1]) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=[6,5,5,4,4,3,2,1,1]) sixNode59x44 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x38
  exact E

private theorem sixNode59x46 : Both (rowsShape [12,10,8,7,4,1]) (six 8 8 8 8 6 4) := by
  have E := six_join (w:=[12,10,8,7,4,1]) sixNode59x45 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x31
  exact E

private theorem sixNode59x47 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 10 8 5) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x46 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x32
  exact E

private theorem sixPath59x11 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 11 9 6) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixNode59x48 : Both (rowsShape [6,5,4,4,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion59x29
  exact E

private theorem sixNode59x49 : Both (rowsShape [6,5,5,4,4,3,2,1,1]) (six 6 6 6 6 5 2) := by
  have E := six_join (w:=[6,5,5,4,4,3,2,1,1]) sixNode59x48 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x30
  exact E

private theorem sixNode59x50 : Both (rowsShape [12,10,8,7,4,1]) (six 8 8 8 8 7 3) := by
  have E := six_join (w:=[12,10,8,7,4,1]) sixNode59x49 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x31
  exact E

private theorem sixNode59x51 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 10 9 4) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x50 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x32
  exact E

private theorem sixPath59x12 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 11 10 5) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x39 : ([5,4,2]++[5,4,1]).Perm [6,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [6,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x52 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion59x39
  exact E

private theorem sixMotion59x40 : ([6,5,4,4,2]++[5,3,1,1]).Perm [6,5,5,4,4,3,2,1,1] ∨ ConjugateTable ([6,5,4,4,2]++[5,3,1,1]) [6,5,5,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x53 : Both (rowsShape [6,5,5,4,4,3,2,1,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[6,5,5,4,4,3,2,1,1]) sixNode59x52 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion59x40
  exact E

private theorem sixNode59x54 : Both (rowsShape [12,10,8,7,4,1]) (six 8 8 8 8 8 2) := by
  have E := six_join (w:=[12,10,8,7,4,1]) sixNode59x53 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x31
  exact E

private theorem sixNode59x55 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 10 10 10 10 10 3) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x54 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion59x32
  exact E

private theorem sixPath59x13 : Both (rowsShape (finiteSourceRows 49)) (six 11 11 11 11 11 4) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x41 : ([5,4,1]++[4,2,1]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,4,1]++[4,2,1]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x56 : Both (rowsShape [5,4,4,2,1,1]) (six 5 3 3 2 2 2) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion59x41
  exact E

private theorem sixNode59x57 : Both (rowsShape [5,5,4,4,4,3,2,1,1]) (six 7 5 5 4 4 4) := by
  have E := six_join (w:=[5,5,4,4,4,3,2,1,1]) sixNode59x56 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion59x10
  exact E

private theorem sixNode59x58 : Both (rowsShape [12,10,8,7,4]) (six 9 7 7 6 6 6) := by
  have E := six_join (w:=[12,10,8,7,4]) sixNode59x57 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x11
  exact E

private theorem sixNode59x59 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 9 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x58 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x12
  exact E

private theorem sixPath59x14 : Both (rowsShape (finiteSourceRows 49)) (six 12 10 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixNode59x60 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 9 7 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x14 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion59x16
  exact E

private theorem sixNode59x61 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 10 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x15 : Both (rowsShape (finiteSourceRows 49)) (six 12 11 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x42 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x62 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion59x42
  exact E

private theorem sixMotion59x43 : ([6,5,4]++[4,4]).Perm [5,5,5,5,2,1] ∨ ConjugateTable ([6,5,4]++[4,4]) [5,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x63 : Both (rowsShape [5,5,5,5,2,1]) (six 6 5 4 4 2 2) := by
  have E := six_join (w:=[5,5,5,5,2,1]) sixNode59x62 sixAtom4_4x2_2_2_2 (by decide) sixMotion59x43
  exact E

private theorem sixMotion59x44 : ([5,5,5,5,2,1]++[4,4,4]).Perm [9,8,7,7,4] ∨ ConjugateTable ([5,5,5,5,2,1]++[4,4,4]) [9,8,7,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x64 : Both (rowsShape [9,8,7,7,4]) (six 8 7 6 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,4]) sixNode59x63 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x44
  exact E

private theorem sixMotion59x45 : ([9,8,7,7,4]++[5,4,2,1]).Perm [9,8,7,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,4]++[5,4,2,1]) [9,8,7,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x65 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 9 8 8 6 6) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x64 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x45
  exact E

private theorem sixNode59x66 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 10 9 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x16 : Both (rowsShape (finiteSourceRows 49)) (six 12 11 10 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x46 : ([3,3,2,2]++[2,1]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,2]++[2,1]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x67 : Both (rowsShape [6,5,2]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion59x46
  exact E

private theorem sixNode59x68 : Both (rowsShape [6,6,5,5,2,1]) (six 6 5 5 3 3 3) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode59x67 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x27
  exact E

private theorem sixNode59x69 : Both (rowsShape [9,8,7,7,4,2]) (six 8 7 7 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x68 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x28
  exact E

private theorem sixNode59x70 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 9 9 7 6 6) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x69 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x71 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 10 10 8 7 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x17 : Both (rowsShape (finiteSourceRows 49)) (six 12 11 11 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x47 : ([4,4,3]++[3,2,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,4,3]++[3,2,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x72 : Both (rowsShape [6,5,4,2]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x47
  exact E

private theorem sixMotion59x48 : ([6,5,4,2]++[4,4]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,4,2]++[4,4]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x73 : Both (rowsShape [6,6,5,5,2,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode59x72 sixAtom4_4x2_2_2_2 (by decide) sixMotion59x48
  exact E

private theorem sixNode59x74 : Both (rowsShape [9,8,7,7,4,2]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x73 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x28
  exact E

private theorem sixNode59x75 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 9 9 9 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x74 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x76 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 10 10 10 6 6) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x18 : Both (rowsShape (finiteSourceRows 49)) (six 12 11 11 11 7 7) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x49 : ([5,5,2]++[5,5,1]).Perm [5,5,5,5,2,1] ∨ ConjugateTable ([5,5,2]++[5,5,1]) [5,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x77 : Both (rowsShape [5,5,5,5,2,1]) (six 6 6 4 3 2 2) := by
  have E := six_join (w:=[5,5,5,5,2,1]) sixAtom5_5_2x3_3_2_2_1_1 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion59x49
  exact E

private theorem sixNode59x78 : Both (rowsShape [9,8,7,7,4]) (six 8 8 6 5 4 4) := by
  have E := six_join (w:=[9,8,7,7,4]) sixNode59x77 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x44
  exact E

private theorem sixNode59x79 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 10 8 7 6 6) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x78 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x45
  exact E

private theorem sixNode59x80 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 11 9 8 7 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x19 : Both (rowsShape (finiteSourceRows 49)) (six 12 12 10 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x50 : ([3,3,2]++[3,3]).Perm [5,5,4] ∨ ConjugateTable ([3,3,2]++[3,3]) [5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x81 : Both (rowsShape [5,5,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion59x50
  exact E

private theorem sixMotion59x51 : ([5,5,4]++[4,4,1]).Perm [5,5,4,4,4,1] ∨ ConjugateTable ([5,5,4]++[4,4,1]) [5,5,4,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x82 : Both (rowsShape [5,5,4,4,4,1]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[5,5,4,4,4,1]) sixNode59x81 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion59x51
  exact E

private theorem sixMotion59x52 : ([5,5,4,4,4,1]++[5,5,2]).Perm [9,8,7,7,4] ∨ ConjugateTable ([5,5,4,4,4,1]++[5,5,2]) [9,8,7,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x83 : Both (rowsShape [9,8,7,7,4]) (six 8 8 7 4 4 4) := by
  have E := six_join (w:=[9,8,7,7,4]) sixNode59x82 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion59x52
  exact E

private theorem sixNode59x84 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 10 9 6 6 6) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x83 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x45
  exact E

private theorem sixNode59x85 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 11 10 7 7 7) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x20 : Both (rowsShape (finiteSourceRows 49)) (six 12 12 11 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x53 : ([3,3,2]++[3,3,3]).Perm [6,6,5] ∨ ConjugateTable ([3,3,2]++[3,3,3]) [6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x86 : Both (rowsShape [6,6,5]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion59x53
  exact E

private theorem sixMotion59x54 : ([6,6,5]++[4,4,2]).Perm [6,6,5,4,4,2] ∨ ConjugateTable ([6,6,5]++[4,4,2]) [6,6,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x87 : Both (rowsShape [6,6,5,4,4,2]) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=[6,6,5,4,4,2]) sixNode59x86 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion59x54
  exact E

private theorem sixMotion59x55 : ([6,6,5,4,4,2]++[5,4,1]).Perm [9,8,7,7,4,2] ∨ ConjugateTable ([6,6,5,4,4,2]++[5,4,1]) [9,8,7,7,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x88 : Both (rowsShape [9,8,7,7,4,2]) (six 8 8 7 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x87 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x55
  exact E

private theorem sixNode59x89 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 10 9 8 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x88 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x90 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 11 10 9 6 6) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x21 : Both (rowsShape (finiteSourceRows 49)) (six 12 12 11 10 7 7) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x56 : ([3,3,2,1]++[3,3]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x91 : Both (rowsShape [6,5,4]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion59x56
  exact E

private theorem sixNode59x92 : Both (rowsShape [5,5,5,5,2,1]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[5,5,5,5,2,1]) sixNode59x91 sixAtom4_4x2_2_2_2 (by decide) sixMotion59x43
  exact E

private theorem sixNode59x93 : Both (rowsShape [9,8,7,7,4]) (six 8 8 8 5 3 3) := by
  have E := six_join (w:=[9,8,7,7,4]) sixNode59x92 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x44
  exact E

private theorem sixNode59x94 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 10 10 7 5 5) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x93 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x45
  exact E

private theorem sixNode59x95 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 11 11 8 6 6) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x22 : Both (rowsShape (finiteSourceRows 49)) (six 12 12 12 9 7 7) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x57 : ([4,3,2]++[4,3,3]).Perm [6,6,5,2] ∨ ConjugateTable ([4,3,2]++[4,3,3]) [6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x96 : Both (rowsShape [6,6,5,2]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion59x57
  exact E

private theorem sixMotion59x58 : ([6,6,5,2]++[4,4]).Perm [6,6,5,4,4,2] ∨ ConjugateTable ([6,6,5,2]++[4,4]) [6,6,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x97 : Both (rowsShape [6,6,5,4,4,2]) (six 6 6 6 5 2 2) := by
  have E := six_join (w:=[6,6,5,4,4,2]) sixNode59x96 sixAtom4_4x2_2_2_2 (by decide) sixMotion59x58
  exact E

private theorem sixNode59x98 : Both (rowsShape [9,8,7,7,4,2]) (six 8 8 8 7 3 3) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x97 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x55
  exact E

private theorem sixNode59x99 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 10 10 10 9 4 4) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x98 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x100 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 11 11 11 10 5 5) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x23 : Both (rowsShape (finiteSourceRows 49)) (six 12 12 12 11 6 6) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x59 : ([6,5,4]++[4,4,4]).Perm [6,6,6,6,2,1] ∨ ConjugateTable ([6,5,4]++[4,4,4]) [6,6,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x101 : Both (rowsShape [6,6,6,6,2,1]) (six 6 5 4 4 4 4) := by
  have E := six_join (w:=[6,6,6,6,2,1]) sixNode59x62 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x59
  exact E

private theorem sixMotion59x60 : ([6,6,6,6,2,1]++[4,4,4]).Perm [9,8,7,7,4,4] ∨ ConjugateTable ([6,6,6,6,2,1]++[4,4,4]) [9,8,7,7,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x102 : Both (rowsShape [9,8,7,7,4,4]) (six 8 7 6 6 6 6) := by
  have E := six_join (w:=[9,8,7,7,4,4]) sixNode59x101 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion59x60
  exact E

private theorem sixMotion59x61 : ([9,8,7,7,4,4]++[5,2,1]).Perm [9,8,7,7,5,4,4,2,1] ∨ ConjugateTable ([9,8,7,7,4,4]++[5,2,1]) [9,8,7,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x103 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 11 8 7 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x102 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion59x61
  exact E

private theorem sixNode59x104 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 12 9 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x24 : Both (rowsShape (finiteSourceRows 49)) (six 13 10 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x62 : ([4,3,2]++[4,3,2]).Perm [6,6,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,2]) [6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x105 : Both (rowsShape [6,6,4,2]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,4,2]) sixAtom4_3_2x2_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion59x62
  exact E

private theorem sixMotion59x63 : ([6,6,4,2]++[5,4]).Perm [6,6,5,4,4,2] ∨ ConjugateTable ([6,6,4,2]++[5,4]) [6,6,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x106 : Both (rowsShape [6,6,5,4,4,2]) (six 7 7 7 2 2 2) := by
  have E := six_join (w:=[6,6,5,4,4,2]) sixNode59x105 sixAtom5_4x3_3_3 (by decide) sixMotion59x63
  exact E

private theorem sixNode59x107 : Both (rowsShape [9,8,7,7,4,2]) (six 9 9 9 4 3 3) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x106 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x55
  exact E

private theorem sixNode59x108 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 11 11 11 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x107 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x109 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 12 12 12 7 5 5) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x25 : Both (rowsShape (finiteSourceRows 49)) (six 13 13 13 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixNode59x110 : Both (rowsShape [6,6,5,2]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_3x3_3_3_1 (by decide) sixMotion59x57
  exact E

private theorem sixNode59x111 : Both (rowsShape [6,6,5,4,4,2]) (six 7 7 7 4 1 1) := by
  have E := six_join (w:=[6,6,5,4,4,2]) sixNode59x110 sixAtom4_4x2_2_2_2 (by decide) sixMotion59x58
  exact E

private theorem sixNode59x112 : Both (rowsShape [9,8,7,7,4,2]) (six 9 9 9 6 2 2) := by
  have E := six_join (w:=[9,8,7,7,4,2]) sixNode59x111 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x55
  exact E

private theorem sixNode59x113 : Both (rowsShape [9,8,7,7,5,4,4,2,1]) (six 11 11 11 8 3 3) := by
  have E := six_join (w:=[9,8,7,7,5,4,4,2,1]) sixNode59x112 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x22
  exact E

private theorem sixNode59x114 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 12 12 12 9 4 4) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x17
  exact E

private theorem sixPath59x26 : Both (rowsShape (finiteSourceRows 49)) (six 13 13 13 10 5 5) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x114 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x64 : ([4,3,2]++[4,2,2]).Perm [6,6,3,2] ∨ ConjugateTable ([4,3,2]++[4,2,2]) [6,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x115 : Both (rowsShape [6,6,3,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,6,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_2_2x2_2_2_2 (by decide) sixMotion59x64
  exact E

private theorem sixMotion59x65 : ([6,6,3,2]++[4,4]).Perm [6,6,5,4,2,2] ∨ ConjugateTable ([6,6,3,2]++[4,4]) [6,6,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x116 : Both (rowsShape [6,6,5,4,2,2]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[6,6,5,4,2,2]) sixNode59x115 sixAtom4_4x2_2_2_2 (by decide) sixMotion59x65
  exact E

private theorem sixMotion59x66 : ([6,6,5,4,2,2]++[4,3,1]).Perm [6,6,5,4,4,3,2,2,1] ∨ ConjugateTable ([6,6,5,4,2,2]++[4,3,1]) [6,6,5,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x117 : Both (rowsShape [6,6,5,4,4,3,2,2,1]) (six 8 8 8 7 1 1) := by
  have E := six_join (w:=[6,6,5,4,4,3,2,2,1]) sixNode59x116 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion59x66
  exact E

private theorem sixMotion59x67 : ([6,6,5,4,4,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,4,2] ∨ ConjugateTable ([6,6,5,4,4,3,2,2,1]++[5,4,1]) [12,10,8,7,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x118 : Both (rowsShape [12,10,8,7,4,2]) (six 10 10 10 9 2 2) := by
  have E := six_join (w:=[12,10,8,7,4,2]) sixNode59x117 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x67
  exact E

private theorem sixMotion59x68 : ([12,10,8,7,4,2]++[5,4,1]).Perm [12,10,8,7,5,4,4,2,1] ∨ ConjugateTable ([12,10,8,7,4,2]++[5,4,1]) [12,10,8,7,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x119 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 12 12 12 11 3 3) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x118 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion59x68
  exact E

private theorem sixPath59x27 : Both (rowsShape (finiteSourceRows 49)) (six 13 13 13 12 4 4) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

private theorem sixMotion59x69 : ([5,4,2,1]++[5]).Perm [5,5,4,2,1] ∨ ConjugateTable ([5,4,2,1]++[5]) [5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x120 : Both (rowsShape [5,5,4,2,1]) (six 7 2 2 2 2 2) := by
  have E := six_join (w:=[5,5,4,2,1]) sixAtom5_4_2_1x2_2_2_2_2_2 sixAtom5x5 (by decide) sixMotion59x69
  exact E

private theorem sixMotion59x70 : ([5,5,4,2,1]++[5,4,3]).Perm [5,5,5,4,4,3,2,1] ∨ ConjugateTable ([5,5,4,2,1]++[5,4,3]) [5,5,5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode59x121 : Both (rowsShape [5,5,5,4,4,3,2,1]) (six 9 4 4 4 4 4) := by
  have E := six_join (w:=[5,5,5,4,4,3,2,1]) sixNode59x120 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion59x70
  exact E

private theorem sixMotion59x71 : ([5,5,5,4,4,3,2,1]++[5,4,2,1]).Perm [12,10,8,7,4] ∨ ConjugateTable ([5,5,5,4,4,3,2,1]++[5,4,2,1]) [12,10,8,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode59x122 : Both (rowsShape [12,10,8,7,4]) (six 11 6 6 6 6 6) := by
  have E := six_join (w:=[12,10,8,7,4]) sixNode59x121 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x71
  exact E

private theorem sixNode59x123 : Both (rowsShape [12,10,8,7,5,4,4,2,1]) (six 13 8 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,5,4,4,2,1]) sixNode59x122 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion59x12
  exact E

private theorem sixPath59x28 : Both (rowsShape (finiteSourceRows 49)) (six 14 9 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 49)) sixNode59x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion59x4
  exact E

theorem sixEx59_valid : ∀ x ∈ sixEx59, SixLabel.valid 49 x := by
  simp only [sixEx59,List.forall_mem_cons]
  exact ⟨sixPath59x0,
    sixPath59x1,
    sixPath59x2,
    sixPath59x3,
    sixPath59x4,
    sixPath59x5,
    sixPath59x6,
    sixPath59x7,
    sixPath59x8,
    sixPath59x9,
    sixPath59x10,
    sixPath59x11,
    sixPath59x12,
    sixPath59x13,
    sixPath59x14,
    sixPath59x15,
    sixPath59x16,
    sixPath59x17,
    sixPath59x18,
    sixPath59x19,
    sixPath59x20,
    sixPath59x21,
    sixPath59x22,
    sixPath59x23,
    sixPath59x24,
    sixPath59x25,
    sixPath59x26,
    sixPath59x27,
    sixPath59x28,by simp⟩

#print axioms sixEx59_valid
end
end KiwiLean.S0047.FiniteCore
