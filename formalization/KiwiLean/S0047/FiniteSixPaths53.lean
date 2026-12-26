import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion50
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms50Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 53. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion53x0 : ([5,3,2,1]++[4,4,4]).Perm [5,4,4,4,3,2,1] ∨ ConjugateTable ([5,3,2,1]++[4,4,4]) [5,4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x0 : Both (rowsShape [5,4,4,4,3,2,1]) (six 4 4 4 4 4 3) := by
  have E := six_join (w:=[5,4,4,4,3,2,1]) sixAtom5_3_2_1x2_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion53x0
  exact E

private theorem sixMotion53x1 : ([5,4,4,4,3,2,1]++[4,4,2,1,1]).Perm [12,9,7,6,1] ∨ ConjugateTable ([5,4,4,4,3,2,1]++[4,4,2,1,1]) [12,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x1 : Both (rowsShape [12,9,7,6,1]) (six 6 6 6 6 6 5) := by
  have E := six_join (w:=[12,9,7,6,1]) sixNode53x0 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion53x1
  exact E

private theorem sixMotion53x2 : ([12,9,7,6,1]++[5,4,2,1]).Perm [12,9,7,6,5,4,2,1,1] ∨ ConjugateTable ([12,9,7,6,1]++[5,4,2,1]) [12,9,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x2 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 8 8 8 8 8 7) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion53x2
  exact E

private theorem sixMotion53x3 : ([12,9,7,6,5,4,2,1,1]++[3,2,1]).Perm (finiteSourceRows 43) ∨ ConjugateTable ([12,9,7,6,5,4,2,1,1]++[3,2,1]) (finiteSourceRows 43) :=
  by decide +kernel

private theorem sixPath53x0 : Both (rowsShape (finiteSourceRows 43)) (six 9 9 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x4 : ([4,4,3]++[4,4,4]).Perm [4,4,4,4,4,3] ∨ ConjugateTable ([4,4,3]++[4,4,4]) [4,4,4,4,4,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x3 : Both (rowsShape [4,4,4,4,4,3]) (six 5 4 4 4 3 3) := by
  have E := six_join (w:=[4,4,4,4,4,3]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion53x4
  exact E

private theorem sixMotion53x5 : ([4,4,4,4,4,3]++[5,2,2,1,1,1]).Perm [12,9,7,6,1] ∨ ConjugateTable ([4,4,4,4,4,3]++[5,2,2,1,1,1]) [12,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x4 : Both (rowsShape [12,9,7,6,1]) (six 7 6 6 6 5 5) := by
  have E := six_join (w:=[12,9,7,6,1]) sixNode53x3 sixAtom5_2_2_1_1_1x2_2_2_2_2_2 (by decide) sixMotion53x5
  exact E

private theorem sixNode53x5 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 8 8 8 7 7) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x4 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion53x2
  exact E

private theorem sixPath53x1 : Both (rowsShape (finiteSourceRows 43)) (six 10 9 9 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x6 : ([5,4,2]++[4,1,1]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,4,2]++[4,1,1]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x6 : Both (rowsShape [5,4,4,2,1,1]) (six 4 3 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion53x6
  exact E

private theorem sixMotion53x7 : ([5,4,4,2,1,1]++[4,4,4]).Perm [9,7,6,6,1] ∨ ConjugateTable ([5,4,4,2,1,1]++[4,4,4]) [9,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x7 : Both (rowsShape [9,7,6,6,1]) (six 6 5 5 5 5 3) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode53x6 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion53x7
  exact E

private theorem sixMotion53x8 : ([9,7,6,6,1]++[5,4,2,1]).Perm [9,7,6,6,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,1]++[5,4,2,1]) [9,7,6,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x8 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 8 7 7 7 7 5) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x7 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion53x8
  exact E

private theorem sixMotion53x9 : ([9,7,6,6,5,4,2,1,1]++[3,2,1]).Perm [12,9,7,6,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,5,4,2,1,1]++[3,2,1]) [12,9,7,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x9 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 8 8 8 8 6) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x2 : Both (rowsShape (finiteSourceRows 43)) (six 10 9 9 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixNode53x10 : Both (rowsShape [5,4,4,2,1,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion53x6
  exact E

private theorem sixNode53x11 : Both (rowsShape [9,7,6,6,1]) (six 6 6 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode53x10 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion53x7
  exact E

private theorem sixNode53x12 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 8 8 7 7 6 5) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x11 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion53x8
  exact E

private theorem sixNode53x13 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 9 8 8 7 6) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x3 : Both (rowsShape (finiteSourceRows 43)) (six 10 10 9 9 8 7) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x10 : ([4,3,1]++[3,2,1]).Perm [6,4,3,1] ∨ ConjugateTable ([4,3,1]++[3,2,1]) [6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x14 : Both (rowsShape [6,4,3,1]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x10
  exact E

private theorem sixMotion53x11 : ([6,4,3,1]++[4,4,2,1]).Perm [6,4,4,4,3,2,1,1] ∨ ConjugateTable ([6,4,3,1]++[4,4,2,1]) [6,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x15 : Both (rowsShape [6,4,4,4,3,2,1,1]) (six 5 5 4 4 4 3) := by
  have E := six_join (w:=[6,4,4,4,3,2,1,1]) sixNode53x14 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion53x11
  exact E

private theorem sixMotion53x12 : ([6,4,4,4,3,2,1,1]++[4,4,2,1]).Perm [12,9,7,6,1,1] ∨ ConjugateTable ([6,4,4,4,3,2,1,1]++[4,4,2,1]) [12,9,7,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x16 : Both (rowsShape [12,9,7,6,1,1]) (six 7 7 6 6 6 4) := by
  have E := six_join (w:=[12,9,7,6,1,1]) sixNode53x15 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion53x12
  exact E

private theorem sixMotion53x13 : ([12,9,7,6,1,1]++[5,4,2]).Perm [12,9,7,6,5,4,2,1,1] ∨ ConjugateTable ([12,9,7,6,1,1]++[5,4,2]) [12,9,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x17 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 9 8 8 8 5) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x16 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion53x13
  exact E

private theorem sixPath53x4 : Both (rowsShape (finiteSourceRows 43)) (six 10 10 9 9 9 6) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x14 : ([5,4,2]++[5,4,1]).Perm [6,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [6,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x18 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion53x14
  exact E

private theorem sixMotion53x15 : ([6,5,4,4,2]++[4,4,1,1]).Perm [9,7,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2]++[4,4,1,1]) [9,7,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x19 : Both (rowsShape [9,7,6,6,2,1]) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=[9,7,6,6,2,1]) sixNode53x18 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion53x15
  exact E

private theorem sixMotion53x16 : ([9,7,6,6,2,1]++[5,4,1]).Perm [9,7,6,6,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,2,1]++[5,4,1]) [9,7,6,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x20 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 8 8 8 8 5 4) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x19 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion53x16
  exact E

private theorem sixNode53x21 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 9 9 9 6 5) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x5 : Both (rowsShape (finiteSourceRows 43)) (six 10 10 10 10 7 6) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x17 : ([5,4,1,1]++[4,4]).Perm [6,4,4,4,1] ∨ ConjugateTable ([5,4,1,1]++[4,4]) [6,4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x22 : Both (rowsShape [6,4,4,4,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[6,4,4,4,1]) sixAtom5_4_1_1x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion53x17
  exact E

private theorem sixMotion53x18 : ([6,4,4,4,1]++[4,4,2,1]).Perm [9,7,6,6,1,1] ∨ ConjugateTable ([6,4,4,4,1]++[4,4,2,1]) [9,7,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x23 : Both (rowsShape [9,7,6,6,1,1]) (six 6 6 6 6 4 2) := by
  have E := six_join (w:=[9,7,6,6,1,1]) sixNode53x22 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion53x18
  exact E

private theorem sixMotion53x19 : ([9,7,6,6,1,1]++[5,4,2]).Perm [9,7,6,6,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,1,1]++[5,4,2]) [9,7,6,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x24 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 8 8 8 8 6 3) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x23 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion53x19
  exact E

private theorem sixNode53x25 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 9 9 9 7 4) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x6 : Both (rowsShape (finiteSourceRows 43)) (six 10 10 10 10 8 5) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x20 : ([5,4,2]++[4,4,1]).Perm [5,4,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[4,4,1]) [5,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x26 : Both (rowsShape [5,4,4,4,2,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion53x20
  exact E

private theorem sixMotion53x21 : ([5,4,4,4,2,1]++[5,4,1]).Perm [9,7,6,6,2] ∨ ConjugateTable ([5,4,4,4,2,1]++[5,4,1]) [9,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x27 : Both (rowsShape [9,7,6,6,2]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode53x26 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion53x21
  exact E

private theorem sixMotion53x22 : ([9,7,6,6,2]++[5,4,1,1]).Perm [9,7,6,6,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,2]++[5,4,1,1]) [9,7,6,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x28 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 8 8 8 8 7 2) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x27 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion53x22
  exact E

private theorem sixNode53x29 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 9 9 9 8 3) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x7 : Both (rowsShape (finiteSourceRows 43)) (six 10 10 10 10 9 4) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixNode53x30 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion53x14
  exact E

private theorem sixNode53x31 : Both (rowsShape [9,7,6,6,2,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,6,2,1]) sixNode53x30 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion53x15
  exact E

private theorem sixNode53x32 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x31 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion53x16
  exact E

private theorem sixNode53x33 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 9 9 9 9 9 2) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x8 : Both (rowsShape (finiteSourceRows 43)) (six 10 10 10 10 10 3) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x23 : ([5,3,2]++[4,2,1]).Perm [6,5,3,2,1] ∨ ConjugateTable ([5,3,2]++[4,2,1]) [6,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x34 : Both (rowsShape [6,5,3,2,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion53x23
  exact E

private theorem sixMotion53x24 : ([6,5,3,2,1]++[4,4,1,1]).Perm [6,5,4,4,3,2,1,1,1] ∨ ConjugateTable ([6,5,3,2,1]++[4,4,1,1]) [6,5,4,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x35 : Both (rowsShape [6,5,4,4,3,2,1,1,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[6,5,4,4,3,2,1,1,1]) sixNode53x34 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion53x24
  exact E

private theorem sixMotion53x25 : ([6,5,4,4,3,2,1,1,1]++[4,4,2]).Perm [12,9,7,6,2,1] ∨ ConjugateTable ([6,5,4,4,3,2,1,1,1]++[4,4,2]) [12,9,7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x36 : Both (rowsShape [12,9,7,6,2,1]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[12,9,7,6,2,1]) sixNode53x35 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion53x25
  exact E

private theorem sixMotion53x26 : ([12,9,7,6,2,1]++[5,4,1]).Perm [12,9,7,6,5,4,2,1,1] ∨ ConjugateTable ([12,9,7,6,2,1]++[5,4,1]) [12,9,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x37 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 10 9 9 9 5 5) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x36 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion53x26
  exact E

private theorem sixPath53x9 : Both (rowsShape (finiteSourceRows 43)) (six 11 10 10 10 6 6) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x27 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x38 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion53x27
  exact E

private theorem sixMotion53x28 : ([6,4,3]++[5,4,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,4,3]++[5,4,1]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x39 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode53x38 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion53x28
  exact E

private theorem sixMotion53x29 : ([6,5,5,4,2,1]++[5,3,2]).Perm [9,8,6,5,4,1] ∨ ConjugateTable ([6,5,5,4,2,1]++[5,3,2]) [9,8,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x40 : Both (rowsShape [9,8,6,5,4,1]) (six 7 7 6 6 6 1) := by
  have E := six_join (w:=[9,8,6,5,4,1]) sixNode53x39 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion53x29
  exact E

private theorem sixMotion53x30 : ([9,8,6,5,4,1]++[6,2,2]).Perm [9,8,6,6,5,4,2,2,1] ∨ ConjugateTable ([9,8,6,5,4,1]++[6,2,2]) [9,8,6,6,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x41 : Both (rowsShape [9,8,6,6,5,4,2,2,1]) (six 9 9 8 8 8 1) := by
  have E := six_join (w:=[9,8,6,6,5,4,2,2,1]) sixNode53x40 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion53x30
  exact E

private theorem sixMotion53x31 : ([9,8,6,6,5,4,2,2,1]++[3,1,1]).Perm [12,9,7,6,5,4,2,2,1] ∨ ConjugateTable ([9,8,6,6,5,4,2,2,1]++[3,1,1]) [12,9,7,6,5,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x42 : Both (rowsShape [12,9,7,6,5,4,2,2,1]) (six 10 10 9 9 9 1) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,2,1]) sixNode53x41 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion53x31
  exact E

private theorem sixMotion53x32 : ([12,9,7,6,5,4,2,2,1]++[3,1,1]).Perm (finiteSourceRows 43) ∨ ConjugateTable ([12,9,7,6,5,4,2,2,1]++[3,1,1]) (finiteSourceRows 43) :=
  by decide +kernel

private theorem sixPath53x10 : Both (rowsShape (finiteSourceRows 43)) (six 11 11 10 10 10 1) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x42 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion53x32
  exact E

private theorem sixMotion53x33 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x43 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion53x33
  exact E

private theorem sixMotion53x34 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x44 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode53x43 sixAtom4_4x2_2_2_2 (by decide) sixMotion53x34
  exact E

private theorem sixMotion53x35 : ([6,5,4,4,2,1]++[4,4,1]).Perm [9,7,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[4,4,1]) [9,7,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x45 : Both (rowsShape [9,7,6,6,2,1]) (six 7 7 7 7 2 1) := by
  have E := six_join (w:=[9,7,6,6,2,1]) sixNode53x44 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion53x35
  exact E

private theorem sixNode53x46 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 9 9 9 9 3 2) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x45 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion53x16
  exact E

private theorem sixNode53x47 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 10 10 10 10 4 3) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x11 : Both (rowsShape (finiteSourceRows 43)) (six 11 11 11 11 5 4) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixNode53x48 : Both (rowsShape [9,7,6,6,5,4,2,1,1]) (six 9 9 9 9 4 1) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,1,1]) sixNode53x45 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion53x16
  exact E

private theorem sixNode53x49 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 10 10 10 10 5 2) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x9
  exact E

private theorem sixPath53x12 : Both (rowsShape (finiteSourceRows 43)) (six 11 11 11 11 6 3) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x36 : ([3,3,2,1,1]++[2,2]).Perm [7,5,2] ∨ ConjugateTable ([3,3,2,1,1]++[2,2]) [7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x50 : Both (rowsShape [7,5,2]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion53x36
  exact E

private theorem sixMotion53x37 : ([7,5,2]++[4,4,2]).Perm [6,6,4,4,2,1,1] ∨ ConjugateTable ([7,5,2]++[4,4,2]) [6,6,4,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x51 : Both (rowsShape [6,6,4,4,2,1,1]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[6,6,4,4,2,1,1]) sixNode53x50 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion53x37
  exact E

private theorem sixMotion53x38 : ([6,6,4,4,2,1,1]++[4,4]).Perm [9,7,6,6,2,2] ∨ ConjugateTable ([6,6,4,4,2,1,1]++[4,4]) [9,7,6,6,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x52 : Both (rowsShape [9,7,6,6,2,2]) (six 7 7 7 7 3 1) := by
  have E := six_join (w:=[9,7,6,6,2,2]) sixNode53x51 sixAtom4_4x2_2_2_2 (by decide) sixMotion53x38
  exact E

private theorem sixMotion53x39 : ([9,7,6,6,2,2]++[5,4,1]).Perm [9,7,6,6,5,4,2,2,1] ∨ ConjugateTable ([9,7,6,6,2,2]++[5,4,1]) [9,7,6,6,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x53 : Both (rowsShape [9,7,6,6,5,4,2,2,1]) (six 9 9 9 9 5 1) := by
  have E := six_join (w:=[9,7,6,6,5,4,2,2,1]) sixNode53x52 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion53x39
  exact E

private theorem sixMotion53x40 : ([9,7,6,6,5,4,2,2,1]++[3,1,1]).Perm [12,9,7,6,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,5,4,2,2,1]++[3,1,1]) [12,9,7,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x54 : Both (rowsShape [12,9,7,6,5,4,2,1,1]) (six 10 10 10 10 6 1) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,1,1]) sixNode53x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion53x40
  exact E

private theorem sixPath53x13 : Both (rowsShape (finiteSourceRows 43)) (six 11 11 11 11 7 2) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion53x3
  exact E

private theorem sixMotion53x41 : ([3,3,2,1,1]++[3,3,2]).Perm [3,3,3,3,2,2,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[3,3,2]) [3,3,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x55 : Both (rowsShape [3,3,3,3,2,2,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2,1,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion53x41
  exact E

private theorem sixMotion53x42 : ([3,3,3,3,2,2,1,1]++[3,3,3,1]).Perm [12,9,7] ∨ ConjugateTable ([3,3,3,3,2,2,1,1]++[3,3,3,1]) [12,9,7] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode53x56 : Both (rowsShape [12,9,7]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[12,9,7]) sixNode53x55 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion53x42
  exact E

private theorem sixMotion53x43 : ([12,9,7]++[6,2,2]).Perm [12,9,7,6,2,2] ∨ ConjugateTable ([12,9,7]++[6,2,2]) [12,9,7,6,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x57 : Both (rowsShape [12,9,7,6,2,2]) (six 8 8 8 8 5 1) := by
  have E := six_join (w:=[12,9,7,6,2,2]) sixNode53x56 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion53x43
  exact E

private theorem sixMotion53x44 : ([12,9,7,6,2,2]++[5,4,1]).Perm [12,9,7,6,5,4,2,2,1] ∨ ConjugateTable ([12,9,7,6,2,2]++[5,4,1]) [12,9,7,6,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode53x58 : Both (rowsShape [12,9,7,6,5,4,2,2,1]) (six 10 10 10 10 7 1) := by
  have E := six_join (w:=[12,9,7,6,5,4,2,2,1]) sixNode53x57 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion53x44
  exact E

private theorem sixPath53x14 : Both (rowsShape (finiteSourceRows 43)) (six 11 11 11 11 8 1) := by
  have E := six_join (w:=(finiteSourceRows 43)) sixNode53x58 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion53x32
  exact E

theorem sixEx53_valid : ∀ x ∈ sixEx53, SixLabel.valid 43 x := by
  simp only [sixEx53,List.forall_mem_cons]
  exact ⟨sixPath53x0,
    sixPath53x1,
    sixPath53x2,
    sixPath53x3,
    sixPath53x4,
    sixPath53x5,
    sixPath53x6,
    sixPath53x7,
    sixPath53x8,
    sixPath53x9,
    sixPath53x10,
    sixPath53x11,
    sixPath53x12,
    sixPath53x13,
    sixPath53x14,by simp⟩

#print axioms sixEx53_valid
end
end KiwiLean.S0047.FiniteCore
