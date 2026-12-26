import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion50
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms50Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 54. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion54x0 : ([4,4,2,1,1]++[4,4,4]).Perm [4,4,4,4,4,2,1,1] ∨ ConjugateTable ([4,4,2,1,1]++[4,4,4]) [4,4,4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x0 : Both (rowsShape [4,4,4,4,4,2,1,1]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[4,4,4,4,4,2,1,1]) sixAtom4_4_2_1_1x2_2_2_2_2_2 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion54x0
  exact E

private theorem sixMotion54x1 : ([4,4,4,4,4,2,1,1]++[5,3,3,1]).Perm [12,9,8,6,1] ∨ ConjugateTable ([4,4,4,4,4,2,1,1]++[5,3,3,1]) [12,9,8,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x1 : Both (rowsShape [12,9,8,6,1]) (six 6 6 6 6 6 6) := by
  have E := six_join (w:=[12,9,8,6,1]) sixNode54x0 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion54x1
  exact E

private theorem sixMotion54x2 : ([12,9,8,6,1]++[4,4,3,1]).Perm [12,9,8,6,4,4,3,1,1] ∨ ConjugateTable ([12,9,8,6,1]++[4,4,3,1]) [12,9,8,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x2 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 8 8 8 8 8 8) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x1 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion54x2
  exact E

private theorem sixMotion54x3 : ([12,9,8,6,4,4,3,1,1]++[3,2,1]).Perm (finiteSourceRows 44) ∨ ConjugateTable ([12,9,8,6,4,4,3,1,1]++[3,2,1]) (finiteSourceRows 44) :=
  by decide +kernel

private theorem sixPath54x0 : Both (rowsShape (finiteSourceRows 44)) (six 9 9 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixNode54x3 : Both (rowsShape [4,4,4,4,4,2,1,1]) (six 5 4 4 4 4 3) := by
  have E := six_join (w:=[4,4,4,4,4,2,1,1]) sixAtom4_4_2_1_1x3_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion54x0
  exact E

private theorem sixNode54x4 : Both (rowsShape [12,9,8,6,1]) (six 7 6 6 6 6 5) := by
  have E := six_join (w:=[12,9,8,6,1]) sixNode54x3 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion54x1
  exact E

private theorem sixNode54x5 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 9 8 8 8 8 7) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x4 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion54x2
  exact E

private theorem sixPath54x1 : Both (rowsShape (finiteSourceRows 44)) (six 10 9 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x4 : ([4,3,1]++[5,4,1]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[5,4,1]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x6 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion54x4
  exact E

private theorem sixMotion54x5 : ([5,4,4,3,1,1]++[4,4,4]).Perm [9,7,7,6,1] ∨ ConjugateTable ([5,4,4,3,1,1]++[4,4,4]) [9,7,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x7 : Both (rowsShape [9,7,7,6,1]) (six 6 6 5 5 4 4) := by
  have E := six_join (w:=[9,7,7,6,1]) sixNode54x6 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion54x5
  exact E

private theorem sixMotion54x6 : ([9,7,7,6,1]++[4,4,3,1]).Perm [9,7,7,6,4,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,1]++[4,4,3,1]) [9,7,7,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x8 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 8 8 7 7 6 6) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x7 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion54x6
  exact E

private theorem sixMotion54x7 : ([9,7,7,6,4,4,3,1,1]++[3,2,1]).Perm [12,9,8,6,4,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,4,4,3,1,1]++[3,2,1]) [12,9,8,6,4,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x9 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 9 9 8 8 7 7) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x2 : Both (rowsShape (finiteSourceRows 44)) (six 10 10 9 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixNode54x10 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion54x4
  exact E

private theorem sixNode54x11 : Both (rowsShape [9,7,7,6,1]) (six 6 6 5 5 5 3) := by
  have E := six_join (w:=[9,7,7,6,1]) sixNode54x10 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion54x5
  exact E

private theorem sixNode54x12 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 8 8 7 7 7 5) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x11 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion54x6
  exact E

private theorem sixNode54x13 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 9 9 8 8 8 6) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x3 : Both (rowsShape (finiteSourceRows 44)) (six 10 10 9 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x8 : ([5,3,1,1]++[4,4]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x14 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion54x8
  exact E

private theorem sixNode54x15 : Both (rowsShape [9,7,7,6,1]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[9,7,7,6,1]) sixNode54x14 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion54x5
  exact E

private theorem sixNode54x16 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 8 8 8 8 5 5) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x15 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion54x6
  exact E

private theorem sixNode54x17 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 9 9 9 9 6 6) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x4 : Both (rowsShape (finiteSourceRows 44)) (six 10 10 10 10 7 7) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x9 : ([5,3,2]++[3,2,1]).Perm [6,5,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,2,1]) [6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x18 : Both (rowsShape [6,5,3,1,1]) (six 3 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x9
  exact E

private theorem sixMotion54x10 : ([6,5,3,1,1]++[5,4,2]).Perm [8,6,5,4,3,1] ∨ ConjugateTable ([6,5,3,1,1]++[5,4,2]) [8,6,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x19 : Both (rowsShape [8,6,5,4,3,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[8,6,5,4,3,1]) sixNode54x18 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion54x10
  exact E

private theorem sixMotion54x11 : ([8,6,5,4,3,1]++[5,4,1]).Perm [9,7,7,6,4,2,1,1] ∨ ConjugateTable ([8,6,5,4,3,1]++[5,4,1]) [9,7,7,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x20 : Both (rowsShape [9,7,7,6,4,2,1,1]) (six 7 7 7 7 5 4) := by
  have E := six_join (w:=[9,7,7,6,4,2,1,1]) sixNode54x19 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion54x11
  exact E

private theorem sixMotion54x12 : ([9,7,7,6,4,2,1,1]++[4,3,3,1]).Perm [12,9,8,6,4,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,4,2,1,1]++[4,3,3,1]) [12,9,8,6,4,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x21 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 9 9 9 9 7 5) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x20 ⟨true,sixAtom4_3_3_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion54x12
  exact E

private theorem sixPath54x5 : Both (rowsShape (finiteSourceRows 44)) (six 10 10 10 10 8 6) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x13 : ([5,4,2]++[4,4,2]).Perm [6,6,4,4,1] ∨ ConjugateTable ([5,4,2]++[4,4,2]) [6,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x22 : Both (rowsShape [6,6,4,4,1]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[6,6,4,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion54x13
  exact E

private theorem sixMotion54x14 : ([6,6,4,4,1]++[6,3,2]).Perm [6,6,6,4,4,3,2,1] ∨ ConjugateTable ([6,6,4,4,1]++[6,3,2]) [6,6,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x23 : Both (rowsShape [6,6,6,4,4,3,2,1]) (six 6 6 6 6 5 3) := by
  have E := six_join (w:=[6,6,6,4,4,3,2,1]) sixNode54x22 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion54x14
  exact E

private theorem sixMotion54x15 : ([6,6,6,4,4,3,2,1]++[6,3,1,1]).Perm [12,9,8,6,4,4] ∨ ConjugateTable ([6,6,6,4,4,3,2,1]++[6,3,1,1]) [12,9,8,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x24 : Both (rowsShape [12,9,8,6,4,4]) (six 8 8 8 8 7 4) := by
  have E := six_join (w:=[12,9,8,6,4,4]) sixNode54x23 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion54x15
  exact E

private theorem sixMotion54x16 : ([12,9,8,6,4,4]++[3,1,1]).Perm [12,9,8,6,4,4,3,1,1] ∨ ConjugateTable ([12,9,8,6,4,4]++[3,1,1]) [12,9,8,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x25 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 9 9 9 9 8 4) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x24 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion54x16
  exact E

private theorem sixPath54x6 : Both (rowsShape (finiteSourceRows 44)) (six 10 10 10 10 9 5) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixNode54x26 : Both (rowsShape [6,6,4,4,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,6,4,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion54x13
  exact E

private theorem sixNode54x27 : Both (rowsShape [6,6,6,4,4,3,2,1]) (six 6 6 6 6 6 2) := by
  have E := six_join (w:=[6,6,6,4,4,3,2,1]) sixNode54x26 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion54x14
  exact E

private theorem sixNode54x28 : Both (rowsShape [12,9,8,6,4,4]) (six 8 8 8 8 8 3) := by
  have E := six_join (w:=[12,9,8,6,4,4]) sixNode54x27 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion54x15
  exact E

private theorem sixNode54x29 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 9 9 9 9 9 3) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x28 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion54x16
  exact E

private theorem sixPath54x7 : Both (rowsShape (finiteSourceRows 44)) (six 10 10 10 10 10 4) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixNode54x30 : Both (rowsShape [4,4,4,4,4,2,1,1]) (six 6 4 4 4 3 3) := by
  have E := six_join (w:=[4,4,4,4,4,2,1,1]) sixAtom4_4_2_1_1x4_2_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion54x0
  exact E

private theorem sixNode54x31 : Both (rowsShape [12,9,8,6,1]) (six 8 6 6 6 5 5) := by
  have E := six_join (w:=[12,9,8,6,1]) sixNode54x30 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion54x1
  exact E

private theorem sixNode54x32 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 8 8 8 7 7) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x31 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion54x2
  exact E

private theorem sixPath54x8 : Both (rowsShape (finiteSourceRows 44)) (six 11 9 9 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x17 : ([5,4,3]++[4,1,1]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([5,4,3]++[4,1,1]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x33 : Both (rowsShape [5,4,4,3,1,1]) (six 5 3 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion54x17
  exact E

private theorem sixNode54x34 : Both (rowsShape [9,7,7,6,1]) (six 7 5 5 5 5 3) := by
  have E := six_join (w:=[9,7,7,6,1]) sixNode54x33 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion54x5
  exact E

private theorem sixNode54x35 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 9 7 7 7 7 5) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x34 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion54x6
  exact E

private theorem sixNode54x36 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 8 8 8 8 6) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x9 : Both (rowsShape (finiteSourceRows 44)) (six 11 9 9 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x18 : ([4,4,3]++[3,2,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,4,3]++[3,2,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x37 : Both (rowsShape [6,5,4,2]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x18
  exact E

private theorem sixMotion54x19 : ([6,5,4,2]++[5,2,1,1,1]).Perm [9,6,4,4,3,1] ∨ ConjugateTable ([6,5,4,2]++[5,2,1,1,1]) [9,6,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x38 : Both (rowsShape [9,6,4,4,3,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[9,6,4,4,3,1]) sixNode54x37 ⟨true,sixAtom5_2_1_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion54x19
  exact E

private theorem sixMotion54x20 : ([9,6,4,4,3,1]++[5,4,1]).Perm [9,7,7,6,3,2,1,1,1] ∨ ConjugateTable ([9,6,4,4,3,1]++[5,4,1]) [9,7,7,6,3,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x39 : Both (rowsShape [9,7,7,6,3,2,1,1,1]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[9,7,7,6,3,2,1,1,1]) sixNode54x38 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion54x20
  exact E

private theorem sixMotion54x21 : ([9,7,7,6,3,2,1,1,1]++[4,4,3]).Perm [12,9,8,6,4,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,3,2,1,1,1]++[4,4,3]) [12,9,8,6,4,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x40 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 9 9 9 6 5) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x39 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion54x21
  exact E

private theorem sixPath54x10 : Both (rowsShape (finiteSourceRows 44)) (six 11 10 10 10 7 6) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x22 : ([4,2,2,2,1]++[1]).Perm [6,4,1,1] ∨ ConjugateTable ([4,2,2,2,1]++[1]) [6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x41 : Both (rowsShape [6,4,1,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[6,4,1,1]) sixAtom4_2_2_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion54x22
  exact E

private theorem sixMotion54x23 : ([6,4,1,1]++[4,4]).Perm [6,4,4,4,1,1] ∨ ConjugateTable ([6,4,1,1]++[4,4]) [6,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x42 : Both (rowsShape [6,4,4,4,1,1]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[6,4,4,4,1,1]) sixNode54x41 sixAtom4_4x2_2_2_2 (by decide) sixMotion54x23
  exact E

private theorem sixMotion54x24 : ([6,4,4,4,1,1]++[4,4,3]).Perm [9,7,7,6,1,1] ∨ ConjugateTable ([6,4,4,4,1,1]++[4,4,3]) [9,7,7,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x43 : Both (rowsShape [9,7,7,6,1,1]) (six 7 6 6 6 4 2) := by
  have E := six_join (w:=[9,7,7,6,1,1]) sixNode54x42 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion54x24
  exact E

private theorem sixMotion54x25 : ([9,7,7,6,1,1]++[4,4,3]).Perm [9,7,7,6,4,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,1,1]++[4,4,3]) [9,7,7,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x44 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 9 8 8 8 6 3) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x43 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion54x25
  exact E

private theorem sixNode54x45 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 9 9 9 7 4) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x11 : Both (rowsShape (finiteSourceRows 44)) (six 11 10 10 10 8 5) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x26 : ([5,4,2]++[5,5,1]).Perm [6,5,4,4,3] ∨ ConjugateTable ([5,4,2]++[5,5,1]) [6,5,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x46 : Both (rowsShape [6,5,4,4,3]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,3]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion54x26
  exact E

private theorem sixMotion54x27 : ([6,5,4,4,3]++[5,4,1,1]).Perm [9,7,7,6,3,1] ∨ ConjugateTable ([6,5,4,4,3]++[5,4,1,1]) [9,7,7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x47 : Both (rowsShape [9,7,7,6,3,1]) (six 7 6 6 6 6 2) := by
  have E := six_join (w:=[9,7,7,6,3,1]) sixNode54x46 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion54x27
  exact E

private theorem sixMotion54x28 : ([9,7,7,6,3,1]++[4,4,1]).Perm [9,7,7,6,4,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,3,1]++[4,4,1]) [9,7,7,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x48 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 9 8 8 8 7 2) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x47 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion54x28
  exact E

private theorem sixNode54x49 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 9 9 9 8 3) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x12 : Both (rowsShape (finiteSourceRows 44)) (six 11 10 10 10 9 4) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x29 : ([5,4,2]++[5,3,2]).Perm [6,6,4,3,2] ∨ ConjugateTable ([5,4,2]++[5,3,2]) [6,6,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x50 : Both (rowsShape [6,6,4,3,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,6,4,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion54x29
  exact E

private theorem sixMotion54x30 : ([6,6,4,3,2]++[6,4,1]).Perm [6,6,6,4,4,3,2,1] ∨ ConjugateTable ([6,6,4,3,2]++[6,4,1]) [6,6,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x51 : Both (rowsShape [6,6,6,4,4,3,2,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[6,6,6,4,4,3,2,1]) sixNode54x50 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion54x30
  exact E

private theorem sixNode54x52 : Both (rowsShape [12,9,8,6,4,4]) (six 9 8 8 8 8 2) := by
  have E := six_join (w:=[12,9,8,6,4,4]) sixNode54x51 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion54x15
  exact E

private theorem sixNode54x53 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 9 9 9 9 2) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x52 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion54x16
  exact E

private theorem sixPath54x13 : Both (rowsShape (finiteSourceRows 44)) (six 11 10 10 10 10 3) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x31 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x54 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion54x31
  exact E

private theorem sixMotion54x32 : ([6,5,2,1]++[5,4,1]).Perm [7,5,4,4,3,1] ∨ ConjugateTable ([6,5,2,1]++[5,4,1]) [7,5,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x55 : Both (rowsShape [7,5,4,4,3,1]) (six 5 5 5 5 2 2) := by
  have E := six_join (w:=[7,5,4,4,3,1]) sixNode54x54 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion54x32
  exact E

private theorem sixMotion54x33 : ([7,5,4,4,3,1]++[5,4,1]).Perm [9,7,7,6,3,1,1] ∨ ConjugateTable ([7,5,4,4,3,1]++[5,4,1]) [9,7,7,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x56 : Both (rowsShape [9,7,7,6,3,1,1]) (six 7 7 7 7 3 3) := by
  have E := six_join (w:=[9,7,7,6,3,1,1]) sixNode54x55 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion54x33
  exact E

private theorem sixMotion54x34 : ([9,7,7,6,3,1,1]++[4,4]).Perm [9,7,7,6,4,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,3,1,1]++[4,4]) [9,7,7,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x57 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 9 9 9 9 3 3) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x56 sixAtom4_4x2_2_2_2 (by decide) sixMotion54x34
  exact E

private theorem sixNode54x58 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 10 10 10 4 4) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x14 : Both (rowsShape (finiteSourceRows 44)) (six 11 11 11 11 5 5) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixNode54x59 : Both (rowsShape [9,7,7,6,3,1,1]) (six 7 7 7 7 4 2) := by
  have E := six_join (w:=[9,7,7,6,3,1,1]) sixNode54x55 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion54x33
  exact E

private theorem sixNode54x60 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 9 9 9 9 4 2) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x59 sixAtom4_4x2_2_2_2 (by decide) sixMotion54x34
  exact E

private theorem sixNode54x61 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 10 10 10 5 3) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x15 : Both (rowsShape (finiteSourceRows 44)) (six 11 11 11 11 6 4) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixNode54x62 : Both (rowsShape [7,5,4,4,3,1]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[7,5,4,4,3,1]) sixNode54x54 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion54x32
  exact E

private theorem sixNode54x63 : Both (rowsShape [9,7,7,6,3,1,1]) (six 7 7 7 7 5 1) := by
  have E := six_join (w:=[9,7,7,6,3,1,1]) sixNode54x62 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion54x33
  exact E

private theorem sixNode54x64 : Both (rowsShape [9,7,7,6,4,4,3,1,1]) (six 9 9 9 9 5 1) := by
  have E := six_join (w:=[9,7,7,6,4,4,3,1,1]) sixNode54x63 sixAtom4_4x2_2_2_2 (by decide) sixMotion54x34
  exact E

private theorem sixNode54x65 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 10 10 10 6 2) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x7
  exact E

private theorem sixPath54x16 : Both (rowsShape (finiteSourceRows 44)) (six 11 11 11 11 7 3) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x35 : ([5,4,4,3,1,1]++[5,3,2]).Perm [5,5,4,4,3,3,2,1,1] ∨ ConjugateTable ([5,4,4,3,1,1]++[5,3,2]) [5,5,4,4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x66 : Both (rowsShape [5,5,4,4,3,3,2,1,1]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[5,5,4,4,3,3,2,1,1]) sixNode54x14 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion54x35
  exact E

private theorem sixMotion54x36 : ([5,5,4,4,3,3,2,1,1]++[5,4,1]).Perm [12,9,8,6,3] ∨ ConjugateTable ([5,5,4,4,3,3,2,1,1]++[5,4,1]) [12,9,8,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x67 : Both (rowsShape [12,9,8,6,3]) (six 8 8 8 8 5 1) := by
  have E := six_join (w:=[12,9,8,6,3]) sixNode54x66 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion54x36
  exact E

private theorem sixMotion54x37 : ([12,9,8,6,3]++[4,4,1,1]).Perm [12,9,8,6,4,4,3,1,1] ∨ ConjugateTable ([12,9,8,6,3]++[4,4,1,1]) [12,9,8,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x68 : Both (rowsShape [12,9,8,6,4,4,3,1,1]) (six 10 10 10 10 7 1) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,1,1]) sixNode54x67 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion54x37
  exact E

private theorem sixPath54x17 : Both (rowsShape (finiteSourceRows 44)) (six 11 11 11 11 8 2) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion54x3
  exact E

private theorem sixMotion54x38 : ([5,3,2]++[4,4,1]).Perm [6,5,4,3,1] ∨ ConjugateTable ([5,3,2]++[4,4,1]) [6,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x69 : Both (rowsShape [6,5,4,3,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,3,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion54x38
  exact E

private theorem sixMotion54x39 : ([6,5,4,3,1]++[4,3,2,1]).Perm [6,5,4,4,3,3,2,1,1] ∨ ConjugateTable ([6,5,4,3,1]++[4,3,2,1]) [6,5,4,4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x70 : Both (rowsShape [6,5,4,4,3,3,2,1,1]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[6,5,4,4,3,3,2,1,1]) sixNode54x69 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion54x39
  exact E

private theorem sixMotion54x40 : ([6,5,4,4,3,3,2,1,1]++[5,4,1]).Perm [12,9,8,6,3,1] ∨ ConjugateTable ([6,5,4,4,3,3,2,1,1]++[5,4,1]) [12,9,8,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x71 : Both (rowsShape [12,9,8,6,3,1]) (six 8 8 8 8 6 1) := by
  have E := six_join (w:=[12,9,8,6,3,1]) sixNode54x70 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion54x40
  exact E

private theorem sixMotion54x41 : ([12,9,8,6,3,1]++[4,4,2]).Perm [12,9,8,6,4,4,3,2,1] ∨ ConjugateTable ([12,9,8,6,3,1]++[4,4,2]) [12,9,8,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode54x72 : Both (rowsShape [12,9,8,6,4,4,3,2,1]) (six 10 10 10 10 8 1) := by
  have E := six_join (w:=[12,9,8,6,4,4,3,2,1]) sixNode54x71 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion54x41
  exact E

private theorem sixMotion54x42 : ([12,9,8,6,4,4,3,2,1]++[3,1,1]).Perm (finiteSourceRows 44) ∨ ConjugateTable ([12,9,8,6,4,4,3,2,1]++[3,1,1]) (finiteSourceRows 44) :=
  by decide +kernel

private theorem sixPath54x18 : Both (rowsShape (finiteSourceRows 44)) (six 11 11 11 11 9 1) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x72 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion54x42
  exact E

private theorem sixMotion54x43 : ([3,3,2,1,1]++[2,2]).Perm [7,5,2] ∨ ConjugateTable ([3,3,2,1,1]++[2,2]) [7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x73 : Both (rowsShape [7,5,2]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion54x43
  exact E

private theorem sixMotion54x44 : ([7,5,2]++[5,2,1]).Perm [6,5,3,3,3,1,1] ∨ ConjugateTable ([7,5,2]++[5,2,1]) [6,5,3,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x74 : Both (rowsShape [6,5,3,3,3,1,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,3,3,3,1,1]) sixNode54x73 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion54x44
  exact E

private theorem sixMotion54x45 : ([6,5,3,3,3,1,1]++[5,2,1]).Perm [10,7,6,3,3,1] ∨ ConjugateTable ([6,5,3,3,3,1,1]++[5,2,1]) [10,7,6,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x75 : Both (rowsShape [10,7,6,3,3,1]) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1]) sixNode54x74 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion54x45
  exact E

private theorem sixMotion54x46 : ([10,7,6,3,3,1]++[4,4]).Perm [8,7,7,5,3,3,2,1,1,1] ∨ ConjugateTable ([10,7,6,3,3,1]++[4,4]) [8,7,7,5,3,3,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x76 : Both (rowsShape [8,7,7,5,3,3,2,1,1,1]) (six 9 9 9 9 1 1) := by
  have E := six_join (w:=[8,7,7,5,3,3,2,1,1,1]) sixNode54x75 sixAtom4_4x2_2_2_2 (by decide) sixMotion54x46
  exact E

private theorem sixMotion54x47 : ([8,7,7,5,3,3,2,1,1,1]++[4,4]).Perm [12,9,8,6,4,3,3,1] ∨ ConjugateTable ([8,7,7,5,3,3,2,1,1,1]++[4,4]) [12,9,8,6,4,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode54x77 : Both (rowsShape [12,9,8,6,4,3,3,1]) (six 11 11 11 11 1 1) := by
  have E := six_join (w:=[12,9,8,6,4,3,3,1]) sixNode54x76 sixAtom4_4x2_2_2_2 (by decide) sixMotion54x47
  exact E

private theorem sixMotion54x48 : ([12,9,8,6,4,3,3,1]++[4,2,1,1]).Perm (finiteSourceRows 44) ∨ ConjugateTable ([12,9,8,6,4,3,3,1]++[4,2,1,1]) (finiteSourceRows 44) :=
  by decide +kernel

private theorem sixPath54x19 : Both (rowsShape (finiteSourceRows 44)) (six 13 13 13 13 1 1) := by
  have E := six_join (w:=(finiteSourceRows 44)) sixNode54x77 sixAtom4_2_1_1x2_2_2_2 (by decide) sixMotion54x48
  exact E

theorem sixEx54_valid : ∀ x ∈ sixEx54, SixLabel.valid 44 x := by
  simp only [sixEx54,List.forall_mem_cons]
  exact ⟨sixPath54x0,
    sixPath54x1,
    sixPath54x2,
    sixPath54x3,
    sixPath54x4,
    sixPath54x5,
    sixPath54x6,
    sixPath54x7,
    sixPath54x8,
    sixPath54x9,
    sixPath54x10,
    sixPath54x11,
    sixPath54x12,
    sixPath54x13,
    sixPath54x14,
    sixPath54x15,
    sixPath54x16,
    sixPath54x17,
    sixPath54x18,
    sixPath54x19,by simp⟩

#print axioms sixEx54_valid
end
end KiwiLean.S0047.FiniteCore
