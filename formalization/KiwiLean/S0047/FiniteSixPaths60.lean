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
import KiwiLean.S0047.FiniteSixAtoms50Middle
import KiwiLean.S0047.FiniteSixAtoms60Low
import KiwiLean.S0047.FiniteSixAtoms60Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 60. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion60x0 : ([4,3,2,1,1,1]++[4,4,4]).Perm [4,4,4,4,3,2,1,1,1] ∨ ConjugateTable ([4,3,2,1,1,1]++[4,4,4]) [4,4,4,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x0 : Both (rowsShape [4,4,4,4,3,2,1,1,1]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1,1]) sixAtom4_3_2_1_1_1x2_2_2_2_2_2 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x0
  exact E

private theorem sixMotion60x1 : ([4,4,4,4,3,2,1,1,1]++[4,4,4]).Perm [12,9,8,7] ∨ ConjugateTable ([4,4,4,4,3,2,1,1,1]++[4,4,4]) [12,9,8,7] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x1 : Both (rowsShape [12,9,8,7]) (six 6 6 6 6 6 6) := by
  have E := six_join (w:=[12,9,8,7]) sixNode60x0 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x1
  exact E

private theorem sixMotion60x2 : ([12,9,8,7]++[6,4,2]).Perm [12,9,8,7,6,4,2] ∨ ConjugateTable ([12,9,8,7]++[6,4,2]) [12,9,8,7,6,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x2 : Both (rowsShape [12,9,8,7,6,4,2]) (six 8 8 8 8 8 8) := by
  have E := six_join (w:=[12,9,8,7,6,4,2]) sixNode60x1 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion60x2
  exact E

private theorem sixMotion60x3 : ([12,9,8,7,6,4,2]++[6,3,1,1,1]).Perm (finiteSourceRows 50) ∨ ConjugateTable ([12,9,8,7,6,4,2]++[6,3,1,1,1]) (finiteSourceRows 50) :=
  by decide +kernel

private theorem sixPath60x0 : Both (rowsShape (finiteSourceRows 50)) (six 10 10 10 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x2 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x3
  exact E

private theorem sixMotion60x4 : ([4,4,3,1]++[4,4,4]).Perm [4,4,4,4,4,3,1] ∨ ConjugateTable ([4,4,3,1]++[4,4,4]) [4,4,4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x3 : Both (rowsShape [4,4,4,4,4,3,1]) (six 5 4 4 4 4 3) := by
  have E := six_join (w:=[4,4,4,4,4,3,1]) sixAtom4_4_3_1x3_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x4
  exact E

private theorem sixMotion60x5 : ([4,4,4,4,4,3,1]++[4,4,2,1,1]).Perm [12,9,8,7] ∨ ConjugateTable ([4,4,4,4,4,3,1]++[4,4,2,1,1]) [12,9,8,7] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x4 : Both (rowsShape [12,9,8,7]) (six 7 6 6 6 6 5) := by
  have E := six_join (w:=[12,9,8,7]) sixNode60x3 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x5
  exact E

private theorem sixNode60x5 : Both (rowsShape [12,9,8,7,6,4,2]) (six 9 8 8 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,4,2]) sixNode60x4 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion60x2
  exact E

private theorem sixPath60x1 : Both (rowsShape (finiteSourceRows 50)) (six 11 10 10 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x5 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x3
  exact E

private theorem sixMotion60x6 : ([4,3,1]++[4,4,4]).Perm [6,5,5,4] ∨ ConjugateTable ([4,3,1]++[4,4,4]) [6,5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x6 : Both (rowsShape [6,5,5,4]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,4]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x6
  exact E

private theorem sixMotion60x7 : ([6,5,5,4]++[5,5,2]).Perm [7,7,6,6,5,1] ∨ ConjugateTable ([6,5,5,4]++[5,5,2]) [7,7,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x7 : Both (rowsShape [7,7,6,6,5,1]) (six 6 6 5 5 5 5) := by
  have E := six_join (w:=[7,7,6,6,5,1]) sixNode60x6 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x7
  exact E

private theorem sixMotion60x8 : ([7,7,6,6,5,1]++[5,4,1]).Perm [9,7,7,7,6,4,2] ∨ ConjugateTable ([7,7,6,6,5,1]++[5,4,1]) [9,7,7,7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x8 : Both (rowsShape [9,7,7,7,6,4,2]) (six 8 8 7 7 6 6) := by
  have E := six_join (w:=[9,7,7,7,6,4,2]) sixNode60x7 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x8
  exact E

private theorem sixMotion60x9 : ([9,7,7,7,6,4,2]++[6,3,1,1,1]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,6,4,2]++[6,3,1,1,1]) [12,9,8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x9 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 10 10 9 9 8 8) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x8 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x9
  exact E

private theorem sixMotion60x10 : ([12,9,8,7,6,6,4,1,1]++[3,2,1]).Perm (finiteSourceRows 50) ∨ ConjugateTable ([12,9,8,7,6,6,4,1,1]++[3,2,1]) (finiteSourceRows 50) :=
  by decide +kernel

private theorem sixPath60x2 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x10 : Both (rowsShape [9,7,7,7,6,4,2]) (six 8 8 7 7 7 5) := by
  have E := six_join (w:=[9,7,7,7,6,4,2]) sixNode60x7 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x8
  exact E

private theorem sixNode60x11 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 10 10 9 9 9 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x10 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x9
  exact E

private theorem sixPath60x3 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x12 : Both (rowsShape [4,4,4,4,4,3,1]) (six 5 5 5 3 3 3) := by
  have E := six_join (w:=[4,4,4,4,4,3,1]) sixAtom4_4_3_1x3_3_3_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x4
  exact E

private theorem sixNode60x13 : Both (rowsShape [12,9,8,7]) (six 7 7 7 5 5 5) := by
  have E := six_join (w:=[12,9,8,7]) sixNode60x12 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x5
  exact E

private theorem sixNode60x14 : Both (rowsShape [12,9,8,7,6,4,2]) (six 9 9 9 7 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,4,2]) sixNode60x13 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion60x2
  exact E

private theorem sixPath60x4 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 11 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x14 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x3
  exact E

private theorem sixMotion60x11 : ([5,4,2]++[4,3]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,4,2]++[4,3]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x15 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion60x11
  exact E

private theorem sixMotion60x12 : ([5,5,4,3,1]++[5,5,1,1]).Perm [5,5,5,5,4,3,1,1,1] ∨ ConjugateTable ([5,5,4,3,1]++[5,5,1,1]) [5,5,5,5,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x16 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 6 6 6 5 4 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x15 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x12
  exact E

private theorem sixMotion60x13 : ([5,5,5,5,4,3,1,1,1]++[5,5,2]).Perm [12,9,8,7,6] ∨ ConjugateTable ([5,5,5,5,4,3,1,1,1]++[5,5,2]) [12,9,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x17 : Both (rowsShape [12,9,8,7,6]) (six 8 8 8 7 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x16 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixMotion60x14 : ([12,9,8,7,6]++[6,4,1,1]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([12,9,8,7,6]++[6,4,1,1]) [12,9,8,7,6,6,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x18 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 10 10 10 9 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x17 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x5 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 11 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x15 : ([4,3,2]++[4,4,4]).Perm [6,6,5,4] ∨ ConjugateTable ([4,3,2]++[4,4,4]) [6,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x19 : Both (rowsShape [6,6,5,4]) (six 4 4 4 3 3 3) := by
  have E := six_join (w:=[6,6,5,4]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x15
  exact E

private theorem sixMotion60x16 : ([6,6,5,4]++[5,5,2]).Perm [7,7,6,6,5,2] ∨ ConjugateTable ([6,6,5,4]++[5,5,2]) [7,7,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x20 : Both (rowsShape [7,7,6,6,5,2]) (six 6 6 6 5 5 5) := by
  have E := six_join (w:=[7,7,6,6,5,2]) sixNode60x19 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x16
  exact E

private theorem sixMotion60x17 : ([7,7,6,6,5,2]++[5,4,1]).Perm [7,7,6,6,5,5,4,2,1] ∨ ConjugateTable ([7,7,6,6,5,2]++[5,4,1]) [7,7,6,6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x21 : Both (rowsShape [7,7,6,6,5,5,4,2,1]) (six 8 8 8 7 7 5) := by
  have E := six_join (w:=[7,7,6,6,5,5,4,2,1]) sixNode60x20 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x17
  exact E

private theorem sixMotion60x18 : ([7,7,6,6,5,5,4,2,1]++[3,1,1]).Perm [12,9,8,7,6,4,2] ∨ ConjugateTable ([7,7,6,6,5,5,4,2,1]++[3,1,1]) [12,9,8,7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x22 : Both (rowsShape [12,9,8,7,6,4,2]) (six 9 9 9 8 8 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2]) sixNode60x21 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x18
  exact E

private theorem sixPath60x6 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 11 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x22 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x3
  exact E

private theorem sixMotion60x19 : ([5,3,2]++[4,4]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x23 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x19
  exact E

private theorem sixNode60x24 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x23 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x12
  exact E

private theorem sixNode60x25 : Both (rowsShape [12,9,8,7,6]) (six 8 8 8 8 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x24 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x26 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 10 10 10 10 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x25 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x7 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 11 11 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x20 : ([5,4,1,1]++[4,4]).Perm [5,4,4,4,1,1] ∨ ConjugateTable ([5,4,1,1]++[4,4]) [5,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x27 : Both (rowsShape [5,4,4,4,1,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[5,4,4,4,1,1]) sixAtom5_4_1_1x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x20
  exact E

private theorem sixMotion60x21 : ([5,4,4,4,1,1]++[4,4,4]).Perm [9,7,7,7,1] ∨ ConjugateTable ([5,4,4,4,1,1]++[4,4,4]) [9,7,7,7,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x28 : Both (rowsShape [9,7,7,7,1]) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=[9,7,7,7,1]) sixNode60x27 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x21
  exact E

private theorem sixMotion60x22 : ([9,7,7,7,1]++[6,3,2]).Perm [9,7,7,7,6,3,2,1] ∨ ConjugateTable ([9,7,7,7,1]++[6,3,2]) [9,7,7,7,6,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x29 : Both (rowsShape [9,7,7,7,6,3,2,1]) (six 8 8 8 8 6 4) := by
  have E := six_join (w:=[9,7,7,7,6,3,2,1]) sixNode60x28 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x22
  exact E

private theorem sixMotion60x23 : ([9,7,7,7,6,3,2,1]++[6,4,1,1]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,6,3,2,1]++[6,4,1,1]) [12,9,8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x30 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 10 10 10 10 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x29 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x23
  exact E

private theorem sixPath60x8 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 11 11 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x24 : ([5,4,2]++[4,4,1]).Perm [5,4,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[4,4,1]) [5,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x31 : Both (rowsShape [5,4,4,4,2,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion60x24
  exact E

private theorem sixMotion60x25 : ([5,4,4,4,2,1]++[3,1,1]).Perm [9,6,5,4,1] ∨ ConjugateTable ([5,4,4,4,2,1]++[3,1,1]) [9,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x32 : Both (rowsShape [9,6,5,4,1]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[9,6,5,4,1]) sixNode60x31 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x25
  exact E

private theorem sixMotion60x26 : ([9,6,5,4,1]++[6,3,2]).Perm [8,7,6,5,4,3,1,1,1] ∨ ConjugateTable ([9,6,5,4,1]++[6,3,2]) [8,7,6,5,4,3,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x33 : Both (rowsShape [8,7,6,5,4,3,1,1,1]) (six 7 7 7 7 6 2) := by
  have E := six_join (w:=[8,7,6,5,4,3,1,1,1]) sixNode60x32 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x26
  exact E

private theorem sixMotion60x27 : ([8,7,6,5,4,3,1,1,1]++[5,5,2]).Perm [12,9,8,7,6,3,2,1] ∨ ConjugateTable ([8,7,6,5,4,3,1,1,1]++[5,5,2]) [12,9,8,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x34 : Both (rowsShape [12,9,8,7,6,3,2,1]) (six 9 9 9 9 8 4) := by
  have E := six_join (w:=[12,9,8,7,6,3,2,1]) sixNode60x33 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x27
  exact E

private theorem sixMotion60x28 : ([12,9,8,7,6,3,2,1]++[6,4,1,1]).Perm (finiteSourceRows 50) ∨ ConjugateTable ([12,9,8,7,6,3,2,1]++[6,4,1,1]) (finiteSourceRows 50) :=
  by decide +kernel

private theorem sixPath60x9 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 11 11 10 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x34 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x28
  exact E

private theorem sixMotion60x29 : ([5,4,2]++[3,1,1]).Perm [6,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,1,1]) [6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x35 : Both (rowsShape [6,4,3,2,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[6,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x29
  exact E

private theorem sixMotion60x30 : ([6,4,3,2,1]++[4,3,3]).Perm [8,7,6,3,1,1] ∨ ConjugateTable ([6,4,3,2,1]++[4,3,3]) [8,7,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x36 : Both (rowsShape [8,7,6,3,1,1]) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=[8,7,6,3,1,1]) sixNode60x35 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion60x30
  exact E

private theorem sixMotion60x31 : ([8,7,6,3,1,1]++[5,4,1]).Perm [8,7,6,5,4,3,1,1,1] ∨ ConjugateTable ([8,7,6,3,1,1]++[5,4,1]) [8,7,6,5,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x37 : Both (rowsShape [8,7,6,5,4,3,1,1,1]) (six 7 7 7 7 7 1) := by
  have E := six_join (w:=[8,7,6,5,4,3,1,1,1]) sixNode60x36 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x31
  exact E

private theorem sixNode60x38 : Both (rowsShape [12,9,8,7,6,3,2,1]) (six 9 9 9 9 9 3) := by
  have E := six_join (w:=[12,9,8,7,6,3,2,1]) sixNode60x37 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x27
  exact E

private theorem sixPath60x10 : Both (rowsShape (finiteSourceRows 50)) (six 11 11 11 11 11 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x38 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x28
  exact E

private theorem sixNode60x39 : Both (rowsShape [4,4,4,4,4,3,1]) (six 6 4 4 4 3 3) := by
  have E := six_join (w:=[4,4,4,4,4,3,1]) sixAtom4_4_3_1x4_2_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x4
  exact E

private theorem sixNode60x40 : Both (rowsShape [12,9,8,7]) (six 8 6 6 6 5 5) := by
  have E := six_join (w:=[12,9,8,7]) sixNode60x39 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x5
  exact E

private theorem sixNode60x41 : Both (rowsShape [12,9,8,7,6,4,2]) (six 10 8 8 8 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,4,2]) sixNode60x40 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion60x2
  exact E

private theorem sixPath60x11 : Both (rowsShape (finiteSourceRows 50)) (six 12 10 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x41 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x3
  exact E

private theorem sixMotion60x32 : ([4,4,2,1,1]++[1]).Perm [4,4,2,1,1,1] ∨ ConjugateTable ([4,4,2,1,1]++[1]) [4,4,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x42 : Both (rowsShape [4,4,2,1,1,1]) (six 4 2 2 2 2 1) := by
  have E := six_join (w:=[4,4,2,1,1,1]) sixAtom4_4_2_1_1x3_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion60x32
  exact E

private theorem sixMotion60x33 : ([4,4,2,1,1,1]++[4,4,3]).Perm [4,4,4,4,3,2,1,1,1] ∨ ConjugateTable ([4,4,2,1,1,1]++[4,4,3]) [4,4,4,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x43 : Both (rowsShape [4,4,4,4,3,2,1,1,1]) (six 6 4 4 4 4 2) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1,1]) sixNode60x42 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion60x33
  exact E

private theorem sixNode60x44 : Both (rowsShape [12,9,8,7]) (six 8 6 6 6 6 4) := by
  have E := six_join (w:=[12,9,8,7]) sixNode60x43 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x1
  exact E

private theorem sixNode60x45 : Both (rowsShape [12,9,8,7,6,4,2]) (six 10 8 8 8 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,4,2]) sixNode60x44 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion60x2
  exact E

private theorem sixPath60x12 : Both (rowsShape (finiteSourceRows 50)) (six 12 10 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x45 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x3
  exact E

private theorem sixNode60x46 : Both (rowsShape [9,7,7,7,6,4,2]) (six 9 8 7 6 6 6) := by
  have E := six_join (w:=[9,7,7,7,6,4,2]) sixNode60x7 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion60x8
  exact E

private theorem sixNode60x47 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 9 8 8 8) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x46 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x9
  exact E

private theorem sixPath60x13 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x48 : Both (rowsShape [5,5,4,3,1]) (six 5 4 3 3 2 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3x3_2_1_1 (by decide) sixMotion60x11
  exact E

private theorem sixNode60x49 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 7 6 5 5 4 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x48 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x12
  exact E

private theorem sixNode60x50 : Both (rowsShape [12,9,8,7,6]) (six 9 8 7 7 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x49 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x51 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 9 9 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x50 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x14 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 10 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x34 : ([4,3,1]++[4,4,3]).Perm [6,5,5,3] ∨ ConjugateTable ([4,3,1]++[4,4,3]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x52 : Both (rowsShape [6,5,5,3]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion60x34
  exact E

private theorem sixMotion60x35 : ([6,5,5,3]++[4,4,4]).Perm [7,7,7,6,3,1] ∨ ConjugateTable ([6,5,5,3]++[4,4,4]) [7,7,7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x53 : Both (rowsShape [7,7,7,6,3,1]) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=[7,7,7,6,3,1]) sixNode60x52 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x35
  exact E

private theorem sixMotion60x36 : ([7,7,7,6,3,1]++[5,5,1]).Perm [9,7,7,6,6,4,3] ∨ ConjugateTable ([7,7,7,6,3,1]++[5,5,1]) [9,7,7,6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x54 : Both (rowsShape [9,7,7,6,6,4,3]) (six 9 8 7 7 7 4) := by
  have E := six_join (w:=[9,7,7,6,6,4,3]) sixNode60x53 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x36
  exact E

private theorem sixMotion60x37 : ([9,7,7,6,6,4,3]++[7,2,1,1,1]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,6,6,4,3]++[7,2,1,1,1]) [12,9,8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x55 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 9 9 9 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x54 sixAtom7_2_1_1_1x2_2_2_2_2_2 (by decide) sixMotion60x37
  exact E

private theorem sixPath60x15 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 10 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x38 : ([6,3,3]++[3,3]).Perm [5,5,5,1,1,1] ∨ ConjugateTable ([6,3,3]++[3,3]) [5,5,5,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x56 : Both (rowsShape [5,5,5,1,1,1]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[5,5,5,1,1,1]) sixAtom6_3_3x3_2_2_2_2_1 sixAtom3_3x2_2_2 (by decide) sixMotion60x38
  exact E

private theorem sixMotion60x39 : ([5,5,5,1,1,1]++[5,5,2]).Perm [5,5,5,5,5,2,1,1,1] ∨ ConjugateTable ([5,5,5,1,1,1]++[5,5,2]) [5,5,5,5,5,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x57 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 7 6 6 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x56 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x39
  exact E

private theorem sixMotion60x40 : ([5,5,5,5,5,2,1,1,1]++[5,4,3]).Perm [12,9,8,7,6] ∨ ConjugateTable ([5,5,5,5,5,2,1,1,1]++[5,4,3]) [12,9,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x58 : Both (rowsShape [12,9,8,7,6]) (six 9 8 8 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x57 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x59 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 10 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x58 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x16 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x41 : ([4,3,3]++[4,4]).Perm [5,5,5,3] ∨ ConjugateTable ([4,3,3]++[4,4]) [5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x60 : Both (rowsShape [5,5,5,3]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x41
  exact E

private theorem sixMotion60x42 : ([5,5,5,3]++[5,5,1,1]).Perm [5,5,5,5,5,3,1,1] ∨ ConjugateTable ([5,5,5,3]++[5,5,1,1]) [5,5,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x61 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 7 6 6 5 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x60 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixMotion60x43 : ([5,5,5,5,5,3,1,1]++[5,4,2,1]).Perm [12,9,8,7,6] ∨ ConjugateTable ([5,5,5,5,5,3,1,1]++[5,4,2,1]) [12,9,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x62 : Both (rowsShape [12,9,8,7,6]) (six 9 8 8 7 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x61 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x63 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 10 9 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x62 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x17 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x44 : ([5,4,3]++[4,3]).Perm [5,5,5,3,1] ∨ ConjugateTable ([5,4,3]++[4,3]) [5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x64 : Both (rowsShape [5,5,5,3,1]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[5,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion60x44
  exact E

private theorem sixMotion60x45 : ([5,5,5,3,1]++[5,4,1,1]).Perm [5,5,5,5,4,3,1,1,1] ∨ ConjugateTable ([5,5,5,3,1]++[5,4,1,1]) [5,5,5,5,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x65 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 7 6 6 5 4 2) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x64 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x45
  exact E

private theorem sixNode60x66 : Both (rowsShape [12,9,8,7,6]) (six 9 8 8 7 6 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x65 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x67 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 10 9 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x66 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x18 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x46 : ([4,3,3]++[5,4,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([4,3,3]++[5,4,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x68 : Both (rowsShape [6,5,5,3,1]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x46
  exact E

private theorem sixMotion60x47 : ([6,5,5,3,1]++[5,5,2]).Perm [8,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,3,1]++[5,5,2]) [8,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x69 : Both (rowsShape [8,7,6,5,5,1]) (six 7 6 6 5 5 3) := by
  have E := six_join (w:=[8,7,6,5,5,1]) sixNode60x68 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x47
  exact E

private theorem sixMotion60x48 : ([8,7,6,5,5,1]++[5,4,1]).Perm [9,7,7,7,6,3,2,1] ∨ ConjugateTable ([8,7,6,5,5,1]++[5,4,1]) [9,7,7,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x70 : Both (rowsShape [9,7,7,7,6,3,2,1]) (six 9 8 8 7 7 3) := by
  have E := six_join (w:=[9,7,7,7,6,3,2,1]) sixNode60x69 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x48
  exact E

private theorem sixNode60x71 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 10 9 9 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x70 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x23
  exact E

private theorem sixPath60x19 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x49 : ([6,4,1,1]++[4,4,4]).Perm [7,5,5,5,1,1] ∨ ConjugateTable ([6,4,1,1]++[4,4,4]) [7,5,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x72 : Both (rowsShape [7,5,5,5,1,1]) (six 5 4 4 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,1,1]) sixAtom6_4_1_1x3_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x49
  exact E

private theorem sixMotion60x50 : ([7,5,5,5,1,1]++[4,4,4]).Perm [9,7,7,7,4,1,1] ∨ ConjugateTable ([7,5,5,5,1,1]++[4,4,4]) [9,7,7,7,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x73 : Both (rowsShape [9,7,7,7,4,1,1]) (six 7 6 6 6 6 5) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x72 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x50
  exact E

private theorem sixMotion60x51 : ([9,7,7,7,4,1,1]++[6,6]).Perm [9,7,7,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,4,1,1]++[6,6]) [9,7,7,7,6,6,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x74 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 10 9 9 9 6 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x73 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixMotion60x52 : ([9,7,7,7,6,6,4,1,1]++[3,2,1]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,6,6,4,1,1]++[3,2,1]) [12,9,8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x75 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 10 10 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x20 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 11 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x53 : ([6,3,3]++[4,4]).Perm [5,5,5,3,1,1] ∨ ConjugateTable ([6,3,3]++[4,4]) [5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x76 : Both (rowsShape [5,5,5,3,1,1]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[5,5,5,3,1,1]) sixAtom6_3_3x3_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x53
  exact E

private theorem sixMotion60x54 : ([5,5,5,3,1,1]++[5,4,1]).Perm [5,5,5,5,4,3,1,1,1] ∨ ConjugateTable ([5,5,5,3,1,1]++[5,4,1]) [5,5,5,5,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x77 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 7 6 6 6 4 1) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x76 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x54
  exact E

private theorem sixNode60x78 : Both (rowsShape [12,9,8,7,6]) (six 9 8 8 8 6 3) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x77 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x79 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 10 10 10 8 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x78 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x21 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 11 9 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x55 : ([5,4,2]++[4,4,3]).Perm [6,6,5,4,1] ∨ ConjugateTable ([5,4,2]++[4,4,3]) [6,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x80 : Both (rowsShape [6,6,5,4,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion60x55
  exact E

private theorem sixMotion60x56 : ([6,6,5,4,1]++[5,4,2]).Perm [8,7,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,1]++[5,4,2]) [8,7,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x81 : Both (rowsShape [8,7,6,6,4,2]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,2]) sixNode60x80 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x56
  exact E

private theorem sixMotion60x57 : ([8,7,6,6,4,2]++[5,5,1]).Perm [9,8,7,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,2]++[5,5,1]) [9,8,7,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x82 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 9 8 8 8 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode60x81 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion60x57
  exact E

private theorem sixMotion60x58 : ([9,8,7,7,6,4,2,1]++[6,3,1,1]).Perm [12,9,8,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,4,2,1]++[6,3,1,1]) [12,9,8,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x83 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 11 10 10 10 9 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x82 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x58
  exact E

private theorem sixMotion60x59 : ([12,9,8,7,6,6,4,2,1]++[3,1,1]).Perm (finiteSourceRows 50) ∨ ConjugateTable ([12,9,8,7,6,6,4,2,1]++[3,1,1]) (finiteSourceRows 50) :=
  by decide +kernel

private theorem sixPath60x22 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 11 10 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x83 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixNode60x84 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 9 8 8 8 8 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode60x81 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x57
  exact E

private theorem sixNode60x85 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 11 10 10 10 10 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x84 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x58
  exact E

private theorem sixPath60x23 : Both (rowsShape (finiteSourceRows 50)) (six 12 11 11 11 11 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x85 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixNode60x86 : Both (rowsShape [9,7,7,7,6,4,2]) (six 9 9 6 6 6 6) := by
  have E := six_join (w:=[9,7,7,7,6,4,2]) sixNode60x7 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion60x8
  exact E

private theorem sixNode60x87 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 8 8 8 8) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x86 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x9
  exact E

private theorem sixPath60x24 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x88 : Both (rowsShape [5,5,4,3,1]) (six 5 5 3 2 2 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3x3_3_1 (by decide) sixMotion60x11
  exact E

private theorem sixNode60x89 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 7 7 5 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x88 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x12
  exact E

private theorem sixNode60x90 : Both (rowsShape [12,9,8,7,6]) (six 9 9 7 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x89 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x91 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 9 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x90 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x25 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 10 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x91 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x92 : Both (rowsShape [5,5,5,3]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x41
  exact E

private theorem sixNode60x93 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 7 7 5 5 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x92 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x94 : Both (rowsShape [12,9,8,7,6]) (six 9 9 7 7 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x93 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x95 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 9 9 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x94 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x26 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 10 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x60 : ([4,4,4]++[3,2,1]).Perm [6,5,4,3] ∨ ConjugateTable ([4,4,4]++[3,2,1]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x96 : Both (rowsShape [6,5,4,3]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x60
  exact E

private theorem sixMotion60x61 : ([6,5,4,3]++[5,4,3]).Perm [7,7,7,5,3,1] ∨ ConjugateTable ([6,5,4,3]++[5,4,3]) [7,7,7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x97 : Both (rowsShape [7,7,7,5,3,1]) (six 6 6 5 5 4 4) := by
  have E := six_join (w:=[7,7,7,5,3,1]) sixNode60x96 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x61
  exact E

private theorem sixMotion60x62 : ([7,7,7,5,3,1]++[6,5,1]).Perm [9,7,7,6,6,4,3] ∨ ConjugateTable ([7,7,7,5,3,1]++[6,5,1]) [9,7,7,6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x98 : Both (rowsShape [9,7,7,6,6,4,3]) (six 9 9 7 7 6 4) := by
  have E := six_join (w:=[9,7,7,6,6,4,3]) sixNode60x97 sixAtom6_5_1x3_3_2_2_2 (by decide) sixMotion60x62
  exact E

private theorem sixNode60x99 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 9 9 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x98 sixAtom7_2_1_1_1x2_2_2_2_2_2 (by decide) sixMotion60x37
  exact E

private theorem sixPath60x27 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 10 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x63 : ([4,3,1]++[4,4,2]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,1]++[4,4,2]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x100 : Both (rowsShape [6,5,4,3]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion60x63
  exact E

private theorem sixNode60x101 : Both (rowsShape [7,7,7,5,3,1]) (six 6 6 5 5 5 3) := by
  have E := six_join (w:=[7,7,7,5,3,1]) sixNode60x100 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x61
  exact E

private theorem sixNode60x102 : Both (rowsShape [9,7,7,6,6,4,3]) (six 9 9 7 7 7 3) := by
  have E := six_join (w:=[9,7,7,6,6,4,3]) sixNode60x101 sixAtom6_5_1x3_3_2_2_2 (by decide) sixMotion60x62
  exact E

private theorem sixNode60x103 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 9 9 9 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x102 sixAtom7_2_1_1_1x2_2_2_2_2_2 (by decide) sixMotion60x37
  exact E

private theorem sixPath60x28 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 10 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x64 : ([4,4,3]++[4,3]).Perm [5,5,5,3] ∨ ConjugateTable ([4,4,3]++[4,3]) [5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x104 : Both (rowsShape [5,5,5,3]) (six 5 5 4 2 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion60x64
  exact E

private theorem sixNode60x105 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 7 7 6 4 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x104 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x106 : Both (rowsShape [12,9,8,7,6]) (six 9 9 8 6 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x105 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x107 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 10 8 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x106 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x29 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x108 : Both (rowsShape [9,7,7,6,6,4,3]) (six 9 9 8 6 6 4) := by
  have E := six_join (w:=[9,7,7,6,6,4,3]) sixNode60x101 sixAtom6_5_1x3_3_3_1_1_1 (by decide) sixMotion60x62
  exact E

private theorem sixNode60x109 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 10 8 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x108 sixAtom7_2_1_1_1x2_2_2_2_2_2 (by decide) sixMotion60x37
  exact E

private theorem sixPath60x30 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x65 : ([3,3,2]++[3,3,3,1,1]).Perm [8,6,5] ∨ ConjugateTable ([3,3,2]++[3,3,3,1,1]) [8,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x110 : Both (rowsShape [8,6,5]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[8,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion60x65
  exact E

private theorem sixMotion60x66 : ([8,6,5]++[6,5]).Perm [5,5,5,5,5,3,1,1] ∨ ConjugateTable ([8,6,5]++[6,5]) [5,5,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x111 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 7 7 6 5 3 2) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x110 sixAtom6_5x3_3_3_2 (by decide) sixMotion60x66
  exact E

private theorem sixNode60x112 : Both (rowsShape [12,9,8,7,6]) (six 9 9 8 7 5 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x111 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x113 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 10 9 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x112 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x31 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 10 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x67 : ([4,3,1]++[4,4,1]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[4,4,1]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x114 : Both (rowsShape [4,4,4,3,1,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x67
  exact E

private theorem sixMotion60x68 : ([4,4,4,3,1,1]++[5,4,1]).Perm [9,6,6,5,1] ∨ ConjugateTable ([4,4,4,3,1,1]++[5,4,1]) [9,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x115 : Both (rowsShape [9,6,6,5,1]) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=[9,6,6,5,1]) sixNode60x114 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x68
  exact E

private theorem sixMotion60x69 : ([9,6,6,5,1]++[5,4,2]).Perm [8,7,6,6,5,3,1,1,1] ∨ ConjugateTable ([9,6,6,5,1]++[5,4,2]) [8,7,6,6,5,3,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x116 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 8 8 7 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x115 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x69
  exact E

private theorem sixMotion60x70 : ([8,7,6,6,5,3,1,1,1]++[5,4,2]).Perm [12,9,8,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,5,3,1,1,1]++[5,4,2]) [12,9,8,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x117 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 9 8 7 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x116 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixMotion60x71 : ([12,9,8,7,6,4,2,1]++[6,3,1,1]).Perm (finiteSourceRows 50) ∨ ConjugateTable ([12,9,8,7,6,4,2,1]++[6,3,1,1]) (finiteSourceRows 50) :=
  by decide +kernel

private theorem sixPath60x32 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 10 9 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x117 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x118 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 9 9 8 7 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode60x81 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x57
  exact E

private theorem sixNode60x119 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 11 11 10 9 9 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x118 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x58
  exact E

private theorem sixPath60x33 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x119 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixNode60x120 : Both (rowsShape [7,5,5,5,1,1]) (six 5 5 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1]) sixAtom6_4_1_1x3_3_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x49
  exact E

private theorem sixNode60x121 : Both (rowsShape [9,7,7,7,4,1,1]) (six 7 7 6 6 5 5) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x120 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x50
  exact E

private theorem sixNode60x122 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 10 10 9 9 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x121 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x123 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 10 10 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x34 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 11 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x72 : ([4,3,1]++[5,4,1]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[5,4,1]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x124 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x72
  exact E

private theorem sixMotion60x73 : ([5,4,4,3,1,1]++[5,4,1]).Perm [9,6,6,5,2] ∨ ConjugateTable ([5,4,4,3,1,1]++[5,4,1]) [9,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x125 : Both (rowsShape [9,6,6,5,2]) (six 6 6 5 5 3 3) := by
  have E := six_join (w:=[9,6,6,5,2]) sixNode60x124 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x73
  exact E

private theorem sixMotion60x74 : ([9,6,6,5,2]++[5,4,1]).Perm [8,7,6,6,5,3,1,1,1] ∨ ConjugateTable ([9,6,6,5,2]++[5,4,1]) [8,7,6,6,5,3,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x126 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 8 8 7 7 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x125 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x74
  exact E

private theorem sixNode60x127 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 9 9 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x126 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x35 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 11 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x127 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x75 : ([4,3,1]++[4,4]).Perm [4,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[4,4]) [4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x128 : Both (rowsShape [4,4,4,3,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x75
  exact E

private theorem sixMotion60x76 : ([4,4,4,3,1]++[5,4,2]).Perm [8,7,6,5,1] ∨ ConjugateTable ([4,4,4,3,1]++[5,4,2]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x129 : Both (rowsShape [8,7,6,5,1]) (six 6 6 5 5 3 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode60x128 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x76
  exact E

private theorem sixMotion60x77 : ([8,7,6,5,1]++[6,3,1,1]).Perm [8,7,6,6,5,3,1,1,1] ∨ ConjugateTable ([8,7,6,5,1]++[6,3,1,1]) [8,7,6,6,5,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x130 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 8 8 7 7 5 3) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x129 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x77
  exact E

private theorem sixNode60x131 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 9 9 7 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x130 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x36 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 11 9 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x131 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x132 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 9 9 8 8 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode60x81 sixAtom5_5_1x3_3_2_2_1 (by decide) sixMotion60x57
  exact E

private theorem sixNode60x133 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 11 11 10 10 9 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x132 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x58
  exact E

private theorem sixPath60x37 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 11 10 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x133 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixNode60x134 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x72
  exact E

private theorem sixNode60x135 : Both (rowsShape [9,6,6,5,2]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[9,6,6,5,2]) sixNode60x134 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x73
  exact E

private theorem sixNode60x136 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 8 8 7 7 7 1) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x135 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x74
  exact E

private theorem sixNode60x137 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 9 9 9 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x136 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x38 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 11 11 11 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x137 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x138 : Both (rowsShape [5,5,5,1,1,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[5,5,5,1,1,1]) sixAtom6_3_3x3_3_3_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion60x38
  exact E

private theorem sixNode60x139 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 7 7 7 3 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x138 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x39
  exact E

private theorem sixNode60x140 : Both (rowsShape [12,9,8,7,6]) (six 9 9 9 5 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x139 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x141 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 11 7 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x140 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x39 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x78 : ([3,3,2,1]++[3,3,3,1,1]).Perm [9,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3,1,1]) [9,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x142 : Both (rowsShape [9,6,5]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[9,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion60x78
  exact E

private theorem sixMotion60x79 : ([9,6,5]++[5,5]).Perm [5,5,5,5,5,2,1,1,1] ∨ ConjugateTable ([9,6,5]++[5,5]) [5,5,5,5,5,2,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x143 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 7 7 7 4 3 2) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x142 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x79
  exact E

private theorem sixNode60x144 : Both (rowsShape [12,9,8,7,6]) (six 9 9 9 6 5 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x143 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x145 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 11 8 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x144 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x40 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 9 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x146 : Both (rowsShape [5,4,4,4,2,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x24
  exact E

private theorem sixMotion60x80 : ([5,4,4,4,2,1]++[4,4,1]).Perm [9,7,6,6,1] ∨ ConjugateTable ([5,4,4,4,2,1]++[4,4,1]) [9,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x147 : Both (rowsShape [9,7,6,6,1]) (six 6 6 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode60x146 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x80
  exact E

private theorem sixMotion60x81 : ([9,7,6,6,1]++[5,4,2]).Perm [8,7,6,6,5,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,1]++[5,4,2]) [8,7,6,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x148 : Both (rowsShape [8,7,6,6,5,4,2,1,1]) (six 8 8 8 6 6 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1,1]) sixNode60x147 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x81
  exact E

private theorem sixMotion60x82 : ([8,7,6,6,5,4,2,1,1]++[5,3,1]).Perm [12,9,8,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,5,4,2,1,1]++[5,3,1]) [12,9,8,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x149 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 10 7 7 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x148 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion60x82
  exact E

private theorem sixPath60x41 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 9 9 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x149 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x150 : Both (rowsShape [7,5,5,5,1,1]) (six 5 5 5 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1]) sixAtom6_4_1_1x3_3_3_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x49
  exact E

private theorem sixNode60x151 : Both (rowsShape [9,7,7,7,4,1,1]) (six 7 7 7 5 5 5) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x150 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x50
  exact E

private theorem sixNode60x152 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 10 10 10 8 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x151 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x153 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 11 9 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x42 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 10 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x153 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x83 : ([4,3,2]++[4,4,1]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x154 : Both (rowsShape [4,4,4,3,2,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x83
  exact E

private theorem sixMotion60x84 : ([4,4,4,3,2,1]++[5,4,1]).Perm [9,7,6,5,1] ∨ ConjugateTable ([4,4,4,3,2,1]++[5,4,1]) [9,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x155 : Both (rowsShape [9,7,6,5,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,1]) sixNode60x154 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x84
  exact E

private theorem sixMotion60x85 : ([9,7,6,5,1]++[5,4,2]).Perm [8,7,6,6,5,3,2,1,1] ∨ ConjugateTable ([9,7,6,5,1]++[5,4,2]) [8,7,6,6,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x156 : Both (rowsShape [8,7,6,6,5,3,2,1,1]) (six 8 8 8 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,2,1,1]) sixNode60x155 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x85
  exact E

private theorem sixMotion60x86 : ([8,7,6,6,5,3,2,1,1]++[5,4,1]).Perm [12,9,8,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,5,3,2,1,1]++[5,4,1]) [12,9,8,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x157 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 10 8 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x156 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x86
  exact E

private theorem sixPath60x43 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 10 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x157 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x87 : ([5,4,1,1]++[4,4,3]).Perm [7,5,5,4,1] ∨ ConjugateTable ([5,4,1,1]++[4,4,3]) [7,5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x158 : Both (rowsShape [7,5,5,4,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,4,1]) sixAtom5_4_1_1x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion60x87
  exact E

private theorem sixMotion60x88 : ([7,5,5,4,1]++[5,4,2]).Perm [8,7,6,6,4,1,1] ∨ ConjugateTable ([7,5,5,4,1]++[5,4,2]) [8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x159 : Both (rowsShape [8,7,6,6,4,1,1]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,1,1]) sixNode60x158 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x88
  exact E

private theorem sixMotion60x89 : ([8,7,6,6,4,1,1]++[5,5]).Perm [9,7,7,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,1,1]++[5,5]) [9,7,7,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x160 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 9 9 9 7 6 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x159 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x89
  exact E

private theorem sixMotion60x90 : ([9,7,7,7,6,4,2,1]++[6,3,1,1]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,6,4,2,1]++[6,3,1,1]) [12,9,8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x161 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 11 9 8 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x160 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x44 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 10 9 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x162 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 9 9 9 7 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode60x81 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion60x57
  exact E

private theorem sixNode60x163 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 11 11 11 9 9 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x162 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x58
  exact E

private theorem sixPath60x45 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 10 10 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x163 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixMotion60x91 : ([4,3,2]++[5,4,1]).Perm [5,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[5,4,1]) [5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x164 : Both (rowsShape [5,4,4,3,2,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x91
  exact E

private theorem sixMotion60x92 : ([5,4,4,3,2,1]++[5,4,1]).Perm [9,7,6,5,2] ∨ ConjugateTable ([5,4,4,3,2,1]++[5,4,1]) [9,7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x165 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode60x164 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x92
  exact E

private theorem sixMotion60x93 : ([9,7,6,5,2]++[5,4,1]).Perm [8,7,6,6,5,3,2,1,1] ∨ ConjugateTable ([9,7,6,5,2]++[5,4,1]) [8,7,6,6,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x166 : Both (rowsShape [8,7,6,6,5,3,2,1,1]) (six 8 8 8 7 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,2,1,1]) sixNode60x165 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x93
  exact E

private theorem sixNode60x167 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 10 9 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x166 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x86
  exact E

private theorem sixPath60x46 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 11 7 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x167 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x94 : ([4,3,3,1]++[3,3,3,2]).Perm [8,7,6,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,3,2]) [8,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x168 : Both (rowsShape [8,7,6,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[8,7,6,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_3_2x2_2_2_2_2_1 (by decide) sixMotion60x94
  exact E

private theorem sixMotion60x95 : ([8,7,6,1]++[6,5]).Perm [8,7,6,6,5,1] ∨ ConjugateTable ([8,7,6,1]++[6,5]) [8,7,6,6,5,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x169 : Both (rowsShape [8,7,6,6,5,1]) (six 7 7 7 6 4 2) := by
  have E := six_join (w:=[8,7,6,6,5,1]) sixNode60x168 sixAtom6_5x3_3_3_2 (by decide) sixMotion60x95
  exact E

private theorem sixMotion60x96 : ([8,7,6,6,5,1]++[5,4,1]).Perm [9,7,7,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,5,1]++[5,4,1]) [9,7,7,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x170 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 9 9 9 8 5 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x169 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x171 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 11 10 7 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x170 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x47 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 11 8 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x172 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 9 9 9 8 6 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x169 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x173 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 11 11 11 10 8 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x172 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x48 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 11 9 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x173 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x97 : ([5,5,4,3,1]++[4,4,1,1]).Perm [9,6,6,5,2] ∨ ConjugateTable ([5,5,4,3,1]++[4,4,1,1]) [9,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x174 : Both (rowsShape [9,6,6,5,2]) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=[9,6,6,5,2]) sixNode60x15 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion60x97
  exact E

private theorem sixNode60x175 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 8 8 8 7 6 1) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x174 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x74
  exact E

private theorem sixNode60x176 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 10 9 8 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x175 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x49 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 11 10 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x176 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x177 : Both (rowsShape [5,4,4,3,2,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x91
  exact E

private theorem sixNode60x178 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode60x177 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x92
  exact E

private theorem sixNode60x179 : Both (rowsShape [8,7,6,6,5,3,2,1,1]) (six 8 8 8 7 7 1) := by
  have E := six_join (w:=[8,7,6,6,5,3,2,1,1]) sixNode60x178 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x93
  exact E

private theorem sixNode60x180 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 10 10 10 9 9 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x179 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x86
  exact E

private theorem sixPath60x50 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 11 11 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x180 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x98 : ([5,3,2]++[5,4,1]).Perm [5,5,4,3,2,1] ∨ ConjugateTable ([5,3,2]++[5,4,1]) [5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x181 : Both (rowsShape [5,5,4,3,2,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[5,5,4,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x98
  exact E

private theorem sixMotion60x99 : ([5,5,4,3,2,1]++[5,4,1]).Perm [9,7,6,5,3] ∨ ConjugateTable ([5,5,4,3,2,1]++[5,4,1]) [9,7,6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x182 : Both (rowsShape [9,7,6,5,3]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x181 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x99
  exact E

private theorem sixMotion60x100 : ([9,7,6,5,3]++[5,4,1]).Perm [8,7,7,6,5,3,2,1,1] ∨ ConjugateTable ([9,7,6,5,3]++[5,4,1]) [8,7,7,6,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x183 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 8 8 8 8 4 4) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x182 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x100
  exact E

private theorem sixMotion60x101 : ([8,7,7,6,5,3,2,1,1]++[5,4,1]).Perm [12,9,8,7,6,4,3,1] ∨ ConjugateTable ([8,7,7,6,5,3,2,1,1]++[5,4,1]) [12,9,8,7,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x184 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 10 10 10 10 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x183 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixMotion60x102 : ([12,9,8,7,6,4,3,1]++[6,2,1,1]).Perm (finiteSourceRows 50) ∨ ConjugateTable ([12,9,8,7,6,4,3,1]++[6,2,1,1]) (finiteSourceRows 50) :=
  by decide +kernel

private theorem sixPath60x51 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 12 6 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x184 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x52 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 12 7 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x184 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x185 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 10 10 10 10 6 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x183 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x53 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 12 8 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x185 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x186 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 8 8 8 8 5 3) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x182 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x187 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 10 10 10 10 7 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x186 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x54 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 12 9 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x187 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x188 : Both (rowsShape [9,7,6,5,3]) (six 6 6 6 6 4 2) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x181 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x189 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 8 8 8 8 6 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x188 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x190 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 10 10 10 10 8 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x189 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x55 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 12 10 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x190 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x191 : Both (rowsShape [5,5,4,3,2,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[5,5,4,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x98
  exact E

private theorem sixNode60x192 : Both (rowsShape [9,7,6,5,3]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x191 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x193 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 8 8 8 8 7 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x192 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x194 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 10 10 10 10 9 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x193 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x56 : Both (rowsShape (finiteSourceRows 50)) (six 12 12 12 12 11 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x194 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x195 : Both (rowsShape [4,4,4,4,4,3,1]) (six 7 4 4 3 3 3) := by
  have E := six_join (w:=[4,4,4,4,4,3,1]) sixAtom4_4_3_1x5_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x4
  exact E

private theorem sixNode60x196 : Both (rowsShape [12,9,8,7]) (six 9 6 6 5 5 5) := by
  have E := six_join (w:=[12,9,8,7]) sixNode60x195 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x5
  exact E

private theorem sixNode60x197 : Both (rowsShape [12,9,8,7,6,4,2]) (six 11 8 8 7 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,4,2]) sixNode60x196 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion60x2
  exact E

private theorem sixPath60x57 : Both (rowsShape (finiteSourceRows 50)) (six 13 10 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x197 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x3
  exact E

private theorem sixNode60x198 : Both (rowsShape [5,5,5,1,1,1]) (six 6 3 3 3 2 1) := by
  have E := six_join (w:=[5,5,5,1,1,1]) sixAtom6_3_3x3_2_2_2_2_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion60x38
  exact E

private theorem sixNode60x199 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 8 5 5 5 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x198 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x39
  exact E

private theorem sixNode60x200 : Both (rowsShape [12,9,8,7,6]) (six 10 7 7 7 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x199 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x201 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 9 9 9 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x200 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x58 : Both (rowsShape (finiteSourceRows 50)) (six 13 10 10 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x103 : ([5,4,3]++[4,3,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,4,3]++[4,3,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x202 : Both (rowsShape [6,5,5,3,1]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion60x103
  exact E

private theorem sixNode60x203 : Both (rowsShape [8,7,6,5,5,1]) (six 8 5 5 5 5 4) := by
  have E := six_join (w:=[8,7,6,5,5,1]) sixNode60x202 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x47
  exact E

private theorem sixNode60x204 : Both (rowsShape [9,7,7,7,6,3,2,1]) (six 10 7 7 7 7 4) := by
  have E := six_join (w:=[9,7,7,7,6,3,2,1]) sixNode60x203 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x48
  exact E

private theorem sixNode60x205 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 9 9 9 9 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x204 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x23
  exact E

private theorem sixPath60x59 : Both (rowsShape (finiteSourceRows 50)) (six 13 10 10 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x206 : Both (rowsShape [9,7,7,7,6,4,2]) (six 10 8 6 6 6 6) := by
  have E := six_join (w:=[9,7,7,7,6,4,2]) sixNode60x7 ⟨true,sixAtom5_4_1x4_2_1_1_1_1 true⟩ (by decide) sixMotion60x8
  exact E

private theorem sixNode60x207 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 8 8 8 8) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x206 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x9
  exact E

private theorem sixPath60x60 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x207 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x104 : ([5,4,3]++[4,2]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,4,3]++[4,2]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x208 : Both (rowsShape [5,5,4,3,1]) (six 6 4 3 2 2 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_2x3_2_1 (by decide) sixMotion60x104
  exact E

private theorem sixNode60x209 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 8 6 5 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x208 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x12
  exact E

private theorem sixNode60x210 : Both (rowsShape [12,9,8,7,6]) (six 10 8 7 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x209 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x211 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 9 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x210 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x61 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 10 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x211 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x212 : Both (rowsShape [5,5,5,3]) (six 6 4 3 3 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x41
  exact E

private theorem sixNode60x213 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 6 5 5 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x212 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x214 : Both (rowsShape [12,9,8,7,6]) (six 10 8 7 7 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x213 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x215 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 9 9 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x214 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x62 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 10 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x215 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x216 : Both (rowsShape [5,5,5,3,1]) (six 6 4 3 3 2 1) := by
  have E := six_join (w:=[5,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3x3_2_1_1 (by decide) sixMotion60x44
  exact E

private theorem sixNode60x217 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 8 6 5 5 4 2) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x216 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x45
  exact E

private theorem sixNode60x218 : Both (rowsShape [12,9,8,7,6]) (six 10 8 7 7 6 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x217 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x219 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 9 9 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x218 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x63 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 10 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x219 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x105 : ([5,3,1]++[5,5,1]).Perm [5,5,5,3,1,1] ∨ ConjugateTable ([5,3,1]++[5,5,1]) [5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x220 : Both (rowsShape [5,5,5,3,1,1]) (six 6 4 3 3 3 1) := by
  have E := six_join (w:=[5,5,5,3,1,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x105
  exact E

private theorem sixNode60x221 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 8 6 5 5 5 1) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x220 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x54
  exact E

private theorem sixNode60x222 : Both (rowsShape [12,9,8,7,6]) (six 10 8 7 7 7 3) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x221 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x223 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 9 9 9 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x222 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x64 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 10 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x223 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x224 : Both (rowsShape [5,5,5,3]) (six 6 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_4_3x4_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion60x64
  exact E

private theorem sixNode60x225 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 6 6 4 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x224 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x226 : Both (rowsShape [12,9,8,7,6]) (six 10 8 8 6 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x225 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x227 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 8 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x226 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x65 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x227 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x228 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 8 6 6 4 4 2) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x56 ⟨true,sixAtom5_5_2x3_2_2_2_2_1 true⟩ (by decide) sixMotion60x39
  exact E

private theorem sixNode60x229 : Both (rowsShape [12,9,8,7,6]) (six 10 8 8 6 6 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x228 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x230 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 8 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x229 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x66 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x230 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x106 : ([3,3,3,2,1]++[3,3,1]).Perm [8,6,5] ∨ ConjugateTable ([3,3,3,2,1]++[3,3,1]) [8,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x231 : Both (rowsShape [8,6,5]) (six 5 3 3 3 3 2) := by
  have E := six_join (w:=[8,6,5]) sixAtom3_3_3_2_1x3_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion60x106
  exact E

private theorem sixNode60x232 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 6 6 5 3 2) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x231 sixAtom6_5x3_3_3_2 (by decide) sixMotion60x66
  exact E

private theorem sixNode60x233 : Both (rowsShape [12,9,8,7,6]) (six 10 8 8 7 5 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x232 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x234 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 9 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x233 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x67 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 10 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x234 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x107 : ([5,4,1]++[4,4,3]).Perm [6,5,5,4,1] ∨ ConjugateTable ([5,4,1]++[4,4,3]) [6,5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x235 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion60x107
  exact E

private theorem sixMotion60x108 : ([6,5,5,4,1]++[5,4,2]).Perm [8,7,6,6,4,1] ∨ ConjugateTable ([6,5,5,4,1]++[5,4,2]) [8,7,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x236 : Both (rowsShape [8,7,6,6,4,1]) (six 7 6 6 5 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode60x235 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x108
  exact E

private theorem sixMotion60x109 : ([8,7,6,6,4,1]++[5,5,1]).Perm [9,7,7,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,1]++[5,5,1]) [9,7,7,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x237 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 8 8 7 6 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x236 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x238 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 9 8 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x237 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x68 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 10 9 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x238 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x239 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 8 8 7 7 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x236 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x240 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 9 9 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x239 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x69 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x240 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x241 : Both (rowsShape [7,5,5,5,1,1]) (six 6 4 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1]) sixAtom6_4_1_1x4_2_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x49
  exact E

private theorem sixNode60x242 : Both (rowsShape [9,7,7,7,4,1,1]) (six 8 6 6 6 5 5) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x241 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x50
  exact E

private theorem sixNode60x243 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 9 9 9 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x242 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x244 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 10 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x243 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x70 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 11 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x244 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x110 : ([4,4,3]++[5,4,1]).Perm [6,5,5,4,1] ∨ ConjugateTable ([4,4,3]++[5,4,1]) [6,5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x245 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x110
  exact E

private theorem sixNode60x246 : Both (rowsShape [8,7,6,6,4,1]) (six 7 6 6 6 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode60x245 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x108
  exact E

private theorem sixNode60x247 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 8 8 8 5 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x246 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x248 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 10 7 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x247 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x71 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 11 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x248 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x249 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 8 8 8 6 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x246 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x250 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 10 8 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x249 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x72 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 11 9 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x250 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x251 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x110
  exact E

private theorem sixNode60x252 : Both (rowsShape [8,7,6,6,4,1]) (six 7 6 6 6 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode60x251 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x108
  exact E

private theorem sixNode60x253 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 8 8 8 7 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x252 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x254 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 10 9 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x253 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x73 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 11 10 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x254 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x111 : ([5,4,2]++[5,4,1]).Perm [6,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [6,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x255 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x111
  exact E

private theorem sixMotion60x112 : ([6,5,4,4,2]++[5,5,1]).Perm [8,7,6,6,4,1] ∨ ConjugateTable ([6,5,4,4,2]++[5,5,1]) [8,7,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x256 : Both (rowsShape [8,7,6,6,4,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode60x255 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x112
  exact E

private theorem sixNode60x257 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 8 8 8 8 1) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x256 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x258 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 10 10 10 10 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x257 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x74 : Both (rowsShape (finiteSourceRows 50)) (six 13 11 11 11 11 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x258 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x259 : Both (rowsShape [5,5,4,3,1]) (six 6 5 2 2 2 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3x4_3 (by decide) sixMotion60x11
  exact E

private theorem sixNode60x260 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 8 7 4 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x259 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x12
  exact E

private theorem sixNode60x261 : Both (rowsShape [12,9,8,7,6]) (six 10 9 6 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x260 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x262 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 8 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x261 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x75 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x262 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x263 : Both (rowsShape [5,5,5,3]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_4_3x4_3_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion60x64
  exact E

private theorem sixNode60x264 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 7 5 4 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x263 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x265 : Both (rowsShape [12,9,8,7,6]) (six 10 9 7 6 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x264 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x266 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 9 8 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x265 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x76 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 10 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x266 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x267 : Both (rowsShape [5,5,5,3,1]) (six 6 5 3 2 2 1) := by
  have E := six_join (w:=[5,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3x3_3_1 (by decide) sixMotion60x44
  exact E

private theorem sixNode60x268 : Both (rowsShape [5,5,5,5,4,3,1,1,1]) (six 8 7 5 4 4 2) := by
  have E := six_join (w:=[5,5,5,5,4,3,1,1,1]) sixNode60x267 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x45
  exact E

private theorem sixNode60x269 : Both (rowsShape [12,9,8,7,6]) (six 10 9 7 6 6 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x268 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x13
  exact E

private theorem sixNode60x270 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 9 8 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x269 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x77 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 10 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x270 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x271 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 10 8 8 6 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x73 sixAtom6_6x4_4_2_2 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x272 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 9 9 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x271 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x78 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 10 10 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x272 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x273 : Both (rowsShape [4,4,4,3,1,1]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion60x67
  exact E

private theorem sixNode60x274 : Both (rowsShape [9,6,6,5,1]) (six 7 6 4 4 3 3) := by
  have E := six_join (w:=[9,6,6,5,1]) sixNode60x273 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x68
  exact E

private theorem sixNode60x275 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 9 8 6 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x274 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x69
  exact E

private theorem sixNode60x276 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 10 8 8 7 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x275 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x79 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 10 10 9 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x276 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x277 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 10 9 7 7 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode60x81 sixAtom5_5_1x4_3_1_1_1_1 (by decide) sixMotion60x57
  exact E

private theorem sixNode60x278 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 12 11 9 9 9 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x277 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x58
  exact E

private theorem sixPath60x80 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 10 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x278 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixMotion60x113 : ([4,4,4]++[3,3]).Perm [5,5,5,3] ∨ ConjugateTable ([4,4,4]++[3,3]) [5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x279 : Both (rowsShape [5,5,5,3]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_4_4x4_3_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion60x113
  exact E

private theorem sixNode60x280 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 7 6 3 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x279 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x281 : Both (rowsShape [12,9,8,7,6]) (six 10 9 8 5 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x280 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x282 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 7 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x281 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x81 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x282 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x114 : ([5,5,5,3,1]++[5,5,1]).Perm [5,5,5,5,5,3,1,1] ∨ ConjugateTable ([5,5,5,3,1]++[5,5,1]) [5,5,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x283 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 7 6 4 3 2) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x64 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x114
  exact E

private theorem sixNode60x284 : Both (rowsShape [12,9,8,7,6]) (six 10 9 8 6 5 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x283 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x285 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 8 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x284 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x82 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 9 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x285 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x286 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 8 6 6 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x236 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x287 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 8 8 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x286 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x83 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 9 9 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x287 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x288 : Both (rowsShape [7,5,5,5,1,1]) (six 6 5 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1]) sixAtom6_4_1_1x4_3_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x49
  exact E

private theorem sixNode60x289 : Both (rowsShape [9,7,7,7,4,1,1]) (six 8 7 6 5 5 5) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x288 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x50
  exact E

private theorem sixNode60x290 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 10 9 8 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x289 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x291 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 9 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x290 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x84 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 10 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x291 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x292 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 8 7 5 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x246 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x293 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 9 7 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x292 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x85 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 10 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x293 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x294 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 8 7 6 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x236 sixAtom5_5_1x3_3_2_2_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x295 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 9 8 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x294 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x86 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 10 9 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x295 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x296 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 8 7 7 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x256 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x297 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 9 9 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x296 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x87 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 10 10 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x297 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x115 : ([4,3,1]++[3,3,1]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,1]++[3,3,1]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x298 : Both (rowsShape [6,4,4,1]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion60x115
  exact E

private theorem sixMotion60x116 : ([6,4,4,1]++[4,4]).Perm [6,5,5,5,1,1] ∨ ConjugateTable ([6,4,4,1]++[4,4]) [6,5,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x299 : Both (rowsShape [6,5,5,5,1,1]) (six 6 5 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode60x298 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x116
  exact E

private theorem sixMotion60x117 : ([6,5,5,5,1,1]++[5,4,1]).Perm [9,6,6,6,5,1] ∨ ConjugateTable ([6,5,5,5,1,1]++[5,4,1]) [9,6,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x300 : Both (rowsShape [9,6,6,6,5,1]) (six 8 7 6 6 3 3) := by
  have E := six_join (w:=[9,6,6,6,5,1]) sixNode60x299 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x117
  exact E

private theorem sixMotion60x118 : ([9,6,6,6,5,1]++[5,4,1]).Perm [9,7,7,7,6,4,1,1,1] ∨ ConjugateTable ([9,6,6,6,5,1]++[5,4,1]) [9,7,7,7,6,4,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x301 : Both (rowsShape [9,7,7,7,6,4,1,1,1]) (six 10 9 8 8 4 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,1,1,1]) sixNode60x300 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x118
  exact E

private theorem sixMotion60x119 : ([9,7,7,7,6,4,1,1,1]++[6,3,2]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,6,4,1,1,1]++[6,3,2]) [12,9,8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x302 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 10 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x301 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x119
  exact E

private theorem sixPath60x88 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 11 7 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x303 : Both (rowsShape [8,7,6,6,5,1]) (six 8 7 6 6 4 2) := by
  have E := six_join (w:=[8,7,6,6,5,1]) sixNode60x168 sixAtom6_5x4_3_2_2 (by decide) sixMotion60x95
  exact E

private theorem sixNode60x304 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 8 8 5 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x303 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x305 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 10 7 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x304 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x89 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 11 8 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x305 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x306 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 8 8 6 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x303 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x307 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 10 8 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x306 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x90 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 11 9 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x307 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x308 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 8 8 7 1) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x256 sixAtom5_5_1x3_3_2_2_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x309 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 10 10 9 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x308 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x91 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 11 10 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x309 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x120 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x310 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x120
  exact E

private theorem sixMotion60x121 : ([6,4,3]++[4,4,2]).Perm [6,6,5,4,1,1] ∨ ConjugateTable ([6,4,3]++[4,4,2]) [6,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x311 : Both (rowsShape [6,6,5,4,1,1]) (six 5 5 4 4 4 1) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode60x310 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion60x121
  exact E

private theorem sixMotion60x122 : ([6,6,5,4,1,1]++[5,5,1]).Perm [9,6,6,6,5,2] ∨ ConjugateTable ([6,6,5,4,1,1]++[5,5,1]) [9,6,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x312 : Both (rowsShape [9,6,6,6,5,2]) (six 8 7 6 6 6 1) := by
  have E := six_join (w:=[9,6,6,6,5,2]) sixNode60x311 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x122
  exact E

private theorem sixMotion60x123 : ([9,6,6,6,5,2]++[5,4,1]).Perm [9,8,7,7,6,4,1,1,1] ∨ ConjugateTable ([9,6,6,6,5,2]++[5,4,1]) [9,8,7,7,6,4,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x313 : Both (rowsShape [9,8,7,7,6,4,1,1,1]) (six 10 9 8 8 8 1) := by
  have E := six_join (w:=[9,8,7,7,6,4,1,1,1]) sixNode60x312 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x123
  exact E

private theorem sixMotion60x124 : ([9,8,7,7,6,4,1,1,1]++[6,3,2]).Perm [12,9,8,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,4,1,1,1]++[6,3,2]) [12,9,8,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x314 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 12 11 10 10 10 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x313 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x124
  exact E

private theorem sixPath60x92 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 11 11 11 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x314 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixNode60x315 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 10 10 6 6 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x73 sixAtom6_6x4_4_4 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x316 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 11 7 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x315 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x93 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x316 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x125 : ([3,3,3,1]++[3,3,2,1]).Perm [8,6,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,2,1]) [8,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x317 : Both (rowsShape [8,6,5]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[8,6,5]) sixAtom3_3_3_1x3_2_2_1_1_1 ⟨true,sixAtom3_3_2_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion60x125
  exact E

private theorem sixNode60x318 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 7 7 4 2 2) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x317 sixAtom6_5x3_3_3_2 (by decide) sixMotion60x66
  exact E

private theorem sixNode60x319 : Both (rowsShape [12,9,8,7,6]) (six 10 9 9 6 4 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x318 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x320 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 11 8 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x319 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x94 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 9 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x320 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x126 : ([5,4,1]++[5,3,1]).Perm [5,5,4,3,1,1] ∨ ConjugateTable ([5,4,1]++[5,3,1]) [5,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x321 : Both (rowsShape [5,5,4,3,1,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[5,5,4,3,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion60x126
  exact E

private theorem sixMotion60x127 : ([5,5,4,3,1,1]++[4,4,1]).Perm [9,6,6,5,2] ∨ ConjugateTable ([5,5,4,3,1,1]++[4,4,1]) [9,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x322 : Both (rowsShape [9,6,6,5,2]) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=[9,6,6,5,2]) sixNode60x321 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x127
  exact E

private theorem sixNode60x323 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 9 8 8 5 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x322 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x74
  exact E

private theorem sixNode60x324 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 10 10 7 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x323 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x95 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 9 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x324 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x325 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 9 6 6 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x236 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x326 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 11 8 8 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x325 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x96 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 9 9 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x326 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x128 : ([5,4,1]++[4,4,1]).Perm [6,4,4,4,1] ∨ ConjugateTable ([5,4,1]++[4,4,1]) [6,4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x327 : Both (rowsShape [6,4,4,4,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[6,4,4,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x128
  exact E

private theorem sixMotion60x129 : ([6,4,4,4,1]++[4,4,2]).Perm [8,7,6,6,1,1] ∨ ConjugateTable ([6,4,4,4,1]++[4,4,2]) [8,7,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x328 : Both (rowsShape [8,7,6,6,1,1]) (six 7 6 6 4 3 3) := by
  have E := six_join (w:=[8,7,6,6,1,1]) sixNode60x327 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion60x129
  exact E

private theorem sixMotion60x130 : ([8,7,6,6,1,1]++[5,3,2]).Perm [8,7,6,6,5,3,2,1,1] ∨ ConjugateTable ([8,7,6,6,1,1]++[5,3,2]) [8,7,6,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x329 : Both (rowsShape [8,7,6,6,5,3,2,1,1]) (six 9 8 8 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,2,1,1]) sixNode60x328 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion60x130
  exact E

private theorem sixNode60x330 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 10 10 8 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x329 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x86
  exact E

private theorem sixPath60x97 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 10 7 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x330 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x131 : ([3,3,3,1]++[3,3,3,2]).Perm [8,7,6] ∨ ConjugateTable ([3,3,3,1]++[3,3,3,2]) [8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x331 : Both (rowsShape [8,7,6]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[8,7,6]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_3_2x2_2_2_2_2_1 (by decide) sixMotion60x131
  exact E

private theorem sixMotion60x132 : ([8,7,6]++[6,5]).Perm [8,7,6,6,5] ∨ ConjugateTable ([8,7,6]++[6,5]) [8,7,6,6,5] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x332 : Both (rowsShape [8,7,6,6,5]) (six 8 7 7 5 3 2) := by
  have E := six_join (w:=[8,7,6,6,5]) sixNode60x331 sixAtom6_5x3_3_3_2 (by decide) sixMotion60x132
  exact E

private theorem sixMotion60x133 : ([8,7,6,6,5]++[5,4,1,1]).Perm [9,7,7,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,5]++[5,4,1,1]) [9,7,7,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x333 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 9 7 5 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x332 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x133
  exact E

private theorem sixNode60x334 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 11 9 7 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x333 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x98 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 10 8 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x334 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x134 : ([5,4,2]++[5,5,1]).Perm [5,5,5,4,2,1] ∨ ConjugateTable ([5,4,2]++[5,5,1]) [5,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x335 : Both (rowsShape [5,5,5,4,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[5,5,5,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x134
  exact E

private theorem sixMotion60x135 : ([5,5,5,4,2,1]++[5,5]).Perm [8,7,6,6,5] ∨ ConjugateTable ([5,5,5,4,2,1]++[5,5]) [8,7,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x336 : Both (rowsShape [8,7,6,6,5]) (six 8 7 7 5 4 1) := by
  have E := six_join (w:=[8,7,6,6,5]) sixNode60x335 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x135
  exact E

private theorem sixNode60x337 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 9 7 6 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x336 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x133
  exact E

private theorem sixNode60x338 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 11 9 8 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x337 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x99 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 10 9 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x339 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 9 9 7 7 1) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x256 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x340 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 11 11 9 9 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x339 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x100 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 10 10 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x340 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x136 : ([5,4,1]++[5,4,1]).Perm [5,5,4,4,1,1] ∨ ConjugateTable ([5,4,1]++[5,4,1]) [5,5,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x341 : Both (rowsShape [5,5,4,4,1,1]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[5,5,4,4,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x136
  exact E

private theorem sixMotion60x137 : ([5,5,4,4,1,1]++[5,3,2]).Perm [9,7,6,5,3] ∨ ConjugateTable ([5,5,4,4,1,1]++[5,3,2]) [9,7,6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x342 : Both (rowsShape [9,7,6,5,3]) (six 7 6 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x341 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion60x137
  exact E

private theorem sixNode60x343 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 8 8 7 4 4) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x342 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x344 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 9 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x343 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x101 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 11 6 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x344 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x102 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 11 7 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x344 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x345 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 9 6 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x343 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x103 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 11 8 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x345 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x346 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 8 8 7 5 3) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x342 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x347 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 9 7 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x346 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x104 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 11 9 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x347 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x348 : Both (rowsShape [9,7,6,5,3]) (six 7 6 6 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x341 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion60x137
  exact E

private theorem sixNode60x349 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 8 8 7 6 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x348 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x350 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 9 8 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x349 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x105 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 11 10 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x350 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x351 : Both (rowsShape [5,5,4,4,1,1]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[5,5,4,4,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x136
  exact E

private theorem sixNode60x352 : Both (rowsShape [9,7,6,5,3]) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x351 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion60x137
  exact E

private theorem sixNode60x353 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 8 8 7 7 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x352 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x354 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 9 9 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x353 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x106 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 11 11 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x354 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x355 : Both (rowsShape [5,5,4,3,2,1]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[5,5,4,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x3_2_2_2_1 (by decide) sixMotion60x98
  exact E

private theorem sixNode60x356 : Both (rowsShape [9,7,6,5,3]) (six 7 6 6 6 3 2) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x355 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x357 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 8 8 8 4 3) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x356 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x358 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 10 5 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x357 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x107 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 12 6 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x358 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x108 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 12 7 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x358 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x359 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 10 6 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x357 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x109 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 12 8 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x359 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x360 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 8 8 8 5 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x356 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x361 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 10 7 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x360 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x110 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 12 9 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x361 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x362 : Both (rowsShape [9,7,6,5,3]) (six 7 6 6 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x355 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x363 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 8 8 8 6 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x362 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x364 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 10 10 10 8 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x363 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x111 : Both (rowsShape (finiteSourceRows 50)) (six 13 12 12 12 10 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x364 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x365 : Both (rowsShape [5,5,5,3]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion60x41
  exact E

private theorem sixNode60x366 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 8 4 4 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x365 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x367 : Both (rowsShape [12,9,8,7,6]) (six 10 10 6 6 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x366 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x368 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 8 8 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x367 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x112 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 9 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x368 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x369 : Both (rowsShape [6,5,4,3]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x60
  exact E

private theorem sixNode60x370 : Both (rowsShape [7,7,7,5,3,1]) (six 7 7 4 4 4 4) := by
  have E := six_join (w:=[7,7,7,5,3,1]) sixNode60x369 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x61
  exact E

private theorem sixNode60x371 : Both (rowsShape [9,7,7,6,6,4,3]) (six 10 10 6 6 6 4) := by
  have E := six_join (w:=[9,7,7,6,6,4,3]) sixNode60x370 sixAtom6_5_1x3_3_2_2_2 (by decide) sixMotion60x62
  exact E

private theorem sixNode60x372 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 8 8 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x371 sixAtom7_2_1_1_1x2_2_2_2_2_2 (by decide) sixMotion60x37
  exact E

private theorem sixPath60x113 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 9 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x372 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x373 : Both (rowsShape [5,5,5,3]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion60x113
  exact E

private theorem sixNode60x374 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 8 5 3 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x373 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x375 : Both (rowsShape [12,9,8,7,6]) (six 10 10 7 5 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x374 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x376 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 9 7 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x375 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x114 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 10 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x376 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x377 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 8 5 4 3 2) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x110 sixAtom6_5x4_4_2_1 (by decide) sixMotion60x66
  exact E

private theorem sixNode60x378 : Both (rowsShape [12,9,8,7,6]) (six 10 10 7 6 5 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x377 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x379 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 9 8 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x378 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x115 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 10 9 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x379 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x380 : Both (rowsShape [5,4,4,3,1,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion60x72
  exact E

private theorem sixMotion60x138 : ([5,4,4,3,1,1]++[4,4,1]).Perm [9,6,6,5,1] ∨ ConjugateTable ([5,4,4,3,1,1]++[4,4,1]) [9,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x381 : Both (rowsShape [9,6,6,5,1]) (six 7 7 4 3 3 3) := by
  have E := six_join (w:=[9,6,6,5,1]) sixNode60x380 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x138
  exact E

private theorem sixNode60x382 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 9 9 6 5 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x381 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x69
  exact E

private theorem sixNode60x383 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 11 8 7 7 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x382 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x116 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 10 9 9 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x383 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x384 : Both (rowsShape [7,5,5,5,1,1]) (six 6 6 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,1,1]) sixAtom6_4_1_1x4_4_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x49
  exact E

private theorem sixNode60x385 : Both (rowsShape [9,7,7,7,4,1,1]) (six 8 8 5 5 5 5) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x384 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x50
  exact E

private theorem sixNode60x386 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 11 8 8 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x385 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x387 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 9 9 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x386 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x117 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 10 10 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x387 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x388 : Both (rowsShape [9,6,6,5,2]) (six 7 7 4 4 3 3) := by
  have E := six_join (w:=[9,6,6,5,2]) sixNode60x380 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x73
  exact E

private theorem sixNode60x389 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 9 9 6 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x388 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x74
  exact E

private theorem sixNode60x390 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 11 8 8 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x389 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x118 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 10 10 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x390 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x391 : Both (rowsShape [4,4,4,3,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion60x75
  exact E

private theorem sixNode60x392 : Both (rowsShape [8,7,6,5,1]) (six 7 7 4 4 3 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode60x391 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x76
  exact E

private theorem sixNode60x393 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 9 9 6 6 5 3) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x392 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x77
  exact E

private theorem sixNode60x394 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 11 8 8 7 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x393 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x119 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 10 10 9 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x394 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x395 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 10 10 7 7 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode60x81 sixAtom5_5_1x4_4_1_1_1 (by decide) sixMotion60x57
  exact E

private theorem sixNode60x396 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 12 12 9 9 9 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x395 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x58
  exact E

private theorem sixPath60x120 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 10 10 10 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x396 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixNode60x397 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 8 6 3 3 2) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x110 sixAtom6_5x4_4_3 (by decide) sixMotion60x66
  exact E

private theorem sixNode60x398 : Both (rowsShape [12,9,8,7,6]) (six 10 10 8 5 5 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x397 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x399 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 10 7 7 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x398 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x121 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x399 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x139 : ([4,3,3,1,1]++[3,3,3,3]).Perm [9,7,7,1] ∨ ConjugateTable ([4,3,3,1,1]++[3,3,3,3]) [9,7,7,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x400 : Both (rowsShape [9,7,7,1]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[9,7,7,1]) sixAtom4_3_3_1_1x2_2_2_2_2_2 sixAtom3_3_3_3x2_2_2_2_2_2 (by decide) sixMotion60x139
  exact E

private theorem sixMotion60x140 : ([9,7,7,1]++[6,6]).Perm [9,7,7,6,6,1] ∨ ConjugateTable ([9,7,7,1]++[6,6]) [9,7,7,6,6,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x401 : Both (rowsShape [9,7,7,6,6,1]) (six 8 8 6 6 4 4) := by
  have E := six_join (w:=[9,7,7,6,6,1]) sixNode60x400 sixAtom6_6x4_4_2_2 (by decide) sixMotion60x140
  exact E

private theorem sixMotion60x141 : ([9,7,7,6,6,1]++[7,4,1]).Perm [9,7,7,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,6,6,1]++[7,4,1]) [9,7,7,7,6,6,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x402 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 11 9 7 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x401 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion60x141
  exact E

private theorem sixNode60x403 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 10 8 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x402 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x122 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 9 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x403 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x404 : Both (rowsShape [6,5,5,4,1]) (six 5 5 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x110
  exact E

private theorem sixNode60x405 : Both (rowsShape [8,7,6,6,4,1]) (six 7 7 6 5 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode60x404 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x108
  exact E

private theorem sixNode60x406 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 8 6 5 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x405 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x407 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 10 8 7 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x406 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x123 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 9 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x407 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x408 : Both (rowsShape [6,5,5,4,1]) (six 5 5 4 3 3 1) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x110
  exact E

private theorem sixNode60x409 : Both (rowsShape [8,7,6,6,4,1]) (six 7 7 6 5 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode60x408 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x108
  exact E

private theorem sixNode60x410 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 8 6 6 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x409 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x411 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 10 8 8 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x410 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x124 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 9 9 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x411 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x142 : ([3,2,2,1]++[2,2]).Perm [6,5,1] ∨ ConjugateTable ([3,2,2,1]++[2,2]) [6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x412 : Both (rowsShape [6,5,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[6,5,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion60x142
  exact E

private theorem sixMotion60x143 : ([6,5,1]++[5,5,1]).Perm [6,5,5,5,1,1] ∨ ConjugateTable ([6,5,1]++[5,5,1]) [6,5,5,5,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x413 : Both (rowsShape [6,5,5,5,1,1]) (six 6 6 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode60x412 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x143
  exact E

private theorem sixNode60x414 : Both (rowsShape [9,6,6,6,5,1]) (six 8 8 6 5 3 3) := by
  have E := six_join (w:=[9,6,6,6,5,1]) sixNode60x413 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x117
  exact E

private theorem sixNode60x415 : Both (rowsShape [9,7,7,7,6,4,1,1,1]) (six 10 10 8 7 4 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,1,1,1]) sixNode60x414 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x118
  exact E

private theorem sixNode60x416 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 10 9 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x415 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x119
  exact E

private theorem sixPath60x125 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 10 7 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x416 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x417 : Both (rowsShape [8,7,6]) (six 5 5 3 3 3 2) := by
  have E := six_join (w:=[8,7,6]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_3_2x2_2_2_2_2_1 (by decide) sixMotion60x131
  exact E

private theorem sixNode60x418 : Both (rowsShape [8,7,6,6,5]) (six 8 8 6 5 3 2) := by
  have E := six_join (w:=[8,7,6,6,5]) sixNode60x417 sixAtom6_5x3_3_3_2 (by decide) sixMotion60x132
  exact E

private theorem sixNode60x419 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 8 7 5 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x418 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x133
  exact E

private theorem sixNode60x420 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 10 9 7 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x419 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x126 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 10 8 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x420 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x421 : Both (rowsShape [8,7,6,6,5,1]) (six 8 8 6 5 4 2) := by
  have E := six_join (w:=[8,7,6,6,5,1]) sixNode60x168 sixAtom6_5x4_4_2_1 (by decide) sixMotion60x95
  exact E

private theorem sixNode60x422 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 8 7 6 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x421 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x423 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 10 9 8 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x422 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x127 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 10 9 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x423 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x424 : Both (rowsShape [9,6,6,6,5,2]) (six 8 8 6 5 5 2) := by
  have E := six_join (w:=[9,6,6,6,5,2]) sixNode60x311 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x122
  exact E

private theorem sixNode60x425 : Both (rowsShape [9,8,7,7,6,4,1,1,1]) (six 10 10 8 7 7 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,1,1,1]) sixNode60x424 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x123
  exact E

private theorem sixNode60x426 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 12 12 10 9 9 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x425 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x124
  exact E

private theorem sixPath60x128 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 10 10 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x426 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixNode60x427 : Both (rowsShape [5,5,4,3,2,1]) (six 5 5 3 3 2 2) := by
  have E := six_join (w:=[5,5,4,3,2,1]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x98
  exact E

private theorem sixNode60x428 : Both (rowsShape [9,7,6,5,3]) (six 7 7 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x427 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x429 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 7 7 4 4) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x428 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x430 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 9 9 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x429 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x129 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 11 6 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x430 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x130 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 11 7 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x430 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x431 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 9 9 6 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x429 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x131 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 11 8 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x431 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x432 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 7 7 5 3) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x428 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x433 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 9 9 7 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x432 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x132 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 11 9 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x433 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x434 : Both (rowsShape [9,7,6,5,3]) (six 7 7 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x427 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x435 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 7 7 6 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x434 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x436 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 9 9 8 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x435 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x133 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 11 10 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x436 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x437 : Both (rowsShape [5,5,4,3,2,1]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[5,5,4,3,2,1]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x98
  exact E

private theorem sixNode60x438 : Both (rowsShape [9,7,6,5,3]) (six 7 7 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x437 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x439 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 7 7 7 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x438 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x440 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 9 9 9 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x439 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x134 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 11 11 11 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x440 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixMotion60x144 : ([3,3,2]++[3,3]).Perm [5,5,4] ∨ ConjugateTable ([3,3,2]++[3,3]) [5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x441 : Both (rowsShape [5,5,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion60x144
  exact E

private theorem sixMotion60x145 : ([5,5,4]++[5,5]).Perm [5,5,5,5,4] ∨ ConjugateTable ([5,5,4]++[5,5]) [5,5,5,5,4] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x442 : Both (rowsShape [5,5,5,5,4]) (six 7 7 6 2 1 1) := by
  have E := six_join (w:=[5,5,5,5,4]) sixNode60x441 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x145
  exact E

private theorem sixMotion60x146 : ([5,5,5,5,4]++[5,5,1,1]).Perm [9,7,7,7,6] ∨ ConjugateTable ([5,5,5,5,4]++[5,5,1,1]) [9,7,7,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x443 : Both (rowsShape [9,7,7,7,6]) (six 9 9 8 4 3 3) := by
  have E := six_join (w:=[9,7,7,7,6]) sixNode60x442 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x146
  exact E

private theorem sixMotion60x147 : ([9,7,7,7,6]++[6,4,1,1]).Perm [9,7,7,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,6]++[6,4,1,1]) [9,7,7,7,6,6,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x444 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 11 10 6 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x443 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x147
  exact E

private theorem sixNode60x445 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 7 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x444 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x135 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x445 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x446 : Both (rowsShape [5,4,4,4,2,1]) (six 5 5 4 2 2 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x3_3_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x24
  exact E

private theorem sixNode60x447 : Both (rowsShape [9,7,6,6,1]) (six 7 7 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode60x446 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x80
  exact E

private theorem sixNode60x448 : Both (rowsShape [8,7,6,6,5,4,2,1,1]) (six 9 9 8 5 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1,1]) sixNode60x447 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x81
  exact E

private theorem sixNode60x449 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 11 10 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x448 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion60x82
  exact E

private theorem sixPath60x136 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x449 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x148 : ([5,5,4]++[4,4,1]).Perm [6,5,5,5,2] ∨ ConjugateTable ([5,5,4]++[4,4,1]) [6,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x450 : Both (rowsShape [6,5,5,5,2]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode60x441 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x148
  exact E

private theorem sixMotion60x149 : ([6,5,5,5,2]++[5,4,1]).Perm [8,7,6,6,5,1] ∨ ConjugateTable ([6,5,5,5,2]++[5,4,1]) [8,7,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x451 : Both (rowsShape [8,7,6,6,5,1]) (six 8 8 7 4 3 3) := by
  have E := six_join (w:=[8,7,6,6,5,1]) sixNode60x450 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x149
  exact E

private theorem sixNode60x452 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 9 6 4 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x451 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x453 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 8 6 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x452 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x137 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 9 7 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x453 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x454 : Both (rowsShape [5,5,5,4,2,1]) (six 5 5 4 3 3 2) := by
  have E := six_join (w:=[5,5,5,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion60x134
  exact E

private theorem sixNode60x455 : Both (rowsShape [8,7,6,6,5]) (six 8 8 7 4 3 2) := by
  have E := six_join (w:=[8,7,6,6,5]) sixNode60x454 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x135
  exact E

private theorem sixNode60x456 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 9 6 5 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x455 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x133
  exact E

private theorem sixNode60x457 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 8 7 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x456 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x138 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 9 8 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x457 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x458 : Both (rowsShape [8,7,6,6,5,1]) (six 8 8 7 4 4 2) := by
  have E := six_join (w:=[8,7,6,6,5,1]) sixNode60x450 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x149
  exact E

private theorem sixNode60x459 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 9 6 6 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x458 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x460 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 8 8 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x459 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x139 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 9 9 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x460 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x150 : ([5,5,4]++[5,4,1]).Perm [6,5,5,5,3] ∨ ConjugateTable ([5,5,4]++[5,4,1]) [6,5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x461 : Both (rowsShape [6,5,5,5,3]) (six 6 6 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,3]) sixNode60x441 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x150
  exact E

private theorem sixMotion60x151 : ([6,5,5,5,3]++[5,4,1]).Perm [8,7,7,6,5,1] ∨ ConjugateTable ([6,5,5,5,3]++[5,4,1]) [8,7,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x462 : Both (rowsShape [8,7,7,6,5,1]) (six 8 8 7 5 3 3) := by
  have E := six_join (w:=[8,7,7,6,5,1]) sixNode60x461 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x151
  exact E

private theorem sixMotion60x152 : ([8,7,7,6,5,1]++[5,4,1]).Perm [9,7,7,7,6,4,3,1] ∨ ConjugateTable ([8,7,7,6,5,1]++[5,4,1]) [9,7,7,7,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x463 : Both (rowsShape [9,7,7,7,6,4,3,1]) (six 10 10 9 7 4 4) := by
  have E := six_join (w:=[9,7,7,7,6,4,3,1]) sixNode60x462 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x152
  exact E

private theorem sixMotion60x153 : ([9,7,7,7,6,4,3,1]++[6,2,1,1]).Perm [12,9,8,7,6,6,4,1,1] ∨ ConjugateTable ([9,7,7,7,6,4,3,1]++[6,2,1,1]) [12,9,8,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x464 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 9 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x463 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x153
  exact E

private theorem sixPath60x140 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 10 6 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x464 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x465 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 9 6 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x463 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x153
  exact E

private theorem sixPath60x141 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 10 7 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x465 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x466 : Both (rowsShape [9,7,7,7,6,4,3,1]) (six 10 10 9 7 5 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,3,1]) sixNode60x462 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x152
  exact E

private theorem sixNode60x467 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 9 7 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x466 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x153
  exact E

private theorem sixPath60x142 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 10 8 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x467 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x468 : Both (rowsShape [8,7,7,6,5,1]) (six 8 8 7 5 4 2) := by
  have E := six_join (w:=[8,7,7,6,5,1]) sixNode60x461 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x151
  exact E

private theorem sixNode60x469 : Both (rowsShape [9,7,7,7,6,4,3,1]) (six 10 10 9 7 6 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,3,1]) sixNode60x468 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x152
  exact E

private theorem sixNode60x470 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 9 8 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x469 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x153
  exact E

private theorem sixPath60x143 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 10 9 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x470 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x471 : Both (rowsShape [6,5,5,5,3]) (six 6 6 5 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,3]) sixNode60x441 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x150
  exact E

private theorem sixNode60x472 : Both (rowsShape [8,7,7,6,5,1]) (six 8 8 7 5 5 1) := by
  have E := six_join (w:=[8,7,7,6,5,1]) sixNode60x471 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x151
  exact E

private theorem sixNode60x473 : Both (rowsShape [9,7,7,7,6,4,3,1]) (six 10 10 9 7 7 1) := by
  have E := six_join (w:=[9,7,7,7,6,4,3,1]) sixNode60x472 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x152
  exact E

private theorem sixNode60x474 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 11 9 9 1) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x473 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x153
  exact E

private theorem sixPath60x144 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 10 10 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x474 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x154 : ([6,4,3]++[4,4,1]).Perm [6,4,4,4,3,1] ∨ ConjugateTable ([6,4,3]++[4,4,1]) [6,4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x475 : Both (rowsShape [6,4,4,4,3,1]) (six 5 5 4 3 3 2) := by
  have E := six_join (w:=[6,4,4,4,3,1]) sixNode60x310 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x154
  exact E

private theorem sixMotion60x155 : ([6,4,4,4,3,1]++[4,4]).Perm [8,7,7,6,1,1] ∨ ConjugateTable ([6,4,4,4,3,1]++[4,4]) [8,7,7,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x476 : Both (rowsShape [8,7,7,6,1,1]) (six 7 7 6 5 3 2) := by
  have E := six_join (w:=[8,7,7,6,1,1]) sixNode60x475 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x155
  exact E

private theorem sixMotion60x156 : ([8,7,7,6,1,1]++[5,3,2]).Perm [8,7,7,6,5,3,2,1,1] ∨ ConjugateTable ([8,7,7,6,1,1]++[5,3,2]) [8,7,7,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x477 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 8 7 4 3) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x476 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion60x156
  exact E

private theorem sixNode60x478 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 9 5 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x477 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x145 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 11 6 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x478 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x146 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 11 7 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x478 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x479 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 9 6 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x477 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x147 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 11 8 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x479 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x480 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 8 7 5 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x476 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion60x156
  exact E

private theorem sixNode60x481 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 9 7 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x480 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x148 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 11 9 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x481 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixMotion60x157 : ([3,3,2]++[2,1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2]++[2,1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x482 : Both (rowsShape [5,4,2]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion60x157
  exact E

private theorem sixMotion60x158 : ([5,4,2]++[5,3,1]).Perm [5,5,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[5,3,1]) [5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x483 : Both (rowsShape [5,5,4,3,2,1]) (six 5 5 4 3 2 1) := by
  have E := six_join (w:=[5,5,4,3,2,1]) sixNode60x482 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion60x158
  exact E

private theorem sixNode60x484 : Both (rowsShape [9,7,6,5,3]) (six 7 7 6 5 4 1) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x483 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x99
  exact E

private theorem sixNode60x485 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 8 7 6 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x484 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x486 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 9 8 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x485 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x149 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 11 10 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x486 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixMotion60x159 : ([6,5,1]++[5,4,1]).Perm [6,4,4,4,3,1] ∨ ConjugateTable ([6,5,1]++[5,4,1]) [6,4,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x487 : Both (rowsShape [6,4,4,4,3,1]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[6,4,4,4,3,1]) sixNode60x412 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x159
  exact E

private theorem sixNode60x488 : Both (rowsShape [8,7,7,6,1,1]) (six 7 7 6 6 2 2) := by
  have E := six_join (w:=[8,7,7,6,1,1]) sixNode60x487 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x155
  exact E

private theorem sixNode60x489 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 8 8 3 3) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x488 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion60x156
  exact E

private theorem sixNode60x490 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 10 4 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x489 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x150 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 12 5 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x490 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x151 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 12 6 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x490 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x491 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 10 5 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x489 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x152 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 12 7 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x491 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x492 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 8 8 4 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x488 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion60x156
  exact E

private theorem sixNode60x493 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 10 6 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x492 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x153 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 12 8 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x493 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixMotion60x160 : ([6,4,3]++[4,4]).Perm [6,4,4,4,3] ∨ ConjugateTable ([6,4,3]++[4,4]) [6,4,4,4,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x494 : Both (rowsShape [6,4,4,4,3]) (six 5 5 4 4 2 1) := by
  have E := six_join (w:=[6,4,4,4,3]) sixNode60x310 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x160
  exact E

private theorem sixMotion60x161 : ([6,4,4,4,3]++[4,4,1]).Perm [8,7,7,6,1,1] ∨ ConjugateTable ([6,4,4,4,3]++[4,4,1]) [8,7,7,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x495 : Both (rowsShape [8,7,7,6,1,1]) (six 7 7 6 6 3 1) := by
  have E := six_join (w:=[8,7,7,6,1,1]) sixNode60x494 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion60x161
  exact E

private theorem sixNode60x496 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 8 8 5 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x495 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion60x156
  exact E

private theorem sixNode60x497 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 10 10 7 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x496 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x154 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 12 12 9 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x497 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x498 : Both (rowsShape [9,7,7,6,6,1]) (six 8 8 8 4 4 4) := by
  have E := six_join (w:=[9,7,7,6,6,1]) sixNode60x400 sixAtom6_6x4_4_4 (by decide) sixMotion60x140
  exact E

private theorem sixNode60x499 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 11 11 5 5 5) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x498 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion60x141
  exact E

private theorem sixNode60x500 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 6 6 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x499 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x155 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x500 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x162 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x501 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion60x162
  exact E

private theorem sixMotion60x163 : ([6,4,2]++[4,4,1]).Perm [6,5,4,4,1,1] ∨ ConjugateTable ([6,4,2]++[4,4,1]) [6,5,4,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x502 : Both (rowsShape [6,5,4,4,1,1]) (six 5 5 5 2 2 2) := by
  have E := six_join (w:=[6,5,4,4,1,1]) sixNode60x501 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x163
  exact E

private theorem sixMotion60x164 : ([6,5,4,4,1,1]++[4,4,1]).Perm [9,6,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,1,1]++[4,4,1]) [9,6,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x503 : Both (rowsShape [9,6,6,6,2,1]) (six 7 7 7 3 3 3) := by
  have E := six_join (w:=[9,6,6,6,2,1]) sixNode60x502 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x164
  exact E

private theorem sixMotion60x165 : ([9,6,6,6,2,1]++[5,3,1]).Perm [9,6,6,6,5,3,2,1,1] ∨ ConjugateTable ([9,6,6,6,2,1]++[5,3,1]) [9,6,6,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x504 : Both (rowsShape [9,6,6,6,5,3,2,1,1]) (six 9 9 9 4 4 4) := by
  have E := six_join (w:=[9,6,6,6,5,3,2,1,1]) sixNode60x503 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion60x165
  exact E

private theorem sixMotion60x166 : ([9,6,6,6,5,3,2,1,1]++[5,4,1]).Perm [12,9,8,7,6,4,1,1,1] ∨ ConjugateTable ([9,6,6,6,5,3,2,1,1]++[5,4,1]) [12,9,8,7,6,4,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x505 : Both (rowsShape [12,9,8,7,6,4,1,1,1]) (six 11 11 11 6 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,4,1,1,1]) sixNode60x504 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x166
  exact E

private theorem sixMotion60x167 : ([12,9,8,7,6,4,1,1,1]++[6,3,2]).Perm (finiteSourceRows 50) ∨ ConjugateTable ([12,9,8,7,6,4,1,1,1]++[6,3,2]) (finiteSourceRows 50) :=
  by decide +kernel

private theorem sixPath60x156 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x505 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x167
  exact E

private theorem sixMotion60x168 : ([4,3,2]++[5,4]).Perm [5,4,4,3,2] ∨ ConjugateTable ([4,3,2]++[5,4]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x506 : Both (rowsShape [5,4,4,3,2]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4x3_3_3 (by decide) sixMotion60x168
  exact E

private theorem sixMotion60x169 : ([5,4,4,3,2]++[4,4,1]).Perm [8,7,6,5,1] ∨ ConjugateTable ([5,4,4,3,2]++[4,4,1]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x507 : Both (rowsShape [8,7,6,5,1]) (six 7 7 7 2 2 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode60x506 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x169
  exact E

private theorem sixNode60x508 : Both (rowsShape [8,7,6,6,5,3,1,1,1]) (six 9 9 9 4 4 3) := by
  have E := six_join (w:=[8,7,6,6,5,3,1,1,1]) sixNode60x507 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x77
  exact E

private theorem sixNode60x509 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 11 11 6 6 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x508 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x70
  exact E

private theorem sixPath60x157 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x509 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x170 : ([4,3,1,1]++[3,3]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,1,1]++[3,3]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x510 : Both (rowsShape [6,4,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion60x170
  exact E

private theorem sixMotion60x171 : ([6,4,4,1]++[4,4,1]).Perm [7,5,5,5,1,1] ∨ ConjugateTable ([6,4,4,1]++[4,4,1]) [7,5,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x511 : Both (rowsShape [7,5,5,5,1,1]) (six 6 6 6 2 2 2) := by
  have E := six_join (w:=[7,5,5,5,1,1]) sixNode60x510 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x171
  exact E

private theorem sixNode60x512 : Both (rowsShape [9,7,7,7,4,1,1]) (six 8 8 8 4 4 4) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x511 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x50
  exact E

private theorem sixNode60x513 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 11 11 7 4 4) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x512 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x514 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 8 5 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x513 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x158 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x514 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x172 : ([3,3,2,1]++[3,1,1]).Perm [7,4,3] ∨ ConjugateTable ([3,3,2,1]++[3,1,1]) [7,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x515 : Both (rowsShape [7,4,3]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[7,4,3]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x172
  exact E

private theorem sixMotion60x173 : ([7,4,3]++[4,4,1]).Perm [6,5,5,4,1,1,1] ∨ ConjugateTable ([7,4,3]++[4,4,1]) [6,5,5,4,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x516 : Both (rowsShape [6,5,5,4,1,1,1]) (six 5 5 5 3 3 2) := by
  have E := six_join (w:=[6,5,5,4,1,1,1]) sixNode60x515 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion60x173
  exact E

private theorem sixMotion60x174 : ([6,5,5,4,1,1,1]++[5,5]).Perm [9,6,6,6,5,1] ∨ ConjugateTable ([6,5,5,4,1,1,1]++[5,5]) [9,6,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x517 : Both (rowsShape [9,6,6,6,5,1]) (six 8 8 8 4 3 2) := by
  have E := six_join (w:=[9,6,6,6,5,1]) sixNode60x516 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x174
  exact E

private theorem sixNode60x518 : Both (rowsShape [9,7,7,7,6,4,1,1,1]) (six 10 10 10 6 4 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,1,1,1]) sixNode60x517 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x118
  exact E

private theorem sixNode60x519 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 8 6 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x518 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x119
  exact E

private theorem sixPath60x159 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 9 7 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x519 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x175 : ([5,4,2]++[5,5]).Perm [5,5,5,4,2] ∨ ConjugateTable ([5,4,2]++[5,5]) [5,5,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x520 : Both (rowsShape [5,5,5,4,2]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[5,5,5,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x175
  exact E

private theorem sixMotion60x176 : ([5,5,5,4,2]++[5,5,1]).Perm [8,7,6,6,5] ∨ ConjugateTable ([5,5,5,4,2]++[5,5,1]) [8,7,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x521 : Both (rowsShape [8,7,6,6,5]) (six 8 8 8 4 3 1) := by
  have E := six_join (w:=[8,7,6,6,5]) sixNode60x520 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion60x176
  exact E

private theorem sixNode60x522 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 10 6 5 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x521 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x133
  exact E

private theorem sixNode60x523 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 8 7 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x522 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x160 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 9 8 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x523 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x524 : Both (rowsShape [8,7,6,6,4,1]) (six 7 7 7 5 5 1) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode60x255 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion60x112
  exact E

private theorem sixNode60x525 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 10 6 6 1) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x524 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion60x109
  exact E

private theorem sixNode60x526 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 8 8 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x525 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x161 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 9 9 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x526 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x177 : ([4,3,2]++[3,3]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x527 : Both (rowsShape [5,5,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion60x177
  exact E

private theorem sixMotion60x178 : ([5,5,4,1]++[4,4]).Perm [6,5,5,5,2] ∨ ConjugateTable ([5,5,4,1]++[4,4]) [6,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x528 : Both (rowsShape [6,5,5,5,2]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode60x527 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x178
  exact E

private theorem sixNode60x529 : Both (rowsShape [8,7,6,6,5,1]) (six 8 8 8 5 2 2) := by
  have E := six_join (w:=[8,7,6,6,5,1]) sixNode60x528 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x149
  exact E

private theorem sixNode60x530 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 10 7 3 3) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x529 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x531 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 9 5 4) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x530 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x162 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 10 6 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x531 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x532 : Both (rowsShape [8,7,6,6,5]) (six 8 8 8 5 2 1) := by
  have E := six_join (w:=[8,7,6,6,5]) sixNode60x520 sixAtom5_5_1x3_3_3_2 (by decide) sixMotion60x176
  exact E

private theorem sixNode60x533 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 10 7 4 2) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x532 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x133
  exact E

private theorem sixNode60x534 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 9 6 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x533 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x163 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 10 7 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x534 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x535 : Both (rowsShape [8,7,6,6,5,1]) (six 8 8 8 5 3 1) := by
  have E := six_join (w:=[8,7,6,6,5,1]) sixNode60x528 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x149
  exact E

private theorem sixNode60x536 : Both (rowsShape [9,7,7,7,6,4,2,1]) (six 10 10 10 7 5 1) := by
  have E := six_join (w:=[9,7,7,7,6,4,2,1]) sixNode60x535 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x96
  exact E

private theorem sixNode60x537 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 9 7 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x536 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x90
  exact E

private theorem sixPath60x164 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 10 8 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x537 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x179 : ([7,4,3]++[4,4,2]).Perm [6,6,5,4,1,1,1] ∨ ConjugateTable ([7,4,3]++[4,4,2]) [6,6,5,4,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x538 : Both (rowsShape [6,6,5,4,1,1,1]) (six 5 5 5 4 4 1) := by
  have E := six_join (w:=[6,6,5,4,1,1,1]) sixNode60x515 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion60x179
  exact E

private theorem sixMotion60x180 : ([6,6,5,4,1,1,1]++[5,5]).Perm [9,6,6,6,5,2] ∨ ConjugateTable ([6,6,5,4,1,1,1]++[5,5]) [9,6,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x539 : Both (rowsShape [9,6,6,6,5,2]) (six 8 8 8 5 4 1) := by
  have E := six_join (w:=[9,6,6,6,5,2]) sixNode60x538 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x180
  exact E

private theorem sixNode60x540 : Both (rowsShape [9,8,7,7,6,4,1,1,1]) (six 10 10 10 7 6 1) := by
  have E := six_join (w:=[9,8,7,7,6,4,1,1,1]) sixNode60x539 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x123
  exact E

private theorem sixNode60x541 : Both (rowsShape [12,9,8,7,6,6,4,2,1]) (six 12 12 12 9 8 2) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,2,1]) sixNode60x540 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion60x124
  exact E

private theorem sixPath60x165 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 10 9 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x541 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x59
  exact E

private theorem sixMotion60x181 : ([5,4,1,1]++[5,4]).Perm [5,5,4,4,1,1] ∨ ConjugateTable ([5,4,1,1]++[5,4]) [5,5,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x542 : Both (rowsShape [5,5,4,4,1,1]) (six 5 5 5 2 2 1) := by
  have E := six_join (w:=[5,5,4,4,1,1]) sixAtom5_4_1_1x2_2_2_2_2_1 sixAtom5_4x3_3_3 (by decide) sixMotion60x181
  exact E

private theorem sixNode60x543 : Both (rowsShape [9,7,6,5,3]) (six 7 7 7 4 4 1) := by
  have E := six_join (w:=[9,7,6,5,3]) sixNode60x542 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion60x137
  exact E

private theorem sixNode60x544 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 9 6 6 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x543 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x100
  exact E

private theorem sixNode60x545 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 8 8 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x544 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x166 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 10 10 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x545 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixMotion60x182 : ([5,3,2]++[5,5]).Perm [5,5,4,3,3] ∨ ConjugateTable ([5,3,2]++[5,5]) [5,5,4,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x546 : Both (rowsShape [5,5,4,3,3]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[5,5,4,3,3]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion60x182
  exact E

private theorem sixMotion60x183 : ([5,5,4,3,3]++[5,4,1]).Perm [8,7,7,5,3] ∨ ConjugateTable ([5,5,4,3,3]++[5,4,1]) [8,7,7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x547 : Both (rowsShape [8,7,7,5,3]) (six 7 7 7 5 2 2) := by
  have E := six_join (w:=[8,7,7,5,3]) sixNode60x546 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x183
  exact E

private theorem sixMotion60x184 : ([8,7,7,5,3]++[6,2,1,1]).Perm [8,7,7,6,5,3,2,1,1] ∨ ConjugateTable ([8,7,7,5,3]++[6,2,1,1]) [8,7,7,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x548 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 9 7 3 3) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x547 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x184
  exact E

private theorem sixNode60x549 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 9 4 4) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x548 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x167 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 11 5 5) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x549 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x168 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 11 6 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x549 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x550 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 9 5 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x548 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x169 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 11 7 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x550 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x551 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 9 7 4 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x547 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x184
  exact E

private theorem sixNode60x552 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 9 6 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x551 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x170 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 11 8 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x552 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x553 : Both (rowsShape [8,7,7,5,3]) (six 7 7 7 5 3 1) := by
  have E := six_join (w:=[8,7,7,5,3]) sixNode60x546 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x183
  exact E

private theorem sixNode60x554 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 9 7 5 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x553 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x184
  exact E

private theorem sixNode60x555 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 9 7 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x554 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x171 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 11 9 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x555 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixMotion60x185 : ([4,3,2]++[3,1,1]).Perm [6,4,3,1] ∨ ConjugateTable ([4,3,2]++[3,1,1]) [6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x556 : Both (rowsShape [6,4,3,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion60x185
  exact E

private theorem sixMotion60x186 : ([6,4,3,1]++[4,4]).Perm [6,4,4,4,3,1] ∨ ConjugateTable ([6,4,3,1]++[4,4]) [6,4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x557 : Both (rowsShape [6,4,4,4,3,1]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[6,4,4,4,3,1]) sixNode60x556 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x186
  exact E

private theorem sixNode60x558 : Both (rowsShape [8,7,7,6,1,1]) (six 7 7 7 6 2 1) := by
  have E := six_join (w:=[8,7,7,6,1,1]) sixNode60x557 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x155
  exact E

private theorem sixNode60x559 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 9 8 3 2) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x558 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion60x156
  exact E

private theorem sixNode60x560 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 10 4 3) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x559 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x172 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 12 5 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x560 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion60x102
  exact E

private theorem sixPath60x173 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 12 6 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x560 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x561 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 10 5 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x559 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x174 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 12 7 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x561 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x562 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 9 8 4 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x558 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion60x156
  exact E

private theorem sixNode60x563 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 10 6 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x562 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x175 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 12 8 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x563 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x564 : Both (rowsShape [9,7,7,1]) (six 5 5 5 5 2 2) := by
  have E := six_join (w:=[9,7,7,1]) sixAtom4_3_3_1_1x2_2_2_2_2_2 sixAtom3_3_3_3x3_3_3_3 (by decide) sixMotion60x139
  exact E

private theorem sixMotion60x187 : ([9,7,7,1]++[7,4,1]).Perm [9,7,7,7,4,1,1] ∨ ConjugateTable ([9,7,7,1]++[7,4,1]) [9,7,7,7,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x565 : Both (rowsShape [9,7,7,7,4,1,1]) (six 8 8 8 8 2 2) := by
  have E := six_join (w:=[9,7,7,7,4,1,1]) sixNode60x564 sixAtom7_4_1x3_3_3_3 (by decide) sixMotion60x187
  exact E

private theorem sixNode60x566 : Both (rowsShape [9,7,7,7,6,6,4,1,1]) (six 11 11 11 11 2 2) := by
  have E := six_join (w:=[9,7,7,7,6,6,4,1,1]) sixNode60x565 sixAtom6_6x3_3_3_3 (by decide) sixMotion60x51
  exact E

private theorem sixNode60x567 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 12 12 12 12 3 3) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x566 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x52
  exact E

private theorem sixPath60x176 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 13 4 4) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x567 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x188 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x568 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion60x188
  exact E

private theorem sixMotion60x189 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x569 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode60x568 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x189
  exact E

private theorem sixMotion60x190 : ([6,5,4,4,2,1]++[4,4]).Perm [8,7,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[4,4]) [8,7,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x570 : Both (rowsShape [8,7,6,6,2,1]) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=[8,7,6,6,2,1]) sixNode60x569 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x190
  exact E

private theorem sixMotion60x191 : ([8,7,6,6,2,1]++[5,3,1]).Perm [8,7,6,6,5,3,2,1,1] ∨ ConjugateTable ([8,7,6,6,2,1]++[5,3,1]) [8,7,6,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x571 : Both (rowsShape [8,7,6,6,5,3,2,1,1]) (six 9 9 9 9 2 1) := by
  have E := six_join (w:=[8,7,6,6,5,3,2,1,1]) sixNode60x570 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion60x191
  exact E

private theorem sixNode60x572 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 11 11 11 3 2) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x571 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion60x86
  exact E

private theorem sixPath60x177 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 13 5 3) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x572 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixNode60x573 : Both (rowsShape [12,9,8,7,6,4,2,1]) (six 11 11 11 11 4 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,2,1]) sixNode60x571 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x86
  exact E

private theorem sixPath60x178 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 13 6 2) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x573 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion60x71
  exact E

private theorem sixMotion60x192 : ([4,3,3,1]++[2,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,3,1]++[2,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x574 : Both (rowsShape [6,5,3,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion60x192
  exact E

private theorem sixMotion60x193 : ([6,5,3,1]++[4,4]).Perm [6,5,4,4,3,1] ∨ ConjugateTable ([6,5,3,1]++[4,4]) [6,5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x575 : Both (rowsShape [6,5,4,4,3,1]) (six 5 5 5 5 2 1) := by
  have E := six_join (w:=[6,5,4,4,3,1]) sixNode60x574 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x193
  exact E

private theorem sixMotion60x194 : ([6,5,4,4,3,1]++[4,4]).Perm [8,7,7,6,2,1] ∨ ConjugateTable ([6,5,4,4,3,1]++[4,4]) [8,7,7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x576 : Both (rowsShape [8,7,7,6,2,1]) (six 7 7 7 7 2 1) := by
  have E := six_join (w:=[8,7,7,6,2,1]) sixNode60x575 sixAtom4_4x2_2_2_2 (by decide) sixMotion60x194
  exact E

private theorem sixMotion60x195 : ([8,7,7,6,2,1]++[5,3,1]).Perm [8,7,7,6,5,3,2,1,1] ∨ ConjugateTable ([8,7,7,6,2,1]++[5,3,1]) [8,7,7,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x577 : Both (rowsShape [8,7,7,6,5,3,2,1,1]) (six 9 9 9 9 3 1) := by
  have E := six_join (w:=[8,7,7,6,5,3,2,1,1]) sixNode60x576 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion60x195
  exact E

private theorem sixNode60x578 : Both (rowsShape [12,9,8,7,6,4,3,1]) (six 11 11 11 11 5 1) := by
  have E := six_join (w:=[12,9,8,7,6,4,3,1]) sixNode60x577 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion60x101
  exact E

private theorem sixPath60x179 : Both (rowsShape (finiteSourceRows 50)) (six 13 13 13 13 7 1) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x578 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion60x102
  exact E

private theorem sixNode60x579 : Both (rowsShape [9,7,7,7,6,4,2]) (six 11 7 6 6 6 6) := by
  have E := six_join (w:=[9,7,7,7,6,4,2]) sixNode60x7 sixAtom5_4_1x5_1_1_1_1_1 (by decide) sixMotion60x8
  exact E

private theorem sixNode60x580 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 13 9 8 8 8 8) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x579 ⟨true,sixAtom6_3_1_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x9
  exact E

private theorem sixPath60x180 : Both (rowsShape (finiteSourceRows 50)) (six 14 10 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x580 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x196 : ([5,5,1,1]++[5,1]).Perm [5,5,5,1,1,1] ∨ ConjugateTable ([5,5,1,1]++[5,1]) [5,5,5,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x581 : Both (rowsShape [5,5,5,1,1,1]) (six 7 3 3 2 2 1) := by
  have E := six_join (w:=[5,5,5,1,1,1]) sixAtom5_5_1_1x3_2_2_2_2_1 sixAtom5_1x4_1_1 (by decide) sixMotion60x196
  exact E

private theorem sixNode60x582 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 9 5 5 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x581 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x39
  exact E

private theorem sixNode60x583 : Both (rowsShape [12,9,8,7,6]) (six 11 7 7 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x582 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x584 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 13 9 9 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x583 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x181 : Both (rowsShape (finiteSourceRows 50)) (six 14 10 10 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x584 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x585 : Both (rowsShape [5,5,5,3]) (six 7 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_3x4_1_1_1 (by decide) sixMotion60x64
  exact E

private theorem sixNode60x586 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 9 5 5 5 3 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x585 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion60x42
  exact E

private theorem sixNode60x587 : Both (rowsShape [12,9,8,7,6]) (six 11 7 7 7 5 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x586 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x588 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 13 9 9 9 7 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x587 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x182 : Both (rowsShape (finiteSourceRows 50)) (six 14 10 10 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x588 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x589 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 9 5 5 5 4 2) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x198 ⟨true,sixAtom5_5_2x3_2_2_2_2_1 true⟩ (by decide) sixMotion60x39
  exact E

private theorem sixNode60x590 : Both (rowsShape [12,9,8,7,6]) (six 11 7 7 7 6 4) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x589 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x591 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 13 9 9 9 8 6) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x590 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x183 : Both (rowsShape (finiteSourceRows 50)) (six 14 10 10 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x591 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x197 : ([5,5,2]++[5,1,1]).Perm [5,5,5,2,1,1] ∨ ConjugateTable ([5,5,2]++[5,1,1]) [5,5,5,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x592 : Both (rowsShape [5,5,5,2,1,1]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[5,5,5,2,1,1]) sixAtom5_5_2x3_2_2_2_2_1 sixAtom5_1_1x3_1_1_1_1 (by decide) sixMotion60x197
  exact E

private theorem sixMotion60x198 : ([5,5,5,2,1,1]++[5,5,1]).Perm [5,5,5,5,5,2,1,1,1] ∨ ConjugateTable ([5,5,5,2,1,1]++[5,5,1]) [5,5,5,5,5,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x593 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 9 5 5 5 5 1) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x592 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion60x198
  exact E

private theorem sixNode60x594 : Both (rowsShape [12,9,8,7,6]) (six 11 7 7 7 7 3) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x593 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x595 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 13 9 9 9 9 5) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x594 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x184 : Both (rowsShape (finiteSourceRows 50)) (six 14 10 10 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x595 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x596 : Both (rowsShape [5,5,5,1,1,1]) (six 7 4 2 2 2 1) := by
  have E := six_join (w:=[5,5,5,1,1,1]) sixAtom5_5_1_1x3_2_2_2_2_1 sixAtom5_1x4_2 (by decide) sixMotion60x196
  exact E

private theorem sixNode60x597 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 9 6 4 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x596 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x39
  exact E

private theorem sixNode60x598 : Both (rowsShape [12,9,8,7,6]) (six 11 8 6 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x597 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x599 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 13 10 8 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x598 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x185 : Both (rowsShape (finiteSourceRows 50)) (six 14 11 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x599 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x199 : ([4,4,2,1,1]++[4,4,4]).Perm [8,6,5,5] ∨ ConjugateTable ([4,4,2,1,1]++[4,4,4]) [8,6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x600 : Both (rowsShape [8,6,5,5]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[8,6,5,5]) sixAtom4_4_2_1_1x2_2_2_2_2_2 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x199
  exact E

private theorem sixMotion60x200 : ([8,6,5,5]++[6]).Perm [5,5,5,5,5,3,1,1] ∨ ConjugateTable ([8,6,5,5]++[6]) [5,5,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x601 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 10 4 4 4 4 4) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x600 sixAtom6x6 (by decide) sixMotion60x200
  exact E

private theorem sixNode60x602 : Both (rowsShape [12,9,8,7,6]) (six 12 6 6 6 6 6) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x601 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x603 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 14 8 8 8 8 8) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x602 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x186 : Both (rowsShape (finiteSourceRows 50)) (six 15 9 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x603 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixNode60x604 : Both (rowsShape [5,5,5,1,1,1]) (six 8 3 2 2 2 1) := by
  have E := six_join (w:=[5,5,5,1,1,1]) sixAtom5_5_1_1x3_2_2_2_2_1 sixAtom5_1x5_1 (by decide) sixMotion60x196
  exact E

private theorem sixNode60x605 : Both (rowsShape [5,5,5,5,5,2,1,1,1]) (six 10 5 4 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,2,1,1,1]) sixNode60x604 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion60x39
  exact E

private theorem sixNode60x606 : Both (rowsShape [12,9,8,7,6]) (six 12 7 6 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x605 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion60x40
  exact E

private theorem sixNode60x607 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 14 9 8 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x606 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x187 : Both (rowsShape (finiteSourceRows 50)) (six 15 10 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x607 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

private theorem sixMotion60x201 : ([4,4,3,1]++[4,4,4]).Perm [7,6,6,5] ∨ ConjugateTable ([4,4,3,1]++[4,4,4]) [7,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x608 : Both (rowsShape [7,6,6,5]) (six 5 4 4 4 4 3) := by
  have E := six_join (w:=[7,6,6,5]) sixAtom4_4_3_1x3_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion60x201
  exact E

private theorem sixMotion60x202 : ([7,6,6,5]++[5]).Perm [5,5,5,5,5,3,1] ∨ ConjugateTable ([7,6,6,5]++[5]) [5,5,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode60x609 : Both (rowsShape [5,5,5,5,5,3,1]) (six 10 4 4 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1]) sixNode60x608 sixAtom5x5 (by decide) sixMotion60x202
  exact E

private theorem sixMotion60x203 : ([5,5,5,5,5,3,1]++[1]).Perm [5,5,5,5,5,3,1,1] ∨ ConjugateTable ([5,5,5,5,5,3,1]++[1]) [5,5,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode60x610 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 11 4 4 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode60x609 sixAtom1x1 (by decide) sixMotion60x203
  exact E

private theorem sixNode60x611 : Both (rowsShape [12,9,8,7,6]) (six 13 6 6 6 6 5) := by
  have E := six_join (w:=[12,9,8,7,6]) sixNode60x610 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion60x43
  exact E

private theorem sixNode60x612 : Both (rowsShape [12,9,8,7,6,6,4,1,1]) (six 15 8 8 8 8 7) := by
  have E := six_join (w:=[12,9,8,7,6,6,4,1,1]) sixNode60x611 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion60x14
  exact E

private theorem sixPath60x188 : Both (rowsShape (finiteSourceRows 50)) (six 16 9 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 50)) sixNode60x612 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion60x10
  exact E

theorem sixEx60_valid : ∀ x ∈ sixEx60, SixLabel.valid 50 x := by
  simp only [sixEx60,List.forall_mem_cons]
  exact ⟨sixPath60x0,
    sixPath60x1,
    sixPath60x2,
    sixPath60x3,
    sixPath60x4,
    sixPath60x5,
    sixPath60x6,
    sixPath60x7,
    sixPath60x8,
    sixPath60x9,
    sixPath60x10,
    sixPath60x11,
    sixPath60x12,
    sixPath60x13,
    sixPath60x14,
    sixPath60x15,
    sixPath60x16,
    sixPath60x17,
    sixPath60x18,
    sixPath60x19,
    sixPath60x20,
    sixPath60x21,
    sixPath60x22,
    sixPath60x23,
    sixPath60x24,
    sixPath60x25,
    sixPath60x26,
    sixPath60x27,
    sixPath60x28,
    sixPath60x29,
    sixPath60x30,
    sixPath60x31,
    sixPath60x32,
    sixPath60x33,
    sixPath60x34,
    sixPath60x35,
    sixPath60x36,
    sixPath60x37,
    sixPath60x38,
    sixPath60x39,
    sixPath60x40,
    sixPath60x41,
    sixPath60x42,
    sixPath60x43,
    sixPath60x44,
    sixPath60x45,
    sixPath60x46,
    sixPath60x47,
    sixPath60x48,
    sixPath60x49,
    sixPath60x50,
    sixPath60x51,
    sixPath60x52,
    sixPath60x53,
    sixPath60x54,
    sixPath60x55,
    sixPath60x56,
    sixPath60x57,
    sixPath60x58,
    sixPath60x59,
    sixPath60x60,
    sixPath60x61,
    sixPath60x62,
    sixPath60x63,
    sixPath60x64,
    sixPath60x65,
    sixPath60x66,
    sixPath60x67,
    sixPath60x68,
    sixPath60x69,
    sixPath60x70,
    sixPath60x71,
    sixPath60x72,
    sixPath60x73,
    sixPath60x74,
    sixPath60x75,
    sixPath60x76,
    sixPath60x77,
    sixPath60x78,
    sixPath60x79,
    sixPath60x80,
    sixPath60x81,
    sixPath60x82,
    sixPath60x83,
    sixPath60x84,
    sixPath60x85,
    sixPath60x86,
    sixPath60x87,
    sixPath60x88,
    sixPath60x89,
    sixPath60x90,
    sixPath60x91,
    sixPath60x92,
    sixPath60x93,
    sixPath60x94,
    sixPath60x95,
    sixPath60x96,
    sixPath60x97,
    sixPath60x98,
    sixPath60x99,
    sixPath60x100,
    sixPath60x101,
    sixPath60x102,
    sixPath60x103,
    sixPath60x104,
    sixPath60x105,
    sixPath60x106,
    sixPath60x107,
    sixPath60x108,
    sixPath60x109,
    sixPath60x110,
    sixPath60x111,
    sixPath60x112,
    sixPath60x113,
    sixPath60x114,
    sixPath60x115,
    sixPath60x116,
    sixPath60x117,
    sixPath60x118,
    sixPath60x119,
    sixPath60x120,
    sixPath60x121,
    sixPath60x122,
    sixPath60x123,
    sixPath60x124,
    sixPath60x125,
    sixPath60x126,
    sixPath60x127,
    sixPath60x128,
    sixPath60x129,
    sixPath60x130,
    sixPath60x131,
    sixPath60x132,
    sixPath60x133,
    sixPath60x134,
    sixPath60x135,
    sixPath60x136,
    sixPath60x137,
    sixPath60x138,
    sixPath60x139,
    sixPath60x140,
    sixPath60x141,
    sixPath60x142,
    sixPath60x143,
    sixPath60x144,
    sixPath60x145,
    sixPath60x146,
    sixPath60x147,
    sixPath60x148,
    sixPath60x149,
    sixPath60x150,
    sixPath60x151,
    sixPath60x152,
    sixPath60x153,
    sixPath60x154,
    sixPath60x155,
    sixPath60x156,
    sixPath60x157,
    sixPath60x158,
    sixPath60x159,
    sixPath60x160,
    sixPath60x161,
    sixPath60x162,
    sixPath60x163,
    sixPath60x164,
    sixPath60x165,
    sixPath60x166,
    sixPath60x167,
    sixPath60x168,
    sixPath60x169,
    sixPath60x170,
    sixPath60x171,
    sixPath60x172,
    sixPath60x173,
    sixPath60x174,
    sixPath60x175,
    sixPath60x176,
    sixPath60x177,
    sixPath60x178,
    sixPath60x179,
    sixPath60x180,
    sixPath60x181,
    sixPath60x182,
    sixPath60x183,
    sixPath60x184,
    sixPath60x185,
    sixPath60x186,
    sixPath60x187,
    sixPath60x188,by simp⟩

#print axioms sixEx60_valid
end
end KiwiLean.S0047.FiniteCore
