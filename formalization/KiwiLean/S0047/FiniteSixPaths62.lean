import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion62
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixAtoms50Middle
import KiwiLean.S0047.FiniteSixAtoms56Middle
import KiwiLean.S0047.FiniteSixAtoms60Middle
import KiwiLean.S0047.FiniteSixAtoms62Low
import KiwiLean.S0047.FiniteSixAtoms62Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 62. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion62x0 : ([4,3,1]++[5,4,3]).Perm [6,5,5,3,1] ∨ ConjugateTable ([4,3,1]++[5,4,3]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x0 : Both (rowsShape [6,5,5,3,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion62x0
  exact E

private theorem sixMotion62x1 : ([6,5,5,3,1]++[5,5,2]).Perm [6,5,5,5,5,3,2,1] ∨ ConjugateTable ([6,5,5,3,1]++[5,5,2]) [6,5,5,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x1 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 6 6 5 5 5 5) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x0 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixMotion62x2 : ([6,5,5,5,5,3,2,1]++[5,4,2,1]).Perm [12,10,8,7,6,1] ∨ ConjugateTable ([6,5,5,5,5,3,2,1]++[5,4,2,1]) [12,10,8,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x2 : Both (rowsShape [12,10,8,7,6,1]) (six 8 8 7 7 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixMotion62x3 : ([12,10,8,7,6,1]++[6,4,2]).Perm [12,10,8,7,6,6,4,2,1] ∨ ConjugateTable ([12,10,8,7,6,1]++[6,4,2]) [12,10,8,7,6,6,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x3 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 10 10 9 9 9 9) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x2 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixMotion62x4 : ([12,10,8,7,6,6,4,2,1]++[3,2,1]).Perm (finiteSourceRows 52) ∨ ConjugateTable ([12,10,8,7,6,6,4,2,1]++[3,2,1]) (finiteSourceRows 52) :=
  by decide +kernel

private theorem sixPath62x0 : Both (rowsShape (finiteSourceRows 52)) (six 11 11 10 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x5 : ([5,4,2]++[5,3,1]).Perm [6,5,4,3,2] ∨ ConjugateTable ([5,4,2]++[5,3,1]) [6,5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x4 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion62x5
  exact E

private theorem sixMotion62x6 : ([6,5,4,3,2]++[5,5,1,1]).Perm [6,5,5,5,4,3,2,1,1] ∨ ConjugateTable ([6,5,4,3,2]++[5,5,1,1]) [6,5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x5 : Both (rowsShape [6,5,5,5,4,3,2,1,1]) (six 6 6 6 5 5 4) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1,1]) sixNode62x4 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion62x6
  exact E

private theorem sixMotion62x7 : ([6,5,5,5,4,3,2,1,1]++[5,5,2]).Perm [12,10,8,7,6,1] ∨ ConjugateTable ([6,5,5,5,4,3,2,1,1]++[5,5,2]) [12,10,8,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x6 : Both (rowsShape [12,10,8,7,6,1]) (six 8 8 8 7 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x5 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x7
  exact E

private theorem sixNode62x7 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 10 10 10 9 9 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x6 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x1 : Both (rowsShape (finiteSourceRows 52)) (six 11 11 11 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x8 : ([5,3,3,1]++[4,4]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,3,3,1]++[4,4]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x8 : Both (rowsShape [6,5,5,3,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom4_4x2_2_2_2 (by decide) sixMotion62x8
  exact E

private theorem sixNode62x9 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 6 6 6 6 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x8 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x10 : Both (rowsShape [12,10,8,7,6,1]) (six 8 8 8 8 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x9 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x11 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 10 10 10 10 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x10 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x2 : Both (rowsShape (finiteSourceRows 52)) (six 11 11 11 11 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x9 : ([5,3,2]++[5,4,1]).Perm [6,5,4,3,2] ∨ ConjugateTable ([5,3,2]++[5,4,1]) [6,5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x12 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x9
  exact E

private theorem sixNode62x13 : Both (rowsShape [6,5,5,5,4,3,2,1,1]) (six 6 6 6 6 5 3) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1,1]) sixNode62x12 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion62x6
  exact E

private theorem sixNode62x14 : Both (rowsShape [12,10,8,7,6,1]) (six 8 8 8 8 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x13 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x7
  exact E

private theorem sixNode62x15 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 10 10 10 10 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x14 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x3 : Both (rowsShape (finiteSourceRows 52)) (six 11 11 11 11 10 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x10 : ([5,4,2]++[5,4,1]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x16 : Both (rowsShape [5,5,4,4,2,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x10
  exact E

private theorem sixMotion62x11 : ([5,5,4,4,2,1]++[4,4,4]).Perm [9,8,7,7,2] ∨ ConjugateTable ([5,5,4,4,2,1]++[4,4,4]) [9,8,7,7,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x17 : Both (rowsShape [9,8,7,7,2]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[9,8,7,7,2]) sixNode62x16 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x11
  exact E

private theorem sixMotion62x12 : ([9,8,7,7,2]++[6,3,2]).Perm [9,8,7,7,6,3,2,2] ∨ ConjugateTable ([9,8,7,7,2]++[6,3,2]) [9,8,7,7,6,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x18 : Both (rowsShape [9,8,7,7,6,3,2,2]) (six 8 8 8 8 8 4) := by
  have E := six_join (w:=[9,8,7,7,6,3,2,2]) sixNode62x17 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x12
  exact E

private theorem sixMotion62x13 : ([9,8,7,7,6,3,2,2]++[6,4,1,1]).Perm [12,10,8,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,3,2,2]++[6,4,1,1]) [12,10,8,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x19 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 10 10 10 10 10 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x18 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion62x13
  exact E

private theorem sixPath62x4 : Both (rowsShape (finiteSourceRows 52)) (six 11 11 11 11 11 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x14 : ([4,4,2,2]++[1]).Perm [5,4,2,2] ∨ ConjugateTable ([4,4,2,2]++[1]) [5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x20 : Both (rowsShape [5,4,2,2]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[5,4,2,2]) sixAtom4_4_2_2x2_2_2_2_2_2 sixAtom1x1 (by decide) sixMotion62x14
  exact E

private theorem sixMotion62x15 : ([5,4,2,2]++[1]).Perm [5,4,2,2,1] ∨ ConjugateTable ([5,4,2,2]++[1]) [5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x21 : Both (rowsShape [5,4,2,2,1]) (six 4 2 2 2 2 2) := by
  have E := six_join (w:=[5,4,2,2,1]) sixNode62x20 sixAtom1x1 (by decide) sixMotion62x15
  exact E

private theorem sixMotion62x16 : ([5,4,2,2,1]++[4,4,4]).Perm [8,7,5,5,1] ∨ ConjugateTable ([5,4,2,2,1]++[4,4,4]) [8,7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x22 : Both (rowsShape [8,7,5,5,1]) (six 6 4 4 4 4 4) := by
  have E := six_join (w:=[8,7,5,5,1]) sixNode62x21 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x16
  exact E

private theorem sixMotion62x17 : ([8,7,5,5,1]++[5,4,3]).Perm [8,7,7,6,5,2,2,1] ∨ ConjugateTable ([8,7,5,5,1]++[5,4,3]) [8,7,7,6,5,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x23 : Both (rowsShape [8,7,7,6,5,2,2,1]) (six 8 6 6 6 6 6) := by
  have E := six_join (w:=[8,7,7,6,5,2,2,1]) sixNode62x22 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion62x17
  exact E

private theorem sixMotion62x18 : ([8,7,7,6,5,2,2,1]++[5,3,3,1]).Perm [12,10,8,6,6,4,3,1] ∨ ConjugateTable ([8,7,7,6,5,2,2,1]++[5,3,3,1]) [12,10,8,6,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x24 : Both (rowsShape [12,10,8,6,6,4,3,1]) (six 10 8 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,6,6,4,3,1]) sixNode62x23 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion62x18
  exact E

private theorem sixMotion62x19 : ([12,10,8,6,6,4,3,1]++[7,2,2,1]).Perm (finiteSourceRows 52) ∨ ConjugateTable ([12,10,8,6,6,4,3,1]++[7,2,2,1]) (finiteSourceRows 52) :=
  by decide +kernel

private theorem sixPath62x5 : Both (rowsShape (finiteSourceRows 52)) (six 12 10 10 10 10 10) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x24 sixAtom7_2_2_1x2_2_2_2_2_2 (by decide) sixMotion62x19
  exact E

private theorem sixMotion62x20 : ([5,3,1]++[4,4,3]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,3,1]++[4,4,3]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x25 : Both (rowsShape [6,5,5,3,1]) (six 5 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion62x20
  exact E

private theorem sixNode62x26 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 6 5 5 5 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x25 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x27 : Both (rowsShape [12,10,8,7,6,1]) (six 9 8 7 7 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x26 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x28 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 10 9 9 9 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x27 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x6 : Both (rowsShape (finiteSourceRows 52)) (six 12 11 10 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x21 : ([4,3,3]++[5,4,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([4,3,3]++[5,4,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x29 : Both (rowsShape [6,5,5,3,1]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x21
  exact E

private theorem sixNode62x30 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 6 6 5 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x29 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x31 : Both (rowsShape [12,10,8,7,6,1]) (six 9 8 8 7 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x30 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x32 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 10 10 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x31 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x7 : Both (rowsShape (finiteSourceRows 52)) (six 12 11 11 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x33 : Both (rowsShape [6,5,5,3,1]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x21
  exact E

private theorem sixNode62x34 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 6 6 5 5 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x33 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x35 : Both (rowsShape [12,10,8,7,6,1]) (six 9 8 8 7 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x34 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x36 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 10 10 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x35 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x8 : Both (rowsShape (finiteSourceRows 52)) (six 12 11 11 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x22 : ([5,3,3]++[4,4,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,3,3]++[4,4,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x37 : Both (rowsShape [6,5,5,3,1]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3x3_2_2_2_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion62x22
  exact E

private theorem sixNode62x38 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 6 6 6 4 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x37 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x39 : Both (rowsShape [12,10,8,7,6,1]) (six 9 8 8 8 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x38 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x40 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 10 10 10 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x39 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x9 : Both (rowsShape (finiteSourceRows 52)) (six 12 11 11 11 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x23 : ([6,3,3]++[4,4,1]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,3,3]++[4,4,1]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x41 : Both (rowsShape [6,5,5,3,1,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_3_3x3_2_2_2_2_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion62x23
  exact E

private theorem sixMotion62x24 : ([6,5,5,3,1,1]++[5,4,2]).Perm [6,5,5,5,4,3,2,1,1] ∨ ConjugateTable ([6,5,5,3,1,1]++[5,4,2]) [6,5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x42 : Both (rowsShape [6,5,5,5,4,3,2,1,1]) (six 7 6 6 6 5 2) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1,1]) sixNode62x41 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x24
  exact E

private theorem sixNode62x43 : Both (rowsShape [12,10,8,7,6,1]) (six 9 8 8 8 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x42 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x7
  exact E

private theorem sixNode62x44 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 10 10 10 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x43 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x10 : Both (rowsShape (finiteSourceRows 52)) (six 12 11 11 11 10 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x25 : ([6,3,3]++[5,4,1]).Perm [6,5,5,3,2,1] ∨ ConjugateTable ([6,3,3]++[5,4,1]) [6,5,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x45 : Both (rowsShape [6,5,5,3,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,3,2,1]) sixAtom6_3_3x3_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x25
  exact E

private theorem sixMotion62x26 : ([6,5,5,3,2,1]++[5,4,1]).Perm [6,5,5,5,4,3,2,1,1] ∨ ConjugateTable ([6,5,5,3,2,1]++[5,4,1]) [6,5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x46 : Both (rowsShape [6,5,5,5,4,3,2,1,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[6,5,5,5,4,3,2,1,1]) sixNode62x45 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x26
  exact E

private theorem sixNode62x47 : Both (rowsShape [12,10,8,7,6,1]) (six 9 8 8 8 8 3) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x46 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x7
  exact E

private theorem sixNode62x48 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 10 10 10 10 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x47 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x11 : Both (rowsShape (finiteSourceRows 52)) (six 12 11 11 11 11 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x49 : Both (rowsShape [6,5,5,3,1]) (six 5 5 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x21
  exact E

private theorem sixNode62x50 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 5 5 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x49 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x51 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 7 7 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x50 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x52 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 9 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x51 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x12 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x53 : Both (rowsShape [6,5,5,3,1]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x21
  exact E

private theorem sixNode62x54 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 5 5 5 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x53 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x55 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 7 7 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x54 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x56 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 9 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x55 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x13 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x57 : Both (rowsShape [6,5,5,3,1]) (six 5 5 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3x3_3_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x22
  exact E

private theorem sixNode62x58 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 6 4 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x57 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x59 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 8 6 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x58 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x60 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 10 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x59 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x14 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 11 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x61 : Both (rowsShape [6,5,5,3,1]) (six 5 5 4 3 2 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3x3_3_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion62x22
  exact E

private theorem sixNode62x62 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 6 5 4 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x61 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x63 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 8 7 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x62 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x64 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 10 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x63 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x15 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 11 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x27 : ([3,3,2,1]++[3,3,3,2]).Perm [8,7,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3,2]) [8,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x65 : Both (rowsShape [8,7,5]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[8,7,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3_2x2_2_2_2_2_1 (by decide) sixMotion62x27
  exact E

private theorem sixMotion62x28 : ([8,7,5]++[6,5,1]).Perm [6,5,5,5,5,3,2,1] ∨ ConjugateTable ([8,7,5]++[6,5,1]) [6,5,5,5,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x66 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 6 5 5 2) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x65 sixAtom6_5_1x3_3_2_2_2 (by decide) sixMotion62x28
  exact E

private theorem sixNode62x67 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 8 7 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x66 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x68 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 10 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x67 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x16 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 11 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x29 : ([4,2,2]++[3,2,1]).Perm [6,5,2,1] ∨ ConjugateTable ([4,2,2]++[3,2,1]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x69 : Both (rowsShape [6,5,2,1]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x29
  exact E

private theorem sixMotion62x30 : ([6,5,2,1]++[4,4,4]).Perm [7,6,5,5,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4,4]) [7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x70 : Both (rowsShape [7,6,5,5,2,1]) (six 5 5 4 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,2,1]) sixNode62x69 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x30
  exact E

private theorem sixMotion62x31 : ([7,6,5,5,2,1]++[4,4,4]).Perm [9,8,7,7,4,2,1] ∨ ConjugateTable ([7,6,5,5,2,1]++[4,4,4]) [9,8,7,7,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x71 : Both (rowsShape [9,8,7,7,4,2,1]) (six 7 7 6 6 6 6) := by
  have E := six_join (w:=[9,8,7,7,4,2,1]) sixNode62x70 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x31
  exact E

private theorem sixMotion62x32 : ([9,8,7,7,4,2,1]++[6,6]).Perm [9,8,7,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,4,2,1]++[6,6]) [9,8,7,7,6,6,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x72 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 10 10 9 9 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x71 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x32
  exact E

private theorem sixMotion62x33 : ([9,8,7,7,6,6,4,2,1]++[3,2,1]).Perm [12,10,8,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,6,4,2,1]++[3,2,1]) [12,10,8,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x73 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 10 10 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x17 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 11 11 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x73 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x34 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x74 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x34
  exact E

private theorem sixMotion62x35 : ([6,5,3]++[3,2,1]).Perm [6,5,4,2,2,1] ∨ ConjugateTable ([6,5,3]++[3,2,1]) [6,5,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x75 : Both (rowsShape [6,5,4,2,2,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,2,2,1]) sixNode62x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x35
  exact E

private theorem sixMotion62x36 : ([6,5,4,2,2,1]++[4,4,3]).Perm [9,8,6,5,2,1] ∨ ConjugateTable ([6,5,4,2,2,1]++[4,4,3]) [9,8,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x76 : Both (rowsShape [9,8,6,5,2,1]) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=[9,8,6,5,2,1]) sixNode62x75 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion62x36
  exact E

private theorem sixMotion62x37 : ([9,8,6,5,2,1]++[5,4,1]).Perm [9,7,6,6,5,3,2,2,1] ∨ ConjugateTable ([9,8,6,5,2,1]++[5,4,1]) [9,7,6,6,5,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x77 : Both (rowsShape [9,7,6,6,5,3,2,2,1]) (six 8 8 7 7 6 5) := by
  have E := six_join (w:=[9,7,6,6,5,3,2,2,1]) sixNode62x76 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x37
  exact E

private theorem sixMotion62x38 : ([9,7,6,6,5,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,6,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,5,3,2,2,1]++[5,4,1]) [12,10,8,7,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x78 : Both (rowsShape [12,10,8,7,6,4,2,1,1]) (six 10 10 9 9 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,1,1]) sixNode62x77 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x38
  exact E

private theorem sixMotion62x39 : ([12,10,8,7,6,4,2,1,1]++[6,3,2]).Perm (finiteSourceRows 52) ∨ ConjugateTable ([12,10,8,7,6,4,2,1,1]++[6,3,2]) (finiteSourceRows 52) :=
  by decide +kernel

private theorem sixPath62x18 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 11 11 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x78 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x39
  exact E

private theorem sixMotion62x40 : ([4,3,1]++[5,4,1]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[5,4,1]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x79 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x40
  exact E

private theorem sixMotion62x41 : ([5,4,4,3,1,1]++[5,4,2]).Perm [9,7,6,5,2] ∨ ConjugateTable ([5,4,4,3,1,1]++[5,4,2]) [9,7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x80 : Both (rowsShape [9,7,6,5,2]) (six 6 6 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode62x79 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x41
  exact E

private theorem sixMotion62x42 : ([9,7,6,5,2]++[5,4,2]).Perm [8,8,6,6,5,3,2,1,1] ∨ ConjugateTable ([9,7,6,5,2]++[5,4,2]) [8,8,6,6,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x81 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 7 7 6 4) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x80 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x42
  exact E

private theorem sixMotion62x43 : ([8,8,6,6,5,3,2,1,1]++[5,4,2]).Perm [12,10,8,7,6,4,2,2] ∨ ConjugateTable ([8,8,6,6,5,3,2,1,1]++[5,4,2]) [12,10,8,7,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x82 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 9 9 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x81 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixMotion62x44 : ([12,10,8,7,6,4,2,2]++[6,3,1,1]).Perm (finiteSourceRows 52) ∨ ConjugateTable ([12,10,8,7,6,4,2,2]++[6,3,1,1]) (finiteSourceRows 52) :=
  by decide +kernel

private theorem sixPath62x19 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 11 11 10 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x82 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixNode62x83 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x40
  exact E

private theorem sixNode62x84 : Both (rowsShape [9,7,6,5,2]) (six 6 6 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode62x83 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x41
  exact E

private theorem sixNode62x85 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 7 7 7 3) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x84 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x42
  exact E

private theorem sixNode62x86 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 9 9 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x85 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x20 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 11 11 11 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x86 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x45 : ([5,4,3]++[4,3,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,4,3]++[4,3,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x87 : Both (rowsShape [6,5,5,3,1]) (six 5 5 5 2 2 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x3_3_3_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion62x45
  exact E

private theorem sixNode62x88 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 7 4 4 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x87 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x89 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 9 6 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x88 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x90 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 11 8 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x89 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x21 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x91 : Both (rowsShape [6,5,5,3,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x3_3_3_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion62x45
  exact E

private theorem sixNode62x92 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 7 5 3 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x91 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x93 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 9 7 5 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x92 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x94 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 11 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x93 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x22 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x95 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 7 7 7 5 4 2) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x65 sixAtom6_5_1x3_3_3_2_1 (by decide) sixMotion62x28
  exact E

private theorem sixNode62x96 : Both (rowsShape [12,10,8,7,6,1]) (six 9 9 9 7 6 4) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x95 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x97 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 11 9 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x96 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x23 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x97 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x46 : ([5,4,2]++[5,3,1]).Perm [5,5,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[5,3,1]) [5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x98 : Both (rowsShape [5,5,4,3,2,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[5,5,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion62x46
  exact E

private theorem sixMotion62x47 : ([5,5,4,3,2,1]++[4,4,1]).Perm [9,7,6,5,2] ∨ ConjugateTable ([5,5,4,3,2,1]++[4,4,1]) [9,7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x99 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode62x98 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x47
  exact E

private theorem sixNode62x100 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 8 6 6 4) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x99 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x42
  exact E

private theorem sixNode62x101 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 8 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x100 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x24 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x101 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x48 : ([4,3,2,2]++[2,1]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,2]++[2,1]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x102 : Both (rowsShape [6,5,2,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_2x2_2_2_2_2_1 sixAtom2_1x1_1_1 (by decide) sixMotion62x48
  exact E

private theorem sixNode62x103 : Both (rowsShape [7,6,5,5,2,1]) (six 5 5 5 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,2,1]) sixNode62x102 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x30
  exact E

private theorem sixNode62x104 : Both (rowsShape [9,8,7,7,4,2,1]) (six 7 7 7 6 6 5) := by
  have E := six_join (w:=[9,8,7,7,4,2,1]) sixNode62x103 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x31
  exact E

private theorem sixNode62x105 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 10 10 10 9 6 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x104 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x32
  exact E

private theorem sixNode62x106 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 11 10 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x105 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x25 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 11 8 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x49 : ([4,3,2]++[5,4,1]).Perm [5,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[5,4,1]) [5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x107 : Both (rowsShape [5,4,4,3,2,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x49
  exact E

private theorem sixMotion62x50 : ([5,4,4,3,2,1]++[5,4,1]).Perm [9,7,6,5,2] ∨ ConjugateTable ([5,4,4,3,2,1]++[5,4,1]) [9,7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x108 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode62x107 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x50
  exact E

private theorem sixNode62x109 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 8 7 5 4) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x108 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x42
  exact E

private theorem sixNode62x110 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 9 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x109 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x26 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 11 9 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x110 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x51 : ([5,4,2]++[4,3]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,4,2]++[4,3]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x111 : Both (rowsShape [5,4,4,3,2]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion62x51
  exact E

private theorem sixMotion62x52 : ([5,4,4,3,2]++[5,4,2]).Perm [8,8,6,5,2] ∨ ConjugateTable ([5,4,4,3,2]++[5,4,2]) [8,8,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x112 : Both (rowsShape [8,8,6,5,2]) (six 6 6 6 5 4 2) := by
  have E := six_join (w:=[8,8,6,5,2]) sixNode62x111 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x52
  exact E

private theorem sixMotion62x53 : ([8,8,6,5,2]++[6,3,1,1]).Perm [8,8,6,6,5,3,2,1,1] ∨ ConjugateTable ([8,8,6,5,2]++[6,3,1,1]) [8,8,6,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x113 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 8 7 6 3) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x112 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x53
  exact E

private theorem sixNode62x114 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 9 8 4) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x113 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x27 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 11 10 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x114 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixNode62x115 : Both (rowsShape [5,4,4,3,2,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x49
  exact E

private theorem sixNode62x116 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode62x115 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x50
  exact E

private theorem sixNode62x117 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 8 7 7 2) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x116 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x42
  exact E

private theorem sixNode62x118 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 9 9 3) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x117 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x28 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 11 11 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x118 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x54 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x119 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x54
  exact E

private theorem sixNode62x120 : Both (rowsShape [7,6,5,5,2,1]) (six 5 5 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,2,1]) sixNode62x119 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x30
  exact E

private theorem sixNode62x121 : Both (rowsShape [9,8,7,7,4,2,1]) (six 7 7 7 7 5 5) := by
  have E := six_join (w:=[9,8,7,7,4,2,1]) sixNode62x120 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x31
  exact E

private theorem sixNode62x122 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 10 10 10 10 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x121 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x32
  exact E

private theorem sixNode62x123 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 11 11 11 11 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x29 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 12 7 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x124 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x9
  exact E

private theorem sixMotion62x55 : ([6,5,4,3,2]++[4,4,2]).Perm [8,8,6,5,2,1] ∨ ConjugateTable ([6,5,4,3,2]++[4,4,2]) [8,8,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x125 : Both (rowsShape [8,8,6,5,2,1]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[8,8,6,5,2,1]) sixNode62x124 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion62x55
  exact E

private theorem sixMotion62x56 : ([8,8,6,5,2,1]++[5,4,1]).Perm [8,8,6,5,5,4,2,1,1] ∨ ConjugateTable ([8,8,6,5,2,1]++[5,4,1]) [8,8,6,5,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x126 : Both (rowsShape [8,8,6,5,5,4,2,1,1]) (six 8 8 8 8 4 4) := by
  have E := six_join (w:=[8,8,6,5,5,4,2,1,1]) sixNode62x125 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x56
  exact E

private theorem sixMotion62x57 : ([8,8,6,5,5,4,2,1,1]++[6,3,2]).Perm [12,10,8,7,6,4,2,2] ∨ ConjugateTable ([8,8,6,5,5,4,2,1,1]++[6,3,2]) [12,10,8,7,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x127 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 10 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x126 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x57
  exact E

private theorem sixPath62x30 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 12 8 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x127 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x58 : ([5,3,2]++[4,4]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x128 : Both (rowsShape [5,4,4,3,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x58
  exact E

private theorem sixNode62x129 : Both (rowsShape [8,8,6,5,2]) (six 6 6 6 6 3 2) := by
  have E := six_join (w:=[8,8,6,5,2]) sixNode62x128 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x52
  exact E

private theorem sixNode62x130 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 8 8 5 3) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x129 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x53
  exact E

private theorem sixNode62x131 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 10 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x130 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x31 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 12 9 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x131 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x59 : ([5,4,2]++[4,4]).Perm [5,4,4,4,2] ∨ ConjugateTable ([5,4,2]++[4,4]) [5,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x132 : Both (rowsShape [5,4,4,4,2]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x59
  exact E

private theorem sixMotion62x60 : ([5,4,4,4,2]++[5,3,2]).Perm [8,8,6,5,2] ∨ ConjugateTable ([5,4,4,4,2]++[5,3,2]) [8,8,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x133 : Both (rowsShape [8,8,6,5,2]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[8,8,6,5,2]) sixNode62x132 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x60
  exact E

private theorem sixNode62x134 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 8 8 6 2) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x133 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x53
  exact E

private theorem sixNode62x135 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 10 8 3) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x134 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x32 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 12 10 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x135 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x61 : ([5,4,2]++[5,4,1]).Perm [6,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [6,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x136 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x61
  exact E

private theorem sixMotion62x62 : ([6,5,4,4,2]++[4,4,2]).Perm [8,8,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2]++[4,4,2]) [8,8,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x137 : Both (rowsShape [8,8,6,6,2,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[8,8,6,6,2,1]) sixNode62x136 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion62x62
  exact E

private theorem sixMotion62x63 : ([8,8,6,6,2,1]++[5,3,1]).Perm [8,8,6,6,5,3,2,1,1] ∨ ConjugateTable ([8,8,6,6,2,1]++[5,3,1]) [8,8,6,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x138 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 8 8 8 8 7 1) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x137 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion62x63
  exact E

private theorem sixNode62x139 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 10 9 2) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x138 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x33 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 12 11 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x139 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x64 : ([5,5,4,4,2,1]++[5,3,2]).Perm [5,5,5,4,4,3,2,2,1] ∨ ConjugateTable ([5,5,4,4,2,1]++[5,3,2]) [5,5,5,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x140 : Both (rowsShape [5,5,5,4,4,3,2,2,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[5,5,5,4,4,3,2,2,1]) sixNode62x16 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x64
  exact E

private theorem sixMotion62x65 : ([5,5,5,4,4,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,4] ∨ ConjugateTable ([5,5,5,4,4,3,2,2,1]++[5,4,1]) [12,10,8,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x141 : Both (rowsShape [12,10,8,7,4]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[12,10,8,7,4]) sixNode62x140 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x65
  exact E

private theorem sixMotion62x66 : ([12,10,8,7,4]++[6,2,2]).Perm [12,10,8,7,6,4,2,2] ∨ ConjugateTable ([12,10,8,7,4]++[6,2,2]) [12,10,8,7,6,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x142 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 10 10 10 10 10 1) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x141 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x66
  exact E

private theorem sixPath62x34 : Both (rowsShape (finiteSourceRows 52)) (six 12 12 12 12 12 2) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x142 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixNode62x143 : Both (rowsShape [6,5,5,3,1]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion62x45
  exact E

private theorem sixNode62x144 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 8 5 5 5 5 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x143 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x145 : Both (rowsShape [12,10,8,7,6,1]) (six 10 7 7 7 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x144 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x146 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 9 9 9 9 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x145 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x35 : Both (rowsShape (finiteSourceRows 52)) (six 13 10 10 10 10 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x67 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x147 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion62x67
  exact E

private theorem sixMotion62x68 : ([6,5,4]++[5,5,1]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,4]++[5,5,1]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x148 : Both (rowsShape [6,5,5,5,4,1]) (six 7 5 4 4 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixMotion62x69 : ([6,5,5,5,4,1]++[5,5,2]).Perm [9,8,7,7,6,1] ∨ ConjugateTable ([6,5,5,5,4,1]++[5,5,2]) [9,8,7,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x149 : Both (rowsShape [9,8,7,7,6,1]) (six 9 7 6 6 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x148 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixMotion62x70 : ([9,8,7,7,6,1]++[6,4,2]).Perm [9,8,7,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,1]++[6,4,2]) [9,8,7,7,6,6,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x150 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 9 8 8 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x149 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x151 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 9 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x150 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x36 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x152 : Both (rowsShape [6,5,5,5,4,1]) (six 7 5 4 4 4 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x153 : Both (rowsShape [9,8,7,7,6,1]) (six 9 7 6 6 6 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x152 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x154 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 9 8 8 8 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x153 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x155 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 9 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x154 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x37 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x156 : Both (rowsShape [6,5,5,3,1]) (six 6 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3x4_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x22
  exact E

private theorem sixNode62x157 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 8 6 6 4 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x156 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x158 : Both (rowsShape [12,10,8,7,6,1]) (six 10 8 8 6 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x157 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x159 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 10 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x158 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x38 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 11 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x160 : Both (rowsShape [6,5,5,3,1]) (six 6 4 4 3 2 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3x4_2_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion62x22
  exact E

private theorem sixNode62x161 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 8 6 6 5 4 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x160 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x162 : Both (rowsShape [12,10,8,7,6,1]) (six 10 8 8 7 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x161 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x163 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 10 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x162 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x39 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 11 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x163 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x164 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 8 6 6 5 5 2) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x33 ⟨true,sixAtom5_5_2x3_2_2_2_2_1 true⟩ (by decide) sixMotion62x1
  exact E

private theorem sixNode62x165 : Both (rowsShape [12,10,8,7,6,1]) (six 10 8 8 7 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x164 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x166 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 10 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x165 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x40 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 11 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x166 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x71 : ([4,3,2,2,1]++[2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,2,1]++[2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x167 : Both (rowsShape [6,5,2,1]) (six 4 2 2 2 2 2) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_2_1x2_2_2_2_2_2 sixAtom2x2 (by decide) sixMotion62x71
  exact E

private theorem sixNode62x168 : Both (rowsShape [7,6,5,5,2,1]) (six 6 4 4 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,2,1]) sixNode62x167 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x30
  exact E

private theorem sixNode62x169 : Both (rowsShape [9,8,7,7,4,2,1]) (six 8 6 6 6 6 6) := by
  have E := six_join (w:=[9,8,7,7,4,2,1]) sixNode62x168 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x31
  exact E

private theorem sixNode62x170 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 9 9 9 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x169 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x32
  exact E

private theorem sixNode62x171 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 10 10 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x41 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 11 11 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x72 : ([4,3,3,1]++[4,4]).Perm [6,5,5,3] ∨ ConjugateTable ([4,3,3,1]++[4,4]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x172 : Both (rowsShape [6,5,5,3]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x72
  exact E

private theorem sixMotion62x73 : ([6,5,5,3]++[5,5,2]).Perm [6,5,5,5,5,3,2] ∨ ConjugateTable ([6,5,5,3]++[5,5,2]) [6,5,5,5,5,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x173 : Both (rowsShape [6,5,5,5,5,3,2]) (six 7 6 6 6 4 2) := by
  have E := six_join (w:=[6,5,5,5,5,3,2]) sixNode62x172 ⟨true,sixAtom5_5_2x3_2_2_2_2_1 true⟩ (by decide) sixMotion62x73
  exact E

private theorem sixMotion62x74 : ([6,5,5,5,5,3,2]++[1]).Perm [6,5,5,5,5,3,2,1] ∨ ConjugateTable ([6,5,5,5,5,3,2]++[1]) [6,5,5,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x174 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 8 6 6 6 4 2) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x173 sixAtom1x1 (by decide) sixMotion62x74
  exact E

private theorem sixNode62x175 : Both (rowsShape [12,10,8,7,6,1]) (six 10 8 8 8 6 4) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x174 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x176 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 10 10 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x175 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x42 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 11 11 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x176 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x75 : ([5,4,2]++[4,4,3]).Perm [6,6,5,4,1] ∨ ConjugateTable ([5,4,2]++[4,4,3]) [6,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x177 : Both (rowsShape [6,6,5,4,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion62x75
  exact E

private theorem sixMotion62x76 : ([6,6,5,4,1]++[5,4,2]).Perm [8,7,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,1]++[5,4,2]) [8,7,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x178 : Both (rowsShape [8,7,6,6,4,2]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,2]) sixNode62x177 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x76
  exact E

private theorem sixMotion62x77 : ([8,7,6,6,4,2]++[5,5,1]).Perm [9,8,7,7,6,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,2]++[5,5,1]) [9,8,7,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x179 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 9 8 8 8 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode62x178 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion62x77
  exact E

private theorem sixMotion62x78 : ([9,8,7,7,6,4,2,1]++[1]).Perm [9,8,7,7,6,4,2,1,1] ∨ ConjugateTable ([9,8,7,7,6,4,2,1]++[1]) [9,8,7,7,6,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x180 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 8 8 8 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x179 sixAtom1x1 (by decide) sixMotion62x78
  exact E

private theorem sixMotion62x79 : ([9,8,7,7,6,4,2,1,1]++[6,3,2]).Perm [12,10,8,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,4,2,1,1]++[6,3,2]) [12,10,8,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x181 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 10 10 9 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x180 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x43 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 11 11 10 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x182 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 9 8 8 8 8 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode62x178 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x77
  exact E

private theorem sixNode62x183 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 8 8 8 8 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x182 sixAtom1x1 (by decide) sixMotion62x78
  exact E

private theorem sixNode62x184 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 10 10 10 10 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x183 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x44 : Both (rowsShape (finiteSourceRows 52)) (six 13 11 11 11 11 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x184 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x185 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x186 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 6 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x185 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x187 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 8 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x186 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x188 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x187 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x45 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x188 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x189 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 4 4 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x3_3_2_2_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x190 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 6 6 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x189 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x191 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 8 8 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x190 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x192 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 9 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x191 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x46 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 10 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x192 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x193 : Both (rowsShape [6,5,4]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion62x67
  exact E

private theorem sixNode62x194 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x193 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x195 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 6 6 6 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x194 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x196 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 8 8 8 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x195 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x197 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 9 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x47 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 10 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x198 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 5 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x199 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 7 5 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x198 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x200 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 9 7 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x199 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x201 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 8 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x48 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x80 : ([3,3,3,3]++[3,1]).Perm [6,5,5] ∨ ConjugateTable ([3,3,3,3]++[3,1]) [6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x202 : Both (rowsShape [6,5,5]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion62x80
  exact E

private theorem sixMotion62x81 : ([6,5,5]++[5,4,1]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5]++[5,4,1]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x203 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x202 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x81
  exact E

private theorem sixNode62x204 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 7 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x203 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x205 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 9 8 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x204 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x206 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x49 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x82 : ([6,5,4]++[4,4,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,4]++[4,4,1]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x207 : Both (rowsShape [6,5,5,5,2,1]) (six 6 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x147 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x82
  exact E

private theorem sixMotion62x83 : ([6,5,5,5,2,1]++[5,4,1]).Perm [9,7,6,6,5,1] ∨ ConjugateTable ([6,5,5,5,2,1]++[5,4,1]) [9,7,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x208 : Both (rowsShape [9,7,6,6,5,1]) (six 8 7 6 5 4 4) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x207 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x83
  exact E

private theorem sixMotion62x84 : ([9,7,6,6,5,1]++[5,4,2]).Perm [9,8,7,7,6,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,5,1]++[5,4,2]) [9,8,7,7,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x209 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 8 7 6 5) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x208 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x210 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 9 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x209 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x50 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x210 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x211 : Both (rowsShape [9,7,6,6,5,1]) (six 8 7 6 5 5 3) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x207 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x212 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 8 7 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x211 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x213 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 9 9 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x212 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x51 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x213 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x85 : ([6,5,4]++[4,4,2]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,4]++[4,4,2]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x214 : Both (rowsShape [6,6,5,5,2,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode62x147 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion62x85
  exact E

private theorem sixMotion62x86 : ([6,6,5,5,2,1]++[5,4,1]).Perm [9,7,6,6,5,2] ∨ ConjugateTable ([6,6,5,5,2,1]++[5,4,1]) [9,7,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x215 : Both (rowsShape [9,7,6,6,5,2]) (six 8 7 6 6 4 4) := by
  have E := six_join (w:=[9,7,6,6,5,2]) sixNode62x214 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x86
  exact E

private theorem sixMotion62x87 : ([9,7,6,6,5,2]++[5,4,1]).Perm [9,8,7,7,6,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,5,2]++[5,4,1]) [9,8,7,7,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x216 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 8 8 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x215 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x87
  exact E

private theorem sixNode62x217 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 10 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x216 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x52 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 11 8 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x217 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x88 : ([3,3,2]++[2,2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2]++[2,2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x218 : Both (rowsShape [5,5,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x88
  exact E

private theorem sixMotion62x89 : ([5,5,2]++[4,4,3]).Perm [6,6,5,4,2] ∨ ConjugateTable ([5,5,2]++[4,4,3]) [6,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x219 : Both (rowsShape [6,6,5,4,2]) (six 5 5 4 4 3 2) := by
  have E := six_join (w:=[6,6,5,4,2]) sixNode62x218 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion62x89
  exact E

private theorem sixMotion62x90 : ([6,6,5,4,2]++[5,4,2]).Perm [8,8,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,2]++[5,4,2]) [8,8,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x220 : Both (rowsShape [8,8,6,6,4,2]) (six 7 7 6 6 5 3) := by
  have E := six_join (w:=[8,8,6,6,4,2]) sixNode62x219 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x90
  exact E

private theorem sixMotion62x91 : ([8,8,6,6,4,2]++[5,5,1]).Perm [9,8,7,7,6,4,2,2] ∨ ConjugateTable ([8,8,6,6,4,2]++[5,5,1]) [9,8,7,7,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x221 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 10 9 8 8 6 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x220 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion62x91
  exact E

private theorem sixMotion62x92 : ([9,8,7,7,6,4,2,2]++[6,3,1,1]).Perm [12,10,8,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,4,2,2]++[6,3,1,1]) [12,10,8,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x222 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 10 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x221 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x53 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 11 9 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x222 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x223 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 10 9 8 8 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x220 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x91
  exact E

private theorem sixNode62x224 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 10 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x223 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x54 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 11 10 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x224 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x93 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x225 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion62x93
  exact E

private theorem sixMotion62x94 : ([6,4,3]++[5,4,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,4,3]++[5,4,1]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x226 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode62x225 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x94
  exact E

private theorem sixMotion62x95 : ([6,5,5,4,2,1]++[5,5,1]).Perm [9,7,6,6,5,1] ∨ ConjugateTable ([6,5,5,4,2,1]++[5,5,1]) [9,7,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x227 : Both (rowsShape [9,7,6,6,5,1]) (six 8 7 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x226 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x95
  exact E

private theorem sixNode62x228 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 8 8 8 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x227 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x229 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 10 10 10 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x228 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x55 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 11 11 11 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x229 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x96 : ([3,3,3,1]++[3,3]).Perm [6,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3]) [6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x230 : Both (rowsShape [6,5,5]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion62x96
  exact E

private theorem sixNode62x231 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 6 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x230 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x81
  exact E

private theorem sixNode62x232 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 8 5 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x231 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x233 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 10 7 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x232 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x234 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 8 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x233 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x56 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x234 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x235 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 6 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x230 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x81
  exact E

private theorem sixNode62x236 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 8 5 5 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x235 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x237 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 10 7 7 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x236 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x238 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 8 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x237 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x57 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x238 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x97 : ([4,3,3,1]++[3,2]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x239 : Both (rowsShape [6,5,4,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion62x97
  exact E

private theorem sixMotion62x98 : ([6,5,4,1]++[5,5]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,4,1]++[5,5]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x240 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 6 4 2 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x239 sixAtom5_5x3_3_3_1 (by decide) sixMotion62x98
  exact E

private theorem sixNode62x241 : Both (rowsShape [9,8,7,7,6,1]) (six 9 8 8 6 4 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x240 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x242 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 10 8 6 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x241 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x243 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 9 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x242 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x58 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 10 8 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x243 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x99 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x244 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion62x99
  exact E

private theorem sixMotion62x100 : ([6,4,2]++[4,4,3]).Perm [6,6,5,4,1,1] ∨ ConjugateTable ([6,4,2]++[4,4,3]) [6,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x245 : Both (rowsShape [6,6,5,4,1,1]) (six 5 5 5 3 3 2) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode62x244 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion62x100
  exact E

private theorem sixMotion62x101 : ([6,6,5,4,1,1]++[5,4,2]).Perm [9,7,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,1,1]++[5,4,2]) [9,7,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x246 : Both (rowsShape [9,7,6,6,4,2]) (six 7 7 7 5 5 3) := by
  have E := six_join (w:=[9,7,6,6,4,2]) sixNode62x245 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x101
  exact E

private theorem sixMotion62x102 : ([9,7,6,6,4,2]++[5,5,1]).Perm [9,8,7,7,6,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,4,2]++[5,5,1]) [9,8,7,7,6,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x247 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 9 7 6 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x246 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion62x102
  exact E

private theorem sixNode62x248 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 9 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x247 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x59 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 10 9 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x248 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x103 : ([3,3,2,2,1]++[1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,2,1]++[1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x249 : Both (rowsShape [6,4,2]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion62x103
  exact E

private theorem sixNode62x250 : Both (rowsShape [6,6,5,4,1,1]) (six 5 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode62x249 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion62x100
  exact E

private theorem sixNode62x251 : Both (rowsShape [9,7,6,6,4,2]) (six 7 6 6 6 6 3) := by
  have E := six_join (w:=[9,7,6,6,4,2]) sixNode62x250 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x101
  exact E

private theorem sixNode62x252 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 9 7 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x251 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion62x102
  exact E

private theorem sixNode62x253 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 9 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x252 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x60 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x253 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x104 : ([4,3,3]++[2,2]).Perm [5,5,3,1] ∨ ConjugateTable ([4,3,3]++[2,2]) [5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x254 : Both (rowsShape [5,5,3,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x104
  exact E

private theorem sixMotion62x105 : ([5,5,3,1]++[5,5,2]).Perm [7,6,5,4,4] ∨ ConjugateTable ([5,5,3,1]++[5,5,2]) [7,6,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x255 : Both (rowsShape [7,6,5,4,4]) (six 6 5 5 4 3 3) := by
  have E := six_join (w:=[7,6,5,4,4]) sixNode62x254 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x105
  exact E

private theorem sixMotion62x106 : ([7,6,5,4,4]++[5,4,2,1]).Perm [9,8,7,7,4,2,1] ∨ ConjugateTable ([7,6,5,4,4]++[5,4,2,1]) [9,8,7,7,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x256 : Both (rowsShape [9,8,7,7,4,2,1]) (six 8 7 7 6 5 5) := by
  have E := six_join (w:=[9,8,7,7,4,2,1]) sixNode62x255 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x106
  exact E

private theorem sixNode62x257 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 10 10 9 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x256 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x32
  exact E

private theorem sixNode62x258 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 10 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x257 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x61 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 11 7 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x258 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x107 : ([4,3,3]++[3,2,1]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,3]++[3,2,1]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x259 : Both (rowsShape [6,5,4,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x107
  exact E

private theorem sixMotion62x108 : ([6,5,4,1]++[4,4]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,4,1]++[4,4]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x260 : Both (rowsShape [6,5,5,5,2,1]) (six 6 5 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x259 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x108
  exact E

private theorem sixNode62x261 : Both (rowsShape [9,7,6,6,5,1]) (six 8 7 7 6 3 3) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x260 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x262 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 9 8 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x261 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x263 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 10 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x262 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x62 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 11 8 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x263 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x109 : ([5,4,2]++[1]).Perm [5,4,2,1] ∨ ConjugateTable ([5,4,2]++[1]) [5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x264 : Both (rowsShape [5,4,2,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion62x109
  exact E

private theorem sixMotion62x110 : ([5,4,2,1]++[5,3,3]).Perm [7,6,5,3,2] ∨ ConjugateTable ([5,4,2,1]++[5,3,3]) [7,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x265 : Both (rowsShape [7,6,5,3,2]) (six 5 4 4 4 4 2) := by
  have E := six_join (w:=[7,6,5,3,2]) sixNode62x264 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion62x110
  exact E

private theorem sixMotion62x111 : ([7,6,5,3,2]++[5,4,2]).Perm [8,8,6,5,4,2,1] ∨ ConjugateTable ([7,6,5,3,2]++[5,4,2]) [8,8,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x266 : Both (rowsShape [8,8,6,5,4,2,1]) (six 7 6 6 6 6 3) := by
  have E := six_join (w:=[8,8,6,5,4,2,1]) sixNode62x265 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x111
  exact E

private theorem sixMotion62x112 : ([8,8,6,5,4,2,1]++[6,5]).Perm [9,8,7,7,6,4,2,2] ∨ ConjugateTable ([8,8,6,5,4,2,1]++[6,5]) [9,8,7,7,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x267 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 10 9 9 8 6 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x266 sixAtom6_5x3_3_3_2 (by decide) sixMotion62x112
  exact E

private theorem sixNode62x268 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 10 8 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x267 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x63 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 11 9 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x268 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x113 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x269 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x113
  exact E

private theorem sixMotion62x114 : ([6,5,2]++[5,5,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,2]++[5,5,1]) [6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x270 : Both (rowsShape [6,5,5,5,2,1]) (six 6 5 5 4 3 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x269 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x114
  exact E

private theorem sixNode62x271 : Both (rowsShape [9,7,6,6,5,1]) (six 8 7 7 6 5 1) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x270 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x272 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 9 8 7 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x271 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x273 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 10 9 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x272 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x64 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 11 10 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x273 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x115 : ([5,4,1]++[5,4,1]).Perm [6,4,4,4,2] ∨ ConjugateTable ([5,4,1]++[5,4,1]) [6,4,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x274 : Both (rowsShape [6,4,4,4,2]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[6,4,4,4,2]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x115
  exact E

private theorem sixMotion62x116 : ([6,4,4,4,2]++[4,4,2]).Perm [8,8,6,6,1,1] ∨ ConjugateTable ([6,4,4,4,2]++[4,4,2]) [8,8,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x275 : Both (rowsShape [8,8,6,6,1,1]) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=[8,8,6,6,1,1]) sixNode62x274 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion62x116
  exact E

private theorem sixMotion62x117 : ([8,8,6,6,1,1]++[5,3,2]).Perm [8,8,6,6,5,3,2,1,1] ∨ ConjugateTable ([8,8,6,6,1,1]++[5,3,2]) [8,8,6,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x276 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 9 8 8 7 7 1) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x275 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x117
  exact E

private theorem sixNode62x277 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 11 10 10 9 9 2) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x276 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x65 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 11 11 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x277 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x118 : ([4,4,3]++[3,2,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,4,3]++[3,2,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x278 : Both (rowsShape [6,5,4,2]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x118
  exact E

private theorem sixMotion62x119 : ([6,5,4,2]++[4,4]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,4,2]++[4,4]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x279 : Both (rowsShape [6,6,5,5,2,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode62x278 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x119
  exact E

private theorem sixNode62x280 : Both (rowsShape [9,7,6,6,5,2]) (six 8 7 7 7 3 3) := by
  have E := six_join (w:=[9,7,6,6,5,2]) sixNode62x279 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x86
  exact E

private theorem sixNode62x281 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 9 9 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x280 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x87
  exact E

private theorem sixNode62x282 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 11 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x281 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x66 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 12 7 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x282 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x283 : Both (rowsShape [6,5,5,5,2,1]) (six 6 5 5 5 2 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x239 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x108
  exact E

private theorem sixNode62x284 : Both (rowsShape [9,7,6,6,5,1]) (six 8 7 7 7 3 2) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x283 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x285 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 9 9 5 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x284 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x286 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 11 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x285 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x67 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 12 8 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x286 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x287 : Both (rowsShape [9,7,6,6,5,1]) (six 8 7 7 7 4 1) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x283 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x288 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 9 9 9 6 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x287 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x289 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 11 11 11 8 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x288 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x68 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 12 9 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x289 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x120 : ([5,4,2]++[5,4]).Perm [5,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4]) [5,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x290 : Both (rowsShape [5,5,4,4,2]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[5,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4x3_2_2_2 (by decide) sixMotion62x120
  exact E

private theorem sixMotion62x121 : ([5,5,4,4,2]++[5,3,2]).Perm [8,8,6,5,3] ∨ ConjugateTable ([5,5,4,4,2]++[5,3,2]) [8,8,6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x291 : Both (rowsShape [8,8,6,5,3]) (six 7 6 6 6 4 1) := by
  have E := six_join (w:=[8,8,6,5,3]) sixNode62x290 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x121
  exact E

private theorem sixMotion62x122 : ([8,8,6,5,3]++[6,2,1,1]).Perm [8,8,6,6,5,3,2,1,1] ∨ ConjugateTable ([8,8,6,5,3]++[6,2,1,1]) [8,8,6,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x292 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 9 8 8 8 6 1) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x291 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion62x122
  exact E

private theorem sixNode62x293 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 11 10 10 10 8 2) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x292 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x69 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 12 10 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x293 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixNode62x294 : Both (rowsShape [5,5,4,4,2,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixAtom5_4_2x3_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x10
  exact E

private theorem sixNode62x295 : Both (rowsShape [5,5,5,4,4,3,2,2,1]) (six 7 6 6 6 5 1) := by
  have E := six_join (w:=[5,5,5,4,4,3,2,2,1]) sixNode62x294 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x64
  exact E

private theorem sixNode62x296 : Both (rowsShape [12,10,8,7,4]) (six 9 8 8 8 7 1) := by
  have E := six_join (w:=[12,10,8,7,4]) sixNode62x295 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x65
  exact E

private theorem sixNode62x297 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 11 10 10 10 9 1) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x296 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x66
  exact E

private theorem sixPath62x70 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 12 11 2) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x297 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixMotion62x123 : ([6,5,4,4,2]++[5,4,1]).Perm [8,7,6,6,3,1] ∨ ConjugateTable ([6,5,4,4,2]++[5,4,1]) [8,7,6,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x298 : Both (rowsShape [8,7,6,6,3,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[8,7,6,6,3,1]) sixNode62x136 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x123
  exact E

private theorem sixMotion62x124 : ([8,7,6,6,3,1]++[6,4,1]).Perm [8,7,6,6,6,4,3,1,1] ∨ ConjugateTable ([8,7,6,6,3,1]++[6,4,1]) [8,7,6,6,6,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x299 : Both (rowsShape [8,7,6,6,6,4,3,1,1]) (six 9 8 8 8 8 1) := by
  have E := six_join (w:=[8,7,6,6,6,4,3,1,1]) sixNode62x298 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion62x124
  exact E

private theorem sixMotion62x125 : ([8,7,6,6,6,4,3,1,1]++[6,2,2]).Perm [12,10,8,7,6,6,2,1] ∨ ConjugateTable ([8,7,6,6,6,4,3,1,1]++[6,2,2]) [12,10,8,7,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x300 : Both (rowsShape [12,10,8,7,6,6,2,1]) (six 11 10 10 10 10 1) := by
  have E := six_join (w:=[12,10,8,7,6,6,2,1]) sixNode62x299 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x125
  exact E

private theorem sixMotion62x126 : ([12,10,8,7,6,6,2,1]++[4,3,2,1]).Perm (finiteSourceRows 52) ∨ ConjugateTable ([12,10,8,7,6,6,2,1]++[4,3,2,1]) (finiteSourceRows 52) :=
  by decide +kernel

private theorem sixPath62x71 : Both (rowsShape (finiteSourceRows 52)) (six 13 12 12 12 12 1) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x300 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion62x126
  exact E

private theorem sixNode62x301 : Both (rowsShape [6,5,5,3,1]) (six 6 6 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x4_4_1_1_1_1 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion62x45
  exact E

private theorem sixNode62x302 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 8 8 4 4 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x301 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x303 : Both (rowsShape [12,10,8,7,6,1]) (six 10 10 6 6 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x302 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x304 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x303 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x72 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x304 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x305 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x193 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x306 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 6 5 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x305 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x307 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 8 7 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x306 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x308 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 9 8 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x307 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x73 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 10 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x308 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x309 : Both (rowsShape [6,5,5]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom3_1x2_2 (by decide) sixMotion62x80
  exact E

private theorem sixNode62x310 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x309 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x81
  exact E

private theorem sixNode62x311 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 6 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x310 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x312 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 8 8 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x311 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x313 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 9 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x312 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x74 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 10 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x313 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x314 : Both (rowsShape [9,7,6,6,5,3,2,2,1]) (six 9 9 6 6 6 5) := by
  have E := six_join (w:=[9,7,6,6,5,3,2,2,1]) sixNode62x76 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion62x37
  exact E

private theorem sixNode62x315 : Both (rowsShape [12,10,8,7,6,4,2,1,1]) (six 11 11 8 8 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,1,1]) sixNode62x314 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x38
  exact E

private theorem sixPath62x75 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 10 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x315 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x39
  exact E

private theorem sixNode62x316 : Both (rowsShape [5,4,4,3,1,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion62x40
  exact E

private theorem sixNode62x317 : Both (rowsShape [9,7,6,5,2]) (six 7 7 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode62x316 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x41
  exact E

private theorem sixNode62x318 : Both (rowsShape [8,8,6,6,5,3,2,1,1]) (six 9 9 6 6 6 4) := by
  have E := six_join (w:=[8,8,6,6,5,3,2,1,1]) sixNode62x317 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x42
  exact E

private theorem sixNode62x319 : Both (rowsShape [12,10,8,7,6,4,2,2]) (six 11 11 8 8 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,2]) sixNode62x318 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x43
  exact E

private theorem sixPath62x76 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 10 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x319 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x44
  exact E

private theorem sixNode62x320 : Both (rowsShape [6,5,5]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion62x96
  exact E

private theorem sixNode62x321 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x320 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x81
  exact E

private theorem sixNode62x322 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 7 5 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x321 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x323 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 9 7 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x322 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x324 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 10 8 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x323 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x77 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x324 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x127 : ([6,5,3]++[4,4,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,3]++[4,4,1]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x325 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode62x74 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x127
  exact E

private theorem sixNode62x326 : Both (rowsShape [9,7,6,6,5,1]) (six 8 8 6 4 4 4) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x325 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion62x95
  exact E

private theorem sixNode62x327 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 8 6 6 5) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x326 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x328 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 10 8 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x327 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x78 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x328 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x128 : ([6,5,3]++[4,4,2]).Perm [6,6,5,4,2,1] ∨ ConjugateTable ([6,5,3]++[4,4,2]) [6,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x329 : Both (rowsShape [6,6,5,4,2,1]) (six 5 5 4 4 3 3) := by
  have E := six_join (w:=[6,6,5,4,2,1]) sixNode62x74 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion62x128
  exact E

private theorem sixMotion62x129 : ([6,6,5,4,2,1]++[5,5,1]).Perm [9,7,6,6,5,2] ∨ ConjugateTable ([6,6,5,4,2,1]++[5,5,1]) [9,7,6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x330 : Both (rowsShape [9,7,6,6,5,2]) (six 8 8 6 5 4 4) := by
  have E := six_join (w:=[9,7,6,6,5,2]) sixNode62x329 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion62x129
  exact E

private theorem sixNode62x331 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 8 7 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x330 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x87
  exact E

private theorem sixNode62x332 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 10 9 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x331 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x79 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 10 8 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x332 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x333 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 10 10 8 7 6 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x220 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion62x91
  exact E

private theorem sixNode62x334 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 10 9 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x333 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x80 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 10 9 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x334 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x335 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x193 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x82
  exact E

private theorem sixNode62x336 : Both (rowsShape [9,7,6,6,5,1]) (six 8 8 6 5 5 2) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x335 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x337 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 8 7 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x336 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x338 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 10 9 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x337 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x81 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x339 : Both (rowsShape [5,5,3,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[5,5,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x104
  exact E

private theorem sixNode62x340 : Both (rowsShape [7,6,5,4,4]) (six 6 6 4 4 3 3) := by
  have E := six_join (w:=[7,6,5,4,4]) sixNode62x339 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x105
  exact E

private theorem sixNode62x341 : Both (rowsShape [9,8,7,7,4,2,1]) (six 8 8 6 6 5 5) := by
  have E := six_join (w:=[9,8,7,7,4,2,1]) sixNode62x340 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x106
  exact E

private theorem sixNode62x342 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 9 9 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x341 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x32
  exact E

private theorem sixNode62x343 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 10 10 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x342 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x82 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 11 7 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x343 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x130 : ([3,3,2]++[3,3,2]).Perm [6,6,4] ∨ ConjugateTable ([3,3,2]++[3,3,2]) [6,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x344 : Both (rowsShape [6,6,4]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[6,6,4]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion62x130
  exact E

private theorem sixMotion62x131 : ([6,6,4]++[3,2,1]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,6,4]++[3,2,1]) [6,5,4,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x345 : Both (rowsShape [6,5,4,3,2,2]) (six 5 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode62x344 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x131
  exact E

private theorem sixMotion62x132 : ([6,5,4,3,2,2]++[5,4,1]).Perm [9,8,6,5,3,1] ∨ ConjugateTable ([6,5,4,3,2,2]++[5,4,1]) [9,8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x346 : Both (rowsShape [9,8,6,5,3,1]) (six 7 7 5 5 4 4) := by
  have E := six_join (w:=[9,8,6,5,3,1]) sixNode62x345 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x132
  exact E

private theorem sixMotion62x133 : ([9,8,6,5,3,1]++[5,4,1]).Perm [9,7,7,6,5,3,2,2,1] ∨ ConjugateTable ([9,8,6,5,3,1]++[5,4,1]) [9,7,7,6,5,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x347 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 7 7 5 5) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x346 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x133
  exact E

private theorem sixMotion62x134 : ([9,7,7,6,5,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,6,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,5,3,2,2,1]++[5,4,1]) [12,10,8,7,6,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x348 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 9 9 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x347 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x134
  exact E

private theorem sixMotion62x135 : ([12,10,8,7,6,4,3,1,1]++[6,2,2]).Perm (finiteSourceRows 52) ∨ ConjugateTable ([12,10,8,7,6,4,3,1,1]++[6,2,2]) (finiteSourceRows 52) :=
  by decide +kernel

private theorem sixPath62x83 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 11 8 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x348 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x349 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 9 9 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x347 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x84 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 11 9 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x349 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x136 : ([6,5,3]++[4,3,1]).Perm [6,5,4,3,3,1] ∨ ConjugateTable ([6,5,3]++[4,3,1]) [6,5,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x350 : Both (rowsShape [6,5,4,3,3,1]) (six 5 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,3,3,1]) sixNode62x74 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion62x136
  exact E

private theorem sixMotion62x137 : ([6,5,4,3,3,1]++[5,4,1]).Perm [9,7,7,5,3,1] ∨ ConjugateTable ([6,5,4,3,3,1]++[5,4,1]) [9,7,7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x351 : Both (rowsShape [9,7,7,5,3,1]) (six 7 7 5 5 4 4) := by
  have E := six_join (w:=[9,7,7,5,3,1]) sixNode62x350 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x137
  exact E

private theorem sixMotion62x138 : ([9,7,7,5,3,1]++[6,2,2]).Perm [9,7,7,6,5,3,2,2,1] ∨ ConjugateTable ([9,7,7,5,3,1]++[6,2,2]) [9,7,7,6,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x352 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 7 7 6 4) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x351 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x138
  exact E

private theorem sixNode62x353 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 9 9 8 4) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x352 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x85 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 11 10 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x353 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x354 : Both (rowsShape [9,7,7,5,3,1]) (six 7 7 5 5 5 3) := by
  have E := six_join (w:=[9,7,7,5,3,1]) sixNode62x350 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x137
  exact E

private theorem sixNode62x355 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 7 7 7 3) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x354 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x138
  exact E

private theorem sixNode62x356 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 9 9 9 3) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x355 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x86 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 11 11 11 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x356 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x139 : ([3,3,2]++[3,3]).Perm [5,5,4] ∨ ConjugateTable ([3,3,2]++[3,3]) [5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x357 : Both (rowsShape [5,5,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion62x139
  exact E

private theorem sixMotion62x140 : ([5,5,4]++[6,5,1]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([5,5,4]++[6,5,1]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x358 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 6 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x357 sixAtom6_5_1x3_3_3_1_1_1 (by decide) sixMotion62x140
  exact E

private theorem sixNode62x359 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 8 4 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x358 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x360 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 10 6 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x359 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x361 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 7 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x360 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x87 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x361 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x141 : ([6,5,5,4,2,1]++[4,4,1]).Perm [9,7,6,6,3,1] ∨ ConjugateTable ([6,5,5,4,2,1]++[4,4,1]) [9,7,6,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x362 : Both (rowsShape [9,7,6,6,3,1]) (six 7 7 6 4 4 4) := by
  have E := six_join (w:=[9,7,6,6,3,1]) sixNode62x325 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x141
  exact E

private theorem sixMotion62x142 : ([9,7,6,6,3,1]++[5,2,2]).Perm [9,7,6,6,5,3,2,2,1] ∨ ConjugateTable ([9,7,6,6,3,1]++[5,2,2]) [9,7,6,6,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x363 : Both (rowsShape [9,7,6,6,5,3,2,2,1]) (six 9 9 8 5 5 5) := by
  have E := six_join (w:=[9,7,6,6,5,3,2,2,1]) sixNode62x362 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion62x142
  exact E

private theorem sixNode62x364 : Both (rowsShape [12,10,8,7,6,4,2,1,1]) (six 11 11 10 7 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,4,2,1,1]) sixNode62x363 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x38
  exact E

private theorem sixPath62x88 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 9 8 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x364 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x39
  exact E

private theorem sixMotion62x143 : ([5,5,4]++[4,4,1]).Perm [6,5,5,5,2] ∨ ConjugateTable ([5,5,4]++[4,4,1]) [6,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x365 : Both (rowsShape [6,5,5,5,2]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode62x357 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x143
  exact E

private theorem sixMotion62x144 : ([6,5,5,5,2]++[5,4,2]).Perm [8,8,6,6,5,1] ∨ ConjugateTable ([6,5,5,5,2]++[5,4,2]) [8,8,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x366 : Both (rowsShape [8,8,6,6,5,1]) (six 8 8 7 4 4 3) := by
  have E := six_join (w:=[8,8,6,6,5,1]) sixNode62x365 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x144
  exact E

private theorem sixMotion62x145 : ([8,8,6,6,5,1]++[5,4,2]).Perm [9,8,7,7,6,4,2,2] ∨ ConjugateTable ([8,8,6,6,5,1]++[5,4,2]) [9,8,7,7,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x367 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 10 10 9 6 6 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x366 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x145
  exact E

private theorem sixNode62x368 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 8 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x367 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x89 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 9 9 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x368 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x369 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 6 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x357 sixAtom6_5_1x3_3_3_3 (by decide) sixMotion62x140
  exact E

private theorem sixNode62x370 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 8 6 3 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x369 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x371 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 10 8 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x370 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x372 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 9 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x371 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x90 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 10 7 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x372 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x146 : ([3,3,2]++[3,3,3]).Perm [6,6,5] ∨ ConjugateTable ([3,3,2]++[3,3,3]) [6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x373 : Both (rowsShape [6,6,5]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion62x146
  exact E

private theorem sixMotion62x147 : ([6,6,5]++[5,3,1]).Perm [6,6,5,5,3,1] ∨ ConjugateTable ([6,6,5]++[5,3,1]) [6,6,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x374 : Both (rowsShape [6,6,5,5,3,1]) (six 6 6 5 3 3 3) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode62x373 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion62x147
  exact E

private theorem sixMotion62x148 : ([6,6,5,5,3,1]++[5,4,1]).Perm [9,7,7,6,5,2] ∨ ConjugateTable ([6,6,5,5,3,1]++[5,4,1]) [9,7,7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x375 : Both (rowsShape [9,7,7,6,5,2]) (six 8 8 7 5 4 4) := by
  have E := six_join (w:=[9,7,7,6,5,2]) sixNode62x374 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x148
  exact E

private theorem sixMotion62x149 : ([9,7,7,6,5,2]++[5,4,1]).Perm [9,8,7,7,6,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,5,2]++[5,4,1]) [9,8,7,7,6,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x376 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 7 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x375 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x149
  exact E

private theorem sixMotion62x150 : ([9,8,7,7,6,4,3,1,1]++[6,2,2]).Perm [12,10,8,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,7,6,4,3,1,1]++[6,2,2]) [12,10,8,7,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x377 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 9 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x376 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x91 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 10 8 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x377 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x378 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 7 6 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x375 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x379 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 9 8 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x378 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x92 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 10 9 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x379 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x380 : Both (rowsShape [9,7,7,6,5,2]) (six 8 8 7 5 5 3) := by
  have E := six_join (w:=[9,7,7,6,5,2]) sixNode62x374 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x148
  exact E

private theorem sixNode62x381 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 7 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x380 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x382 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 9 9 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x381 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x93 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 10 10 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x382 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x151 : ([6,5,3]++[6,5]).Perm [5,5,5,4,4,2] ∨ ConjugateTable ([6,5,3]++[6,5]) [5,5,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x383 : Both (rowsShape [5,5,5,4,4,2]) (six 6 6 5 4 2 2) := by
  have E := six_join (w:=[5,5,5,4,4,2]) sixNode62x74 sixAtom6_5x3_3_3_2 (by decide) sixMotion62x151
  exact E

private theorem sixMotion62x152 : ([5,5,5,4,4,2]++[5,4,1]).Perm [9,8,7,7,4] ∨ ConjugateTable ([5,5,5,4,4,2]++[5,4,1]) [9,8,7,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x384 : Both (rowsShape [9,8,7,7,4]) (six 8 8 7 6 3 3) := by
  have E := six_join (w:=[9,8,7,7,4]) sixNode62x383 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x152
  exact E

private theorem sixMotion62x153 : ([9,8,7,7,4]++[6,2,1,1]).Perm [9,8,7,7,6,4,2,1,1] ∨ ConjugateTable ([9,8,7,7,4]++[6,2,1,1]) [9,8,7,7,6,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x385 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 9 8 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x384 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion62x153
  exact E

private theorem sixNode62x386 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 10 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x385 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x94 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 11 7 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x386 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x387 : Both (rowsShape [6,6,5,5,3,1]) (six 6 6 5 4 3 2) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode62x373 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion62x147
  exact E

private theorem sixNode62x388 : Both (rowsShape [9,7,7,6,5,2]) (six 8 8 7 6 4 3) := by
  have E := six_join (w:=[9,7,7,6,5,2]) sixNode62x387 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x148
  exact E

private theorem sixNode62x389 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 8 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x388 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x390 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 10 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x389 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x95 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 11 8 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x390 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x391 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 8 6 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x388 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x392 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 10 8 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x391 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x96 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 11 9 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x392 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x393 : Both (rowsShape [9,7,7,6,5,2]) (six 8 8 7 6 5 2) := by
  have E := six_join (w:=[9,7,7,6,5,2]) sixNode62x387 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x148
  exact E

private theorem sixNode62x394 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 8 7 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x393 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x395 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 10 9 2) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x394 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x97 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 11 10 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x395 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x154 : ([6,4,3]++[5,3,1]).Perm [6,5,4,3,3,1] ∨ ConjugateTable ([6,4,3]++[5,3,1]) [6,5,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x396 : Both (rowsShape [6,5,4,3,3,1]) (six 5 5 4 3 3 2) := by
  have E := six_join (w:=[6,5,4,3,3,1]) sixNode62x225 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion62x154
  exact E

private theorem sixNode62x397 : Both (rowsShape [9,7,7,5,3,1]) (six 7 7 6 5 5 2) := by
  have E := six_join (w:=[9,7,7,5,3,1]) sixNode62x396 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x137
  exact E

private theorem sixNode62x398 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 8 7 7 2) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x397 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x138
  exact E

private theorem sixNode62x399 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 10 9 9 2) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x398 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x98 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 11 11 2) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x399 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x155 : ([5,5,2]++[5,4,1]).Perm [6,5,4,4,3] ∨ ConjugateTable ([5,5,2]++[5,4,1]) [6,5,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x400 : Both (rowsShape [6,5,4,4,3]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[6,5,4,4,3]) sixNode62x218 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x155
  exact E

private theorem sixMotion62x156 : ([6,5,4,4,3]++[4,4,2]).Perm [8,8,7,6,2,1] ∨ ConjugateTable ([6,5,4,4,3]++[4,4,2]) [8,8,7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x401 : Both (rowsShape [8,8,7,6,2,1]) (six 7 7 6 6 3 3) := by
  have E := six_join (w:=[8,8,7,6,2,1]) sixNode62x400 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion62x156
  exact E

private theorem sixMotion62x157 : ([8,8,7,6,2,1]++[5,3,2]).Perm [8,8,7,6,5,3,2,2,1] ∨ ConjugateTable ([8,8,7,6,2,1]++[5,3,2]) [8,8,7,6,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x402 : Both (rowsShape [8,8,7,6,5,3,2,2,1]) (six 9 9 8 8 4 4) := by
  have E := six_join (w:=[8,8,7,6,5,3,2,2,1]) sixNode62x401 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion62x157
  exact E

private theorem sixMotion62x158 : ([8,8,7,6,5,3,2,2,1]++[5,4,1]).Perm [12,10,8,7,6,4,3,2] ∨ ConjugateTable ([8,8,7,6,5,3,2,2,1]++[5,4,1]) [12,10,8,7,6,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x403 : Both (rowsShape [12,10,8,7,6,4,3,2]) (six 11 11 10 10 5 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,2]) sixNode62x402 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x158
  exact E

private theorem sixMotion62x159 : ([12,10,8,7,6,4,3,2]++[6,2,1,1]).Perm (finiteSourceRows 52) ∨ ConjugateTable ([12,10,8,7,6,4,3,2]++[6,2,1,1]) (finiteSourceRows 52) :=
  by decide +kernel

private theorem sixPath62x99 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 12 6 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x403 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion62x159
  exact E

private theorem sixMotion62x160 : ([4,3,1]++[4,3,3]).Perm [6,5,5,2] ∨ ConjugateTable ([4,3,1]++[4,3,3]) [6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x404 : Both (rowsShape [6,5,5,2]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion62x160
  exact E

private theorem sixMotion62x161 : ([6,5,5,2]++[4,4]).Perm [6,6,5,5,3,1] ∨ ConjugateTable ([6,5,5,2]++[4,4]) [6,6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x405 : Both (rowsShape [6,6,5,5,3,1]) (six 6 6 5 5 2 2) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode62x404 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x161
  exact E

private theorem sixNode62x406 : Both (rowsShape [9,7,7,6,5,2]) (six 8 8 7 7 3 3) := by
  have E := six_join (w:=[9,7,7,6,5,2]) sixNode62x405 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x148
  exact E

private theorem sixNode62x407 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 9 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x406 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x408 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 11 6 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x407 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x100 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 12 7 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x408 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x409 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 9 5 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x406 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x410 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 11 7 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x409 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x101 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 12 8 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x410 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x411 : Both (rowsShape [9,7,7,6,5,2]) (six 8 8 7 7 4 2) := by
  have E := six_join (w:=[9,7,7,6,5,2]) sixNode62x405 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x148
  exact E

private theorem sixNode62x412 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 9 6 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x411 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x413 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 11 8 2) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x412 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x102 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 12 9 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x413 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x414 : Both (rowsShape [6,5,5,2]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[6,5,5,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion62x160
  exact E

private theorem sixNode62x415 : Both (rowsShape [6,6,5,5,3,1]) (six 6 6 5 5 3 1) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode62x414 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x161
  exact E

private theorem sixNode62x416 : Both (rowsShape [9,7,7,6,5,2]) (six 8 8 7 7 5 1) := by
  have E := six_join (w:=[9,7,7,6,5,2]) sixNode62x415 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x148
  exact E

private theorem sixNode62x417 : Both (rowsShape [9,8,7,7,6,4,3,1,1]) (six 10 10 9 9 7 1) := by
  have E := six_join (w:=[9,8,7,7,6,4,3,1,1]) sixNode62x416 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x149
  exact E

private theorem sixNode62x418 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 11 11 9 1) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x417 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x150
  exact E

private theorem sixPath62x103 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 12 10 2) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x418 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x419 : Both (rowsShape [6,5,4,4,3]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,4,3]) sixNode62x218 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x155
  exact E

private theorem sixMotion62x162 : ([6,5,4,4,3]++[5,3,2]).Perm [8,8,7,5,3,1] ∨ ConjugateTable ([6,5,4,4,3]++[5,3,2]) [8,8,7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x420 : Both (rowsShape [8,8,7,5,3,1]) (six 7 7 6 6 5 1) := by
  have E := six_join (w:=[8,8,7,5,3,1]) sixNode62x419 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x162
  exact E

private theorem sixMotion62x163 : ([8,8,7,5,3,1]++[6,2,2]).Perm [8,8,7,6,5,3,2,2,1] ∨ ConjugateTable ([8,8,7,5,3,1]++[6,2,2]) [8,8,7,6,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x421 : Both (rowsShape [8,8,7,6,5,3,2,2,1]) (six 9 9 8 8 7 1) := by
  have E := six_join (w:=[8,8,7,6,5,3,2,2,1]) sixNode62x420 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x163
  exact E

private theorem sixNode62x422 : Both (rowsShape [12,10,8,7,6,4,3,2]) (six 11 11 10 10 9 1) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,2]) sixNode62x421 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x158
  exact E

private theorem sixPath62x104 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 12 12 11 1) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x422 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion62x159
  exact E

private theorem sixMotion62x164 : ([3,3,2,1]++[3,3]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x423 : Both (rowsShape [6,5,4]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion62x164
  exact E

private theorem sixNode62x424 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 7 2 2 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x423 sixAtom5_5_1x3_3_3_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x425 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 9 4 4 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x424 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x426 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 11 6 6 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x425 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x427 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 7 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x426 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x105 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x427 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x165 : ([4,3,2]++[3,3]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x428 : Both (rowsShape [5,5,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion62x165
  exact E

private theorem sixMotion62x166 : ([5,5,4,1]++[6,5]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([5,5,4,1]++[6,5]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x429 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 7 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x428 sixAtom6_5x3_3_3_2 (by decide) sixMotion62x166
  exact E

private theorem sixNode62x430 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 9 5 3 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x429 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x431 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 11 7 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x430 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x432 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 8 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x431 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x106 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 9 7 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x432 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x433 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 6 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x423 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x82
  exact E

private theorem sixNode62x434 : Both (rowsShape [9,7,6,6,5,1]) (six 8 8 8 4 3 3) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x433 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x435 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 10 6 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x434 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x436 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 8 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x435 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x107 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 9 8 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x436 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x437 : Both (rowsShape [9,7,6,6,5,1]) (six 8 8 8 4 4 2) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x433 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x438 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 10 6 6 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x437 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x439 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 8 8 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x438 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x108 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 9 9 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x439 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x440 : Both (rowsShape [6,6,5,5,2,1]) (six 6 6 6 3 2 2) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode62x423 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion62x85
  exact E

private theorem sixNode62x441 : Both (rowsShape [9,7,6,6,5,2]) (six 8 8 8 5 3 3) := by
  have E := six_join (w:=[9,7,6,6,5,2]) sixNode62x440 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x86
  exact E

private theorem sixNode62x442 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 10 7 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x441 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x87
  exact E

private theorem sixNode62x443 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 9 6 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x442 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x109 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 10 7 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x443 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x167 : ([5,5,4,1]++[4,4]).Perm [6,5,5,5,2] ∨ ConjugateTable ([5,5,4,1]++[4,4]) [6,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x444 : Both (rowsShape [6,5,5,5,2]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode62x428 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x167
  exact E

private theorem sixNode62x445 : Both (rowsShape [8,8,6,6,5,1]) (six 8 8 8 5 3 2) := by
  have E := six_join (w:=[8,8,6,6,5,1]) sixNode62x444 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x144
  exact E

private theorem sixNode62x446 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 10 10 10 7 5 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x445 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x145
  exact E

private theorem sixNode62x447 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 9 7 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x446 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x110 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 10 8 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x447 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x448 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 6 3 2 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x423 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion62x82
  exact E

private theorem sixNode62x449 : Both (rowsShape [9,7,6,6,5,1]) (six 8 8 8 5 4 1) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x448 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x450 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 10 7 6 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x449 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x451 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 9 8 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x450 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x111 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 10 9 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x451 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x452 : Both (rowsShape [6,6,5,5,2,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode62x423 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion62x85
  exact E

private theorem sixNode62x453 : Both (rowsShape [9,7,6,6,5,2]) (six 8 8 8 5 5 1) := by
  have E := six_join (w:=[9,7,6,6,5,2]) sixNode62x452 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x86
  exact E

private theorem sixNode62x454 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 10 7 7 1) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x453 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x87
  exact E

private theorem sixNode62x455 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 9 9 2) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x454 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x112 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 10 10 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x455 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x168 : ([4,3,2]++[3,3,3]).Perm [6,6,5,1] ∨ ConjugateTable ([4,3,2]++[3,3,3]) [6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x456 : Both (rowsShape [6,6,5,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion62x168
  exact E

private theorem sixMotion62x169 : ([6,6,5,1]++[6,6]).Perm [6,5,5,5,5,4] ∨ ConjugateTable ([6,6,5,1]++[6,6]) [6,5,5,5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x457 : Both (rowsShape [6,5,5,5,5,4]) (six 7 7 7 5 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,4]) sixNode62x456 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x169
  exact E

private theorem sixMotion62x170 : ([6,5,5,5,5,4]++[5,2,1]).Perm [9,8,7,7,6,1] ∨ ConjugateTable ([6,5,5,5,5,4]++[5,2,1]) [9,8,7,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x458 : Both (rowsShape [9,8,7,7,6,1]) (six 9 9 9 7 2 2) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x457 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion62x170
  exact E

private theorem sixNode62x459 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 11 9 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x458 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x460 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 10 5 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x459 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x113 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 11 6 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x460 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x171 : ([4,3,2]++[4,4,1]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x461 : Both (rowsShape [6,5,4,3]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion62x171
  exact E

private theorem sixMotion62x172 : ([6,5,4,3]++[5,4,1]).Perm [7,6,6,5,3,1] ∨ ConjugateTable ([6,5,4,3]++[5,4,1]) [7,6,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x462 : Both (rowsShape [7,6,6,5,3,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[7,6,6,5,3,1]) sixNode62x461 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x172
  exact E

private theorem sixMotion62x173 : ([7,6,6,5,3,1]++[5,4,1]).Perm [9,7,7,6,5,3,1] ∨ ConjugateTable ([7,6,6,5,3,1]++[5,4,1]) [9,7,7,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x463 : Both (rowsShape [9,7,7,6,5,3,1]) (six 8 8 8 6 4 4) := by
  have E := six_join (w:=[9,7,7,6,5,3,1]) sixNode62x462 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x173
  exact E

private theorem sixMotion62x174 : ([9,7,7,6,5,3,1]++[5,4,1]).Perm [9,7,7,6,5,5,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,5,3,1]++[5,4,1]) [9,7,7,6,5,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x464 : Both (rowsShape [9,7,7,6,5,5,4,3,1,1]) (six 10 10 10 8 5 5) := by
  have E := six_join (w:=[9,7,7,6,5,5,4,3,1,1]) sixNode62x463 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x174
  exact E

private theorem sixMotion62x175 : ([9,7,7,6,5,5,4,3,1,1]++[2,2]).Perm [12,10,8,7,6,4,3,1,1] ∨ ConjugateTable ([9,7,7,6,5,5,4,3,1,1]++[2,2]) [12,10,8,7,6,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x465 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 9 5 5) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x464 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x175
  exact E

private theorem sixPath62x114 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 11 7 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x465 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x176 : ([9,7,7,6,5,3,1]++[2,2]).Perm [9,7,7,6,5,3,2,2,1] ∨ ConjugateTable ([9,7,7,6,5,3,1]++[2,2]) [9,7,7,6,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x466 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 7 4 4) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x463 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x176
  exact E

private theorem sixNode62x467 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 9 6 4) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x466 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x115 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 11 8 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x467 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x177 : ([6,5,2]++[5,3,1]).Perm [6,5,4,3,3,1] ∨ ConjugateTable ([6,5,2]++[5,3,1]) [6,5,4,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x468 : Both (rowsShape [6,5,4,3,3,1]) (six 5 5 5 3 2 2) := by
  have E := six_join (w:=[6,5,4,3,3,1]) sixNode62x269 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion62x177
  exact E

private theorem sixNode62x469 : Both (rowsShape [9,7,7,5,3,1]) (six 7 7 7 5 3 3) := by
  have E := six_join (w:=[9,7,7,5,3,1]) sixNode62x468 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x137
  exact E

private theorem sixNode62x470 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 7 5 3) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x469 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x138
  exact E

private theorem sixNode62x471 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 9 7 3) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x470 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x116 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 11 9 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x471 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x472 : Both (rowsShape [9,7,7,5,3,1]) (six 7 7 7 5 4 2) := by
  have E := six_join (w:=[9,7,7,5,3,1]) sixNode62x468 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x137
  exact E

private theorem sixNode62x473 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 7 6 2) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x472 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x138
  exact E

private theorem sixNode62x474 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 9 8 2) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x473 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x117 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 11 10 2) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x474 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x178 : ([6,4,2]++[5,4,1]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,4,2]++[5,4,1]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x475 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode62x244 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x178
  exact E

private theorem sixMotion62x179 : ([6,5,4,4,2,1]++[5,3,2]).Perm [9,8,6,5,3,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[5,3,2]) [9,8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x476 : Both (rowsShape [9,8,6,5,3,1]) (six 7 7 7 5 5 1) := by
  have E := six_join (w:=[9,8,6,5,3,1]) sixNode62x475 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x179
  exact E

private theorem sixNode62x477 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 7 7 1) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x476 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x133
  exact E

private theorem sixNode62x478 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 9 9 1) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x477 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x118 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 11 11 1) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x478 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x180 : ([4,3,2]++[4,3,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x479 : Both (rowsShape [6,5,4,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion62x180
  exact E

private theorem sixNode62x480 : Both (rowsShape [6,6,5,5,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode62x479 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x119
  exact E

private theorem sixNode62x481 : Both (rowsShape [9,7,6,6,5,2]) (six 8 8 8 7 2 2) := by
  have E := six_join (w:=[9,7,6,6,5,2]) sixNode62x480 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x86
  exact E

private theorem sixNode62x482 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 10 10 10 9 3 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x481 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x87
  exact E

private theorem sixNode62x483 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 11 5 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x482 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x119 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 12 6 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x483 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x484 : Both (rowsShape [6,5,4,3]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion62x171
  exact E

private theorem sixNode62x485 : Both (rowsShape [7,6,6,5,3,1]) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=[7,6,6,5,3,1]) sixNode62x484 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x172
  exact E

private theorem sixNode62x486 : Both (rowsShape [9,7,7,6,5,3,1]) (six 8 8 8 7 4 3) := by
  have E := six_join (w:=[9,7,7,6,5,3,1]) sixNode62x485 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x173
  exact E

private theorem sixNode62x487 : Both (rowsShape [9,7,7,6,5,5,4,3,1,1]) (six 10 10 10 9 5 4) := by
  have E := six_join (w:=[9,7,7,6,5,5,4,3,1,1]) sixNode62x486 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x174
  exact E

private theorem sixNode62x488 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 10 5 4) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x487 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x175
  exact E

private theorem sixPath62x120 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 12 7 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x488 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x489 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 8 4 3) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x486 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x176
  exact E

private theorem sixNode62x490 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 10 6 3) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x489 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x121 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 12 8 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x490 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x491 : Both (rowsShape [6,5,4,3,3,1]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,4,3,3,1]) sixNode62x269 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion62x177
  exact E

private theorem sixNode62x492 : Both (rowsShape [9,7,7,5,3,1]) (six 7 7 7 6 3 2) := by
  have E := six_join (w:=[9,7,7,5,3,1]) sixNode62x491 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x137
  exact E

private theorem sixNode62x493 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 8 5 2) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x492 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x138
  exact E

private theorem sixNode62x494 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 10 7 2) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x493 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x122 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 12 9 2) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x494 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x495 : Both (rowsShape [9,7,7,5,3,1]) (six 7 7 7 6 4 1) := by
  have E := six_join (w:=[9,7,7,5,3,1]) sixNode62x491 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x137
  exact E

private theorem sixNode62x496 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 8 6 1) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x495 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x138
  exact E

private theorem sixNode62x497 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 10 8 1) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x496 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x123 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 12 10 1) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x497 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x181 : ([5,3,2]++[4,3,1]).Perm [6,5,4,2,1] ∨ ConjugateTable ([5,3,2]++[4,3,1]) [6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x498 : Both (rowsShape [6,5,4,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion62x181
  exact E

private theorem sixMotion62x182 : ([6,5,4,2,1]++[4,4]).Perm [7,6,5,5,2,1] ∨ ConjugateTable ([6,5,4,2,1]++[4,4]) [7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x499 : Both (rowsShape [7,6,5,5,2,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,5,5,2,1]) sixNode62x498 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x182
  exact E

private theorem sixNode62x500 : Both (rowsShape [9,8,7,7,4,2,1]) (six 8 8 8 8 3 3) := by
  have E := six_join (w:=[9,8,7,7,4,2,1]) sixNode62x499 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x31
  exact E

private theorem sixNode62x501 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 11 11 11 11 3 3) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x500 sixAtom6_6x3_3_3_3 (by decide) sixMotion62x32
  exact E

private theorem sixNode62x502 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 12 12 12 12 4 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x501 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x124 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 13 5 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x502 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x183 : ([4,3,2,1]++[4,4]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x503 : Both (rowsShape [6,5,4,3]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x183
  exact E

private theorem sixNode62x504 : Both (rowsShape [7,6,6,5,3,1]) (six 6 6 6 6 2 2) := by
  have E := six_join (w:=[7,6,6,5,3,1]) sixNode62x503 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x172
  exact E

private theorem sixNode62x505 : Both (rowsShape [9,7,7,6,5,3,1]) (six 8 8 8 8 3 3) := by
  have E := six_join (w:=[9,7,7,6,5,3,1]) sixNode62x504 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x173
  exact E

private theorem sixNode62x506 : Both (rowsShape [9,7,7,6,5,5,4,3,1,1]) (six 10 10 10 10 4 4) := by
  have E := six_join (w:=[9,7,7,6,5,5,4,3,1,1]) sixNode62x505 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x174
  exact E

private theorem sixNode62x507 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 11 4 4) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x506 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x175
  exact E

private theorem sixPath62x125 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 13 6 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x507 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x508 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 9 3 3) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x505 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x176
  exact E

private theorem sixNode62x509 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 11 5 3) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x508 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x126 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 13 7 3) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x509 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x184 : ([3,3,2,1,1]++[2,2]).Perm [7,5,2] ∨ ConjugateTable ([3,3,2,1,1]++[2,2]) [7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x510 : Both (rowsShape [7,5,2]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion62x184
  exact E

private theorem sixMotion62x185 : ([7,5,2]++[5,4,1]).Perm [6,5,4,4,3,1,1] ∨ ConjugateTable ([7,5,2]++[5,4,1]) [6,5,4,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x511 : Both (rowsShape [6,5,4,4,3,1,1]) (six 5 5 5 5 2 2) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode62x510 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x185
  exact E

private theorem sixMotion62x186 : ([6,5,4,4,3,1,1]++[4,4]).Perm [9,7,7,6,2,1] ∨ ConjugateTable ([6,5,4,4,3,1,1]++[4,4]) [9,7,7,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x512 : Both (rowsShape [9,7,7,6,2,1]) (six 7 7 7 7 2 2) := by
  have E := six_join (w:=[9,7,7,6,2,1]) sixNode62x511 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x186
  exact E

private theorem sixMotion62x187 : ([9,7,7,6,2,1]++[5,3,2]).Perm [9,7,7,6,5,3,2,2,1] ∨ ConjugateTable ([9,7,7,6,2,1]++[5,3,2]) [9,7,7,6,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x513 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 9 4 2) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x512 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x187
  exact E

private theorem sixNode62x514 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 11 6 2) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x513 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x127 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 13 8 2) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x514 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixNode62x515 : Both (rowsShape [6,5,4,4,3,1,1]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[6,5,4,4,3,1,1]) sixNode62x510 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x185
  exact E

private theorem sixNode62x516 : Both (rowsShape [9,7,7,6,2,1]) (six 7 7 7 7 3 1) := by
  have E := six_join (w:=[9,7,7,6,2,1]) sixNode62x515 sixAtom4_4x2_2_2_2 (by decide) sixMotion62x186
  exact E

private theorem sixNode62x517 : Both (rowsShape [9,7,7,6,5,3,2,2,1]) (six 9 9 9 9 5 1) := by
  have E := six_join (w:=[9,7,7,6,5,3,2,2,1]) sixNode62x516 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion62x187
  exact E

private theorem sixNode62x518 : Both (rowsShape [12,10,8,7,6,4,3,1,1]) (six 11 11 11 11 7 1) := by
  have E := six_join (w:=[12,10,8,7,6,4,3,1,1]) sixNode62x517 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x134
  exact E

private theorem sixPath62x128 : Both (rowsShape (finiteSourceRows 52)) (six 13 13 13 13 9 1) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x518 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion62x135
  exact E

private theorem sixMotion62x188 : ([4,4,3]++[4,3,1]).Perm [6,5,5,3] ∨ ConjugateTable ([4,4,3]++[4,3,1]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x519 : Both (rowsShape [6,5,5,3]) (six 6 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion62x188
  exact E

private theorem sixMotion62x189 : ([6,5,5,3]++[1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([6,5,5,3]++[1]) [6,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x520 : Both (rowsShape [6,5,5,3,1]) (six 7 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixNode62x519 sixAtom1x1 (by decide) sixMotion62x189
  exact E

private theorem sixNode62x521 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 9 5 5 5 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x520 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x522 : Both (rowsShape [12,10,8,7,6,1]) (six 11 7 7 7 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x521 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x523 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 9 9 9 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x522 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x129 : Both (rowsShape (finiteSourceRows 52)) (six 14 10 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x523 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x524 : Both (rowsShape [6,5,5,3,1]) (six 7 3 3 3 3 1) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3_1x4_1_1_1_1 (by decide) sixMotion62x45
  exact E

private theorem sixNode62x525 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 9 5 5 5 5 3) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x524 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x526 : Both (rowsShape [12,10,8,7,6,1]) (six 11 7 7 7 7 5) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x525 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x527 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 9 9 9 9 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x526 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x130 : Both (rowsShape (finiteSourceRows 52)) (six 14 10 10 10 10 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x527 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x528 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x4_2_2_1_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x529 : Both (rowsShape [9,8,7,7,6,1]) (six 10 7 6 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x528 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x530 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 9 8 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x529 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x531 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x530 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x131 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x531 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x532 : Both (rowsShape [6,5,4]) (six 5 3 2 2 2 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion62x67
  exact E

private theorem sixNode62x533 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 4 4 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x532 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x534 : Both (rowsShape [9,8,7,7,6,1]) (six 10 7 6 6 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x533 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x535 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 9 8 8 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x534 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x536 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 9 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x535 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x132 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 10 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x536 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x537 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x532 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x538 : Both (rowsShape [9,8,7,7,6,1]) (six 10 7 6 6 6 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x537 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x539 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 9 8 8 8 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x538 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x540 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 9 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x539 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x133 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 10 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x540 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x190 : ([5,4,2]++[4,4,4]).Perm [6,6,5,5,1] ∨ ConjugateTable ([5,4,2]++[4,4,4]) [6,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x541 : Both (rowsShape [6,6,5,5,1]) (six 4 4 4 4 4 3) := by
  have E := six_join (w:=[6,6,5,5,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x190
  exact E

private theorem sixMotion62x191 : ([6,6,5,5,1]++[3]).Perm [6,6,5,5,3,1] ∨ ConjugateTable ([6,6,5,5,1]++[3]) [6,6,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x542 : Both (rowsShape [6,6,5,5,3,1]) (six 7 4 4 4 4 3) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode62x541 sixAtom3x3 (by decide) sixMotion62x191
  exact E

private theorem sixMotion62x192 : ([6,6,5,5,3,1]++[5,5,2]).Perm [9,8,7,6,6,2] ∨ ConjugateTable ([6,6,5,5,3,1]++[5,5,2]) [9,8,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x543 : Both (rowsShape [9,8,7,6,6,2]) (six 9 6 6 6 6 5) := by
  have E := six_join (w:=[9,8,7,6,6,2]) sixNode62x542 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x192
  exact E

private theorem sixMotion62x193 : ([9,8,7,6,6,2]++[7,4,1]).Perm [9,8,7,7,6,6,4,2,1] ∨ ConjugateTable ([9,8,7,6,6,2]++[7,4,1]) [9,8,7,7,6,6,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x544 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 9 9 7 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x543 sixAtom7_4_1x3_3_3_1_1_1 (by decide) sixMotion62x193
  exact E

private theorem sixNode62x545 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 8 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x544 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x134 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x545 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x546 : Both (rowsShape [6,5,5]) (six 6 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion62x96
  exact E

private theorem sixNode62x547 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x546 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion62x81
  exact E

private theorem sixNode62x548 : Both (rowsShape [9,8,7,7,6,1]) (six 10 7 7 6 4 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x547 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x549 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 9 9 8 6 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x548 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x550 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 9 7 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x549 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x135 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 10 8 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x550 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x551 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 5 4 3 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x546 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x81
  exact E

private theorem sixNode62x552 : Both (rowsShape [9,8,7,7,6,1]) (six 10 7 7 6 5 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x551 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x553 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 9 9 8 7 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x552 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x554 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 9 8 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x553 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x136 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 10 9 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x554 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x555 : Both (rowsShape [9,8,7,7,6,4,2,1]) (six 10 8 8 7 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1]) sixNode62x178 sixAtom5_5_1x4_2_2_1_1_1 (by decide) sixMotion62x77
  exact E

private theorem sixNode62x556 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 11 8 8 7 7 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x555 sixAtom1x1 (by decide) sixMotion62x78
  exact E

private theorem sixNode62x557 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 9 9 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x556 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x137 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x557 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x194 : ([4,3,3,1]++[3,3]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x558 : Both (rowsShape [6,5,5,1]) (six 5 3 3 3 2 1) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion62x194
  exact E

private theorem sixMotion62x195 : ([6,5,5,1]++[5,4]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5,1]++[5,4]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x559 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 5 5 2 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x558 sixAtom5_4x3_2_2_2 (by decide) sixMotion62x195
  exact E

private theorem sixNode62x560 : Both (rowsShape [9,8,7,7,6,1]) (six 10 7 7 7 4 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x559 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x561 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 9 9 9 6 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x560 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x562 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 10 7 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x561 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x138 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 11 8 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x562 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x196 : ([3,3,3,2]++[1]).Perm [5,4,3] ∨ ConjugateTable ([3,3,3,2]++[1]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x563 : Both (rowsShape [5,4,3]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_3_2x3_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion62x196
  exact E

private theorem sixMotion62x197 : ([5,4,3]++[5,4,2]).Perm [6,6,5,4,2] ∨ ConjugateTable ([5,4,3]++[5,4,2]) [6,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x564 : Both (rowsShape [6,6,5,4,2]) (six 6 4 4 4 3 2) := by
  have E := six_join (w:=[6,6,5,4,2]) sixNode62x563 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x197
  exact E

private theorem sixNode62x565 : Both (rowsShape [8,8,6,6,4,2]) (six 8 6 6 6 5 3) := by
  have E := six_join (w:=[8,8,6,6,4,2]) sixNode62x564 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x90
  exact E

private theorem sixNode62x566 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 11 8 8 8 6 4) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x565 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion62x91
  exact E

private theorem sixNode62x567 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 10 8 5) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x566 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x139 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 11 9 6) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x567 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x568 : Both (rowsShape [9,8,7,7,6,4,2,2]) (six 11 8 8 8 7 3) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,2]) sixNode62x565 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x91
  exact E

private theorem sixNode62x569 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 10 9 4) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x568 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x92
  exact E

private theorem sixPath62x140 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 11 10 5) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x569 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x198 : ([3,3,2,2,1]++[2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,2,1]++[2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x570 : Both (rowsShape [6,5,2]) (six 4 2 2 2 2 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom2x2 (by decide) sixMotion62x198
  exact E

private theorem sixNode62x571 : Both (rowsShape [6,5,5,5,2,1]) (six 7 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode62x570 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x114
  exact E

private theorem sixNode62x572 : Both (rowsShape [9,7,6,6,5,1]) (six 9 6 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,6,5,1]) sixNode62x571 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion62x83
  exact E

private theorem sixNode62x573 : Both (rowsShape [9,8,7,7,6,4,2,1,1]) (six 11 8 8 8 8 2) := by
  have E := six_join (w:=[9,8,7,7,6,4,2,1,1]) sixNode62x572 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion62x84
  exact E

private theorem sixNode62x574 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 10 10 10 10 3) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x573 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion62x79
  exact E

private theorem sixPath62x141 : Both (rowsShape (finiteSourceRows 52)) (six 14 11 11 11 11 4) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x574 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x575 : Both (rowsShape [6,5,5,5,4,1]) (six 8 6 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x4_3_1_1_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x576 : Both (rowsShape [9,8,7,7,6,1]) (six 10 8 5 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x575 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x577 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 12 10 7 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x576 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x578 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 13 11 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x577 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x142 : Both (rowsShape (finiteSourceRows 52)) (six 14 12 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x578 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x199 : ([5,4,1]++[4,4,4]).Perm [6,5,5,5,1] ∨ ConjugateTable ([5,4,1]++[4,4,4]) [6,5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x579 : Both (rowsShape [6,5,5,5,1]) (six 5 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x199
  exact E

private theorem sixMotion62x200 : ([6,5,5,5,1]++[4]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5,5,1]++[4]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x580 : Both (rowsShape [6,5,5,5,4,1]) (six 9 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x579 sixAtom4x4 (by decide) sixMotion62x200
  exact E

private theorem sixNode62x581 : Both (rowsShape [9,8,7,7,6,1]) (six 11 6 6 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x580 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x582 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 13 8 8 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x581 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x583 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 14 9 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x582 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x143 : Both (rowsShape (finiteSourceRows 52)) (six 15 10 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x583 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x201 : ([3,3,3,2,1]++[3]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,2,1]++[3]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x584 : Both (rowsShape [6,5,4]) (six 6 2 2 2 2 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_3_2_1x3_2_2_2_2_1 sixAtom3x3 (by decide) sixMotion62x201
  exact E

private theorem sixNode62x585 : Both (rowsShape [6,5,5,5,4,1]) (six 9 4 4 4 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x584 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x586 : Both (rowsShape [9,8,7,7,6,1]) (six 11 6 6 6 5 4) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x585 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x587 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 13 8 8 8 7 6) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x586 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x588 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 14 9 9 9 8 7) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x587 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x144 : Both (rowsShape (finiteSourceRows 52)) (six 15 10 10 10 9 8) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x588 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x589 : Both (rowsShape [6,5,5,5,4,1]) (six 9 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x584 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x590 : Both (rowsShape [9,8,7,7,6,1]) (six 11 6 6 6 6 3) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x589 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x591 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 13 8 8 8 8 5) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x590 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x592 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 14 9 9 9 9 6) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x591 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x145 : Both (rowsShape (finiteSourceRows 52)) (six 15 10 10 10 10 7) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x592 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x593 : Both (rowsShape [6,5,5,5,4,1]) (six 9 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x147 sixAtom5_5_1x5_2_1_1_1_1 (by decide) sixMotion62x68
  exact E

private theorem sixNode62x594 : Both (rowsShape [9,8,7,7,6,1]) (six 11 7 5 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x593 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x595 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 13 9 7 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x594 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x596 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 14 10 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x595 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x146 : Both (rowsShape (finiteSourceRows 52)) (six 15 11 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x596 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixMotion62x202 : ([4,3,1]++[4,4,4]).Perm [6,5,5,4] ∨ ConjugateTable ([4,3,1]++[4,4,4]) [6,5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode62x597 : Both (rowsShape [6,5,5,4]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,4]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion62x202
  exact E

private theorem sixMotion62x203 : ([6,5,5,4]++[5]).Perm [6,5,5,5,4] ∨ ConjugateTable ([6,5,5,4]++[5]) [6,5,5,5,4] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x598 : Both (rowsShape [6,5,5,5,4]) (six 9 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4]) sixNode62x597 sixAtom5x5 (by decide) sixMotion62x203
  exact E

private theorem sixMotion62x204 : ([6,5,5,5,4]++[1]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5,5,4]++[1]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode62x599 : Both (rowsShape [6,5,5,5,4,1]) (six 10 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode62x598 sixAtom1x1 (by decide) sixMotion62x204
  exact E

private theorem sixNode62x600 : Both (rowsShape [9,8,7,7,6,1]) (six 12 6 5 5 5 5) := by
  have E := six_join (w:=[9,8,7,7,6,1]) sixNode62x599 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x69
  exact E

private theorem sixNode62x601 : Both (rowsShape [9,8,7,7,6,6,4,2,1]) (six 14 8 7 7 7 7) := by
  have E := six_join (w:=[9,8,7,7,6,6,4,2,1]) sixNode62x600 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x70
  exact E

private theorem sixNode62x602 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 15 9 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x601 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x33
  exact E

private theorem sixPath62x147 : Both (rowsShape (finiteSourceRows 52)) (six 16 10 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x602 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

private theorem sixNode62x603 : Both (rowsShape [6,5,5,3,1]) (six 10 2 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x7_1_1_1_1_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion62x45
  exact E

private theorem sixNode62x604 : Both (rowsShape [6,5,5,5,5,3,2,1]) (six 12 4 4 4 4 4) := by
  have E := six_join (w:=[6,5,5,5,5,3,2,1]) sixNode62x603 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion62x1
  exact E

private theorem sixNode62x605 : Both (rowsShape [12,10,8,7,6,1]) (six 14 6 6 6 6 6) := by
  have E := six_join (w:=[12,10,8,7,6,1]) sixNode62x604 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion62x2
  exact E

private theorem sixNode62x606 : Both (rowsShape [12,10,8,7,6,6,4,2,1]) (six 16 8 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,7,6,6,4,2,1]) sixNode62x605 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion62x3
  exact E

private theorem sixPath62x148 : Both (rowsShape (finiteSourceRows 52)) (six 17 9 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 52)) sixNode62x606 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion62x4
  exact E

theorem sixEx62_valid : ∀ x ∈ sixEx62, SixLabel.valid 52 x := by
  simp only [sixEx62,List.forall_mem_cons]
  exact ⟨sixPath62x0,
    sixPath62x1,
    sixPath62x2,
    sixPath62x3,
    sixPath62x4,
    sixPath62x5,
    sixPath62x6,
    sixPath62x7,
    sixPath62x8,
    sixPath62x9,
    sixPath62x10,
    sixPath62x11,
    sixPath62x12,
    sixPath62x13,
    sixPath62x14,
    sixPath62x15,
    sixPath62x16,
    sixPath62x17,
    sixPath62x18,
    sixPath62x19,
    sixPath62x20,
    sixPath62x21,
    sixPath62x22,
    sixPath62x23,
    sixPath62x24,
    sixPath62x25,
    sixPath62x26,
    sixPath62x27,
    sixPath62x28,
    sixPath62x29,
    sixPath62x30,
    sixPath62x31,
    sixPath62x32,
    sixPath62x33,
    sixPath62x34,
    sixPath62x35,
    sixPath62x36,
    sixPath62x37,
    sixPath62x38,
    sixPath62x39,
    sixPath62x40,
    sixPath62x41,
    sixPath62x42,
    sixPath62x43,
    sixPath62x44,
    sixPath62x45,
    sixPath62x46,
    sixPath62x47,
    sixPath62x48,
    sixPath62x49,
    sixPath62x50,
    sixPath62x51,
    sixPath62x52,
    sixPath62x53,
    sixPath62x54,
    sixPath62x55,
    sixPath62x56,
    sixPath62x57,
    sixPath62x58,
    sixPath62x59,
    sixPath62x60,
    sixPath62x61,
    sixPath62x62,
    sixPath62x63,
    sixPath62x64,
    sixPath62x65,
    sixPath62x66,
    sixPath62x67,
    sixPath62x68,
    sixPath62x69,
    sixPath62x70,
    sixPath62x71,
    sixPath62x72,
    sixPath62x73,
    sixPath62x74,
    sixPath62x75,
    sixPath62x76,
    sixPath62x77,
    sixPath62x78,
    sixPath62x79,
    sixPath62x80,
    sixPath62x81,
    sixPath62x82,
    sixPath62x83,
    sixPath62x84,
    sixPath62x85,
    sixPath62x86,
    sixPath62x87,
    sixPath62x88,
    sixPath62x89,
    sixPath62x90,
    sixPath62x91,
    sixPath62x92,
    sixPath62x93,
    sixPath62x94,
    sixPath62x95,
    sixPath62x96,
    sixPath62x97,
    sixPath62x98,
    sixPath62x99,
    sixPath62x100,
    sixPath62x101,
    sixPath62x102,
    sixPath62x103,
    sixPath62x104,
    sixPath62x105,
    sixPath62x106,
    sixPath62x107,
    sixPath62x108,
    sixPath62x109,
    sixPath62x110,
    sixPath62x111,
    sixPath62x112,
    sixPath62x113,
    sixPath62x114,
    sixPath62x115,
    sixPath62x116,
    sixPath62x117,
    sixPath62x118,
    sixPath62x119,
    sixPath62x120,
    sixPath62x121,
    sixPath62x122,
    sixPath62x123,
    sixPath62x124,
    sixPath62x125,
    sixPath62x126,
    sixPath62x127,
    sixPath62x128,
    sixPath62x129,
    sixPath62x130,
    sixPath62x131,
    sixPath62x132,
    sixPath62x133,
    sixPath62x134,
    sixPath62x135,
    sixPath62x136,
    sixPath62x137,
    sixPath62x138,
    sixPath62x139,
    sixPath62x140,
    sixPath62x141,
    sixPath62x142,
    sixPath62x143,
    sixPath62x144,
    sixPath62x145,
    sixPath62x146,
    sixPath62x147,
    sixPath62x148,by simp⟩

#print axioms sixEx62_valid
end
end KiwiLean.S0047.FiniteCore
