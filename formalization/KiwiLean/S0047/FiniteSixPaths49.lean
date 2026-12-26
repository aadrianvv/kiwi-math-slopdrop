import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion46
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Low
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 49. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion49x0 : ([4,3,3,1,1]++[4,2,1]).Perm [4,4,3,3,2,1,1,1] ∨ ConjugateTable ([4,3,3,1,1]++[4,2,1]) [4,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x0 : Both (rowsShape [4,4,3,3,2,1,1,1]) (six 4 3 3 3 3 3) := by
  have E := six_join (w:=[4,4,3,3,2,1,1,1]) sixAtom4_3_3_1_1x2_2_2_2_2_2 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion49x0
  exact E

private theorem sixMotion49x1 : ([4,4,3,3,2,1,1,1]++[4,4,4]).Perm [11,8,7,5] ∨ ConjugateTable ([4,4,3,3,2,1,1,1]++[4,4,4]) [11,8,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x1 : Both (rowsShape [11,8,7,5]) (six 6 5 5 5 5 5) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x0 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x1
  exact E

private theorem sixMotion49x2 : ([11,8,7,5]++[6,4,1,1]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([11,8,7,5]++[6,4,1,1]) [11,8,7,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x2 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 8 7 7 7 7 7) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x1 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixMotion49x3 : ([11,8,7,6,5,4,1,1]++[3,2,1]).Perm (finiteSourceRows 39) ∨ ConjugateTable ([11,8,7,6,5,4,1,1]++[3,2,1]) (finiteSourceRows 39) :=
  by decide +kernel

private theorem sixPath49x0 : Both (rowsShape (finiteSourceRows 39)) (six 9 8 8 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x4 : ([4,3,1]++[4,4,3]).Perm [4,4,4,3,3,1] ∨ ConjugateTable ([4,3,1]++[4,4,3]) [4,4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x3 : Both (rowsShape [4,4,4,3,3,1]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[4,4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x4
  exact E

private theorem sixMotion49x5 : ([4,4,4,3,3,1]++[4,4,2,1,1]).Perm [11,8,7,5] ∨ ConjugateTable ([4,4,4,3,3,1]++[4,4,2,1,1]) [11,8,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x4 : Both (rowsShape [11,8,7,5]) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x3 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion49x5
  exact E

private theorem sixNode49x5 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 8 8 7 7 7 6) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x4 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x1 : Both (rowsShape (finiteSourceRows 39)) (six 9 9 8 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x6 : ([4,3,1,1]++[4,3,2,1]).Perm [4,4,3,3,2,1,1,1] ∨ ConjugateTable ([4,3,1,1]++[4,3,2,1]) [4,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x6 : Both (rowsShape [4,4,3,3,2,1,1,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[4,4,3,3,2,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion49x6
  exact E

private theorem sixNode49x7 : Both (rowsShape [11,8,7,5]) (six 6 6 6 5 4 4) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x6 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x1
  exact E

private theorem sixNode49x8 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 8 8 8 7 6 6) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x7 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x2 : Both (rowsShape (finiteSourceRows 39)) (six 9 9 9 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x9 : Both (rowsShape [4,4,3,3,2,1,1,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[4,4,3,3,2,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion49x6
  exact E

private theorem sixNode49x10 : Both (rowsShape [11,8,7,5]) (six 6 6 6 5 5 3) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x9 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x1
  exact E

private theorem sixNode49x11 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 8 8 8 7 7 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x10 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x3 : Both (rowsShape (finiteSourceRows 39)) (six 9 9 9 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x7 : ([4,3,3,1]++[4,4]).Perm [4,4,4,3,3,1] ∨ ConjugateTable ([4,3,3,1]++[4,4]) [4,4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x12 : Both (rowsShape [4,4,4,3,3,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x7
  exact E

private theorem sixNode49x13 : Both (rowsShape [11,8,7,5]) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x12 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion49x5
  exact E

private theorem sixNode49x14 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 8 8 8 8 6 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x13 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x4 : Both (rowsShape (finiteSourceRows 39)) (six 9 9 9 9 7 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x8 : ([4,4,2,1]++[4,4,1,1]).Perm [4,4,4,4,2,1,1,1] ∨ ConjugateTable ([4,4,2,1]++[4,4,1,1]) [4,4,4,4,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x15 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion49x8
  exact E

private theorem sixMotion49x9 : ([4,4,4,4,2,1,1,1]++[4,4,3]).Perm [11,8,7,6] ∨ ConjugateTable ([4,4,4,4,2,1,1,1]++[4,4,3]) [11,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x16 : Both (rowsShape [11,8,7,6]) (six 6 6 6 6 5 3) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x15 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixMotion49x10 : ([11,8,7,6]++[5,4,1,1]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([11,8,7,6]++[5,4,1,1]) [11,8,7,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x17 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 8 8 8 8 7 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x16 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x5 : Both (rowsShape (finiteSourceRows 39)) (six 9 9 9 9 8 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x18 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x8
  exact E

private theorem sixNode49x19 : Both (rowsShape [11,8,7,6]) (six 6 6 6 6 6 2) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x18 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x20 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 8 8 8 8 8 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x19 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x6 : Both (rowsShape (finiteSourceRows 39)) (six 9 9 9 9 9 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x11 : ([4,4,3,1]++[1]).Perm [4,4,3,1,1] ∨ ConjugateTable ([4,4,3,1]++[1]) [4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x21 : Both (rowsShape [4,4,3,1,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixAtom4_4_3_1x3_3_2_2_1_1 sixAtom1x1 (by decide) sixMotion49x11
  exact E

private theorem sixMotion49x12 : ([4,4,3,1,1]++[4,4,4]).Perm [8,6,6,5] ∨ ConjugateTable ([4,4,3,1,1]++[4,4,4]) [8,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x22 : Both (rowsShape [8,6,6,5]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[8,6,6,5]) sixNode49x21 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x12
  exact E

private theorem sixMotion49x13 : ([8,6,6,5]++[6,4,1,1]).Perm [8,6,6,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,5]++[6,4,1,1]) [8,6,6,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x23 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 8 7 6 6 5 5) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x22 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x13
  exact E

private theorem sixMotion49x14 : ([8,6,6,6,5,4,1,1]++[3,2,1]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,6,5,4,1,1]++[3,2,1]) [11,8,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x24 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 7 7 6 6) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x7 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x15 : ([5,3,3,1]++[1]).Perm [5,3,3,1,1] ∨ ConjugateTable ([5,3,3,1]++[1]) [5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x25 : Both (rowsShape [5,3,3,1,1]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[5,3,3,1,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom1x1 (by decide) sixMotion49x15
  exact E

private theorem sixMotion49x16 : ([5,3,3,1,1]++[4,4,4]).Perm [8,6,6,4,1] ∨ ConjugateTable ([5,3,3,1,1]++[4,4,4]) [8,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x26 : Both (rowsShape [8,6,6,4,1]) (six 5 4 4 4 4 4) := by
  have E := six_join (w:=[8,6,6,4,1]) sixNode49x25 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x16
  exact E

private theorem sixMotion49x17 : ([8,6,6,4,1]++[6,5,1]).Perm [8,6,6,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,4,1]++[6,5,1]) [8,6,6,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x27 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 8 7 6 6 6 4) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x26 sixAtom6_5_1x3_3_2_2_2 (by decide) sixMotion49x17
  exact E

private theorem sixNode49x28 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 7 7 7 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x8 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x29 : Both (rowsShape [4,4,3,1,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixAtom4_4_3_1x3_3_3_1_1_1 sixAtom1x1 (by decide) sixMotion49x11
  exact E

private theorem sixNode49x30 : Both (rowsShape [8,6,6,5]) (six 6 5 5 3 3 3) := by
  have E := six_join (w:=[8,6,6,5]) sixNode49x29 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x12
  exact E

private theorem sixNode49x31 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 8 7 7 5 5 5) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x30 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x13
  exact E

private theorem sixNode49x32 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 8 6 6 6) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x9 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 9 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x33 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 8 7 7 6 5 4) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x26 sixAtom6_5_1x3_3_3_2_1 (by decide) sixMotion49x17
  exact E

private theorem sixNode49x34 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 8 7 6 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x10 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 9 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x18 : ([4,4,2]++[4,4,1,1,1]).Perm [4,4,4,4,2,1,1,1] ∨ ConjugateTable ([4,4,2]++[4,4,1,1,1]) [4,4,4,4,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x35 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1_1_1x2_2_2_2_2_1 (by decide) sixMotion49x18
  exact E

private theorem sixNode49x36 : Both (rowsShape [11,8,7,6]) (six 7 6 6 5 5 3) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x35 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x37 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 8 7 7 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x36 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x11 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 9 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x19 : ([6,3,2,1]++[1]).Perm [6,3,2,1,1] ∨ ConjugateTable ([6,3,2,1]++[1]) [6,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x38 : Both (rowsShape [6,3,2,1,1]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[6,3,2,1,1]) sixAtom6_3_2_1x2_2_2_2_2_2 sixAtom1x1 (by decide) sixMotion49x19
  exact E

private theorem sixMotion49x20 : ([6,3,2,1,1]++[4,4,4]).Perm [8,6,5,4,1,1] ∨ ConjugateTable ([6,3,2,1,1]++[4,4,4]) [8,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x39 : Both (rowsShape [8,6,5,4,1,1]) (six 5 4 4 4 4 4) := by
  have E := six_join (w:=[8,6,5,4,1,1]) sixNode49x38 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x20
  exact E

private theorem sixMotion49x21 : ([8,6,5,4,1,1]++[6,6]).Perm [8,6,6,6,5,4,1,1] ∨ ConjugateTable ([8,6,5,4,1,1]++[6,6]) [8,6,6,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x40 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x39 sixAtom6_6x3_3_3_3 (by decide) sixMotion49x21
  exact E

private theorem sixNode49x41 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 8 8 5 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x12 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 9 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x42 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x3_2_2_2_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion49x8
  exact E

private theorem sixNode49x43 : Both (rowsShape [11,8,7,6]) (six 7 6 6 6 4 3) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x42 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x44 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 8 8 6 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x43 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x13 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 9 9 7 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x45 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x3_2_2_2_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x8
  exact E

private theorem sixNode49x46 : Both (rowsShape [11,8,7,6]) (six 7 6 6 6 5 2) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x45 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x47 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 8 8 7 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x46 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x14 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 9 9 8 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x22 : ([4,4,2,1]++[4,4,3]).Perm [4,4,4,4,3,2,1] ∨ ConjugateTable ([4,4,2,1]++[4,4,3]) [4,4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x48 : Both (rowsShape [4,4,4,4,3,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x3_2_2_2_2 (by decide) sixMotion49x22
  exact E

private theorem sixMotion49x23 : ([4,4,4,4,3,2,1]++[4,4,1,1]).Perm [11,8,7,6] ∨ ConjugateTable ([4,4,4,4,3,2,1]++[4,4,1,1]) [11,8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x49 : Both (rowsShape [11,8,7,6]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x48 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x23
  exact E

private theorem sixNode49x50 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 8 8 8 8 2) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x49 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x15 : Both (rowsShape (finiteSourceRows 39)) (six 10 9 9 9 9 3) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x24 : ([4,3,3]++[4,4,1]).Perm [4,4,4,3,3,1] ∨ ConjugateTable ([4,3,3]++[4,4,1]) [4,4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x51 : Both (rowsShape [4,4,4,3,3,1]) (six 5 5 3 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion49x24
  exact E

private theorem sixNode49x52 : Both (rowsShape [11,8,7,5]) (six 7 7 5 4 4 4) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x51 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion49x5
  exact E

private theorem sixNode49x53 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 7 6 6 6) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x52 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x16 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x54 : Both (rowsShape [4,4,4,3,3,1]) (six 5 5 3 3 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion49x24
  exact E

private theorem sixNode49x55 : Both (rowsShape [11,8,7,5]) (six 7 7 5 5 4 3) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x54 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion49x5
  exact E

private theorem sixNode49x56 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 7 7 6 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x55 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x17 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 8 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x25 : ([4,4,1,1]++[4,4,2,1]).Perm [4,4,4,4,2,1,1,1] ∨ ConjugateTable ([4,4,1,1]++[4,4,2,1]) [4,4,4,4,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x57 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 5 3 3 3 2) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_1_1x3_3_1_1_1_1 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x25
  exact E

private theorem sixNode49x58 : Both (rowsShape [11,8,7,6]) (six 7 7 5 5 5 3) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x57 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x59 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 7 7 7 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x58 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x18 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x26 : ([4,4,3]++[4,3,1]).Perm [4,4,4,3,3,1] ∨ ConjugateTable ([4,4,3]++[4,3,1]) [4,4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x60 : Both (rowsShape [4,4,4,3,3,1]) (six 5 5 4 2 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,1]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion49x26
  exact E

private theorem sixNode49x61 : Both (rowsShape [11,8,7,5]) (six 7 7 6 4 4 3) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x60 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion49x5
  exact E

private theorem sixNode49x62 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 8 6 6 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x61 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x19 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x27 : ([4,3,1]++[4,4,1]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[4,4,1]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x63 : Both (rowsShape [4,4,4,3,1,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion49x27
  exact E

private theorem sixMotion49x28 : ([4,4,4,3,1,1]++[4,4]).Perm [8,6,6,5] ∨ ConjugateTable ([4,4,4,3,1,1]++[4,4]) [8,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x64 : Both (rowsShape [8,6,6,5]) (six 6 6 5 4 2 2) := by
  have E := six_join (w:=[8,6,6,5]) sixNode49x63 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x28
  exact E

private theorem sixNode49x65 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 8 8 7 6 4 4) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x64 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x13
  exact E

private theorem sixNode49x66 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 8 7 5 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x20 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x67 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 5 4 3 2 2) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x3_3_2_1_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion49x8
  exact E

private theorem sixNode49x68 : Both (rowsShape [11,8,7,6]) (six 7 7 6 5 4 3) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x67 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x69 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 8 7 6 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x68 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x21 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x69 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x70 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 5 4 3 3 1) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x3_3_2_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x8
  exact E

private theorem sixNode49x71 : Both (rowsShape [11,8,7,6]) (six 7 7 6 5 5 2) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x70 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x72 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 8 7 7 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x71 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x22 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x29 : ([4,3,1]++[2,2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,1]++[2,2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x73 : Both (rowsShape [5,4,2,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion49x29
  exact E

private theorem sixMotion49x30 : ([5,4,2,1]++[4,4,1,1]).Perm [8,5,4,4,1] ∨ ConjugateTable ([5,4,2,1]++[4,4,1,1]) [8,5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x74 : Both (rowsShape [8,5,4,4,1]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[8,5,4,4,1]) sixNode49x73 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion49x30
  exact E

private theorem sixMotion49x31 : ([8,5,4,4,1]++[5,4,1]).Perm [8,6,6,6,3,1,1,1] ∨ ConjugateTable ([8,5,4,4,1]++[5,4,1]) [8,6,6,6,3,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x75 : Both (rowsShape [8,6,6,6,3,1,1,1]) (six 7 7 6 6 3 3) := by
  have E := six_join (w:=[8,6,6,6,3,1,1,1]) sixNode49x74 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion49x31
  exact E

private theorem sixMotion49x32 : ([8,6,6,6,3,1,1,1]++[5,4,2]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,6,3,1,1,1]++[5,4,2]) [11,8,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x76 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 8 8 5 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x75 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x32
  exact E

private theorem sixPath49x23 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 9 6 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x77 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 5 4 4 2 1) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1_1x3_3_2_2 (by decide) sixMotion49x8
  exact E

private theorem sixNode49x78 : Both (rowsShape [11,8,7,6]) (six 7 7 6 6 4 2) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x77 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x79 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 8 8 6 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x78 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x24 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 9 7 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x80 : Both (rowsShape [4,4,4,4,3,2,1]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x3_3_2_2_1 (by decide) sixMotion49x22
  exact E

private theorem sixNode49x81 : Both (rowsShape [11,8,7,6]) (six 7 7 6 6 5 1) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x80 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x23
  exact E

private theorem sixNode49x82 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 8 8 7 2) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x81 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x25 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 9 8 3) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x33 : ([4,2,1,1]++[4,3,2,1]).Perm [8,5,3,2] ∨ ConjugateTable ([4,2,1,1]++[4,3,2,1]) [8,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x83 : Both (rowsShape [8,5,3,2]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[8,5,3,2]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion49x33
  exact E

private theorem sixMotion49x34 : ([8,5,3,2]++[4,4,1,1]).Perm [8,5,4,4,3,2,1,1] ∨ ConjugateTable ([8,5,3,2]++[4,4,1,1]) [8,5,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x84 : Both (rowsShape [8,5,4,4,3,2,1,1]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[8,5,4,4,3,2,1,1]) sixNode49x83 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x34
  exact E

private theorem sixMotion49x35 : ([8,5,4,4,3,2,1,1]++[5,4,1]).Perm [11,8,7,6,3,1,1,1] ∨ ConjugateTable ([8,5,4,4,3,2,1,1]++[5,4,1]) [11,8,7,6,3,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x85 : Both (rowsShape [11,8,7,6,3,1,1,1]) (six 8 8 7 7 7 1) := by
  have E := six_join (w:=[11,8,7,6,3,1,1,1]) sixNode49x84 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x35
  exact E

private theorem sixMotion49x36 : ([11,8,7,6,3,1,1,1]++[5,4,2]).Perm (finiteSourceRows 39) ∨ ConjugateTable ([11,8,7,6,3,1,1,1]++[5,4,2]) (finiteSourceRows 39) :=
  by decide +kernel

private theorem sixPath49x26 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 9 9 9 2) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x85 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x36
  exact E

private theorem sixMotion49x37 : ([5,3,3,1]++[2,1]).Perm [6,4,3,1,1] ∨ ConjugateTable ([5,3,3,1]++[2,1]) [6,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x86 : Both (rowsShape [6,4,3,1,1]) (six 3 3 3 2 2 2) := by
  have E := six_join (w:=[6,4,3,1,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom2_1x1_1_1 (by decide) sixMotion49x37
  exact E

private theorem sixMotion49x38 : ([6,4,3,1,1]++[4,4,4]).Perm [8,6,6,5,1,1] ∨ ConjugateTable ([6,4,3,1,1]++[4,4,4]) [8,6,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x87 : Both (rowsShape [8,6,6,5,1,1]) (six 5 5 5 4 4 4) := by
  have E := six_join (w:=[8,6,6,5,1,1]) sixNode49x86 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x38
  exact E

private theorem sixMotion49x39 : ([8,6,6,5,1,1]++[6,4]).Perm [8,6,6,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,5,1,1]++[6,4]) [8,6,6,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x88 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 8 8 8 5 4 4) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x87 sixAtom6_4x3_3_3_1 (by decide) sixMotion49x39
  exact E

private theorem sixNode49x89 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 6 5 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x27 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x40 : ([4,3,2]++[2,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2]++[2,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x90 : Both (rowsShape [5,4,2,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion49x40
  exact E

private theorem sixMotion49x41 : ([5,4,2,1]++[4,4,3]).Perm [7,6,5,4,1] ∨ ConjugateTable ([5,4,2,1]++[4,4,3]) [7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x91 : Both (rowsShape [7,6,5,4,1]) (six 5 5 5 3 3 2) := by
  have E := six_join (w:=[7,6,5,4,1]) sixNode49x90 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x41
  exact E

private theorem sixMotion49x42 : ([7,6,5,4,1]++[5,3,1]).Perm [8,6,6,5,4,2,1] ∨ ConjugateTable ([7,6,5,4,1]++[5,3,1]) [8,6,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x92 : Both (rowsShape [8,6,6,5,4,2,1]) (six 7 7 7 4 4 3) := by
  have E := six_join (w:=[8,6,6,5,4,2,1]) sixNode49x91 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion49x42
  exact E

private theorem sixMotion49x43 : ([8,6,6,5,4,2,1]++[6,3,1,1]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,5,4,2,1]++[6,3,1,1]) [11,8,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x93 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 6 6 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x92 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x43
  exact E

private theorem sixPath49x28 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x94 : Both (rowsShape [8,5,4,4,1]) (six 5 5 5 3 2 2) := by
  have E := six_join (w:=[8,5,4,4,1]) sixNode49x90 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion49x30
  exact E

private theorem sixNode49x95 : Both (rowsShape [8,6,6,6,3,1,1,1]) (six 7 7 7 5 3 3) := by
  have E := six_join (w:=[8,6,6,6,3,1,1,1]) sixNode49x94 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion49x31
  exact E

private theorem sixNode49x96 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 7 5 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x95 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x32
  exact E

private theorem sixPath49x29 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x97 : Both (rowsShape [4,4,4,4,2,1,1,1]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[4,4,4,4,2,1,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion49x8
  exact E

private theorem sixNode49x98 : Both (rowsShape [11,8,7,6]) (six 7 7 7 5 4 2) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x97 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion49x9
  exact E

private theorem sixNode49x99 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 7 6 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x98 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x30 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x100 : Both (rowsShape [4,4,4,4,3,2,1]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x3_3_3_1_1 (by decide) sixMotion49x22
  exact E

private theorem sixNode49x101 : Both (rowsShape [11,8,7,6]) (six 7 7 7 5 5 1) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x100 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x23
  exact E

private theorem sixNode49x102 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 7 7 2) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x101 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x31 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x44 : ([5,3,2]++[2,1]).Perm [5,4,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,1]) [5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x103 : Both (rowsShape [5,4,2,1,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion49x44
  exact E

private theorem sixMotion49x45 : ([5,4,2,1,1]++[4,4,2]).Perm [8,6,4,4,1] ∨ ConjugateTable ([5,4,2,1,1]++[4,4,2]) [8,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x104 : Both (rowsShape [8,6,4,4,1]) (six 5 5 5 4 2 2) := by
  have E := six_join (w:=[8,6,4,4,1]) sixNode49x103 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion49x45
  exact E

private theorem sixMotion49x46 : ([8,6,4,4,1]++[5,4,1]).Perm [8,6,6,6,3,2,1,1] ∨ ConjugateTable ([8,6,4,4,1]++[5,4,1]) [8,6,6,6,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x105 : Both (rowsShape [8,6,6,6,3,2,1,1]) (six 7 7 7 6 3 3) := by
  have E := six_join (w:=[8,6,6,6,3,2,1,1]) sixNode49x104 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion49x46
  exact E

private theorem sixMotion49x47 : ([8,6,6,6,3,2,1,1]++[5,4,1]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,6,3,2,1,1]++[5,4,1]) [11,8,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x106 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 8 4 4) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x105 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion49x47
  exact E

private theorem sixPath49x32 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 9 5 5) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x107 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 8 5 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x105 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x47
  exact E

private theorem sixPath49x33 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 9 6 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x108 : Both (rowsShape [8,6,6,6,3,2,1,1]) (six 7 7 7 6 4 2) := by
  have E := six_join (w:=[8,6,6,6,3,2,1,1]) sixNode49x104 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x46
  exact E

private theorem sixNode49x109 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 8 6 2) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x108 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x47
  exact E

private theorem sixPath49x34 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 9 7 3) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x110 : Both (rowsShape [8,6,4,4,1]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[8,6,4,4,1]) sixNode49x103 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion49x45
  exact E

private theorem sixNode49x111 : Both (rowsShape [8,6,6,6,3,2,1,1]) (six 7 7 7 6 5 1) := by
  have E := six_join (w:=[8,6,6,6,3,2,1,1]) sixNode49x110 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x46
  exact E

private theorem sixNode49x112 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 8 7 1) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x111 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x47
  exact E

private theorem sixPath49x35 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 9 8 2) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x48 : ([3,3,2,1]++[4,3,3]).Perm [4,3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[4,3,3]) [4,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x113 : Both (rowsShape [4,3,3,3,3,2,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion49x48
  exact E

private theorem sixMotion49x49 : ([4,3,3,3,3,2,1]++[4,4,1,1]).Perm [11,8,7,3] ∨ ConjugateTable ([4,3,3,3,3,2,1]++[4,4,1,1]) [11,8,7,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x114 : Both (rowsShape [11,8,7,3]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[11,8,7,3]) sixNode49x113 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x49
  exact E

private theorem sixMotion49x50 : ([11,8,7,3]++[6,2,1,1]).Perm [11,8,7,6,3,2,1,1] ∨ ConjugateTable ([11,8,7,3]++[6,2,1,1]) [11,8,7,6,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x115 : Both (rowsShape [11,8,7,6,3,2,1,1]) (six 8 8 8 7 7 1) := by
  have E := six_join (w:=[11,8,7,6,3,2,1,1]) sixNode49x114 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion49x50
  exact E

private theorem sixMotion49x51 : ([11,8,7,6,3,2,1,1]++[5,4,1]).Perm (finiteSourceRows 39) ∨ ConjugateTable ([11,8,7,6,3,2,1,1]++[5,4,1]) (finiteSourceRows 39) :=
  by decide +kernel

private theorem sixPath49x36 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 9 9 1) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x115 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x51
  exact E

private theorem sixMotion49x52 : ([5,3,2]++[3,1,1]).Perm [6,4,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,1,1]) [6,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x116 : Both (rowsShape [6,4,3,1,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[6,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion49x52
  exact E

private theorem sixMotion49x53 : ([6,4,3,1,1]++[4,4,2]).Perm [8,6,5,4,1,1] ∨ ConjugateTable ([6,4,3,1,1]++[4,4,2]) [8,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x117 : Both (rowsShape [8,6,5,4,1,1]) (six 5 5 5 5 3 2) := by
  have E := six_join (w:=[8,6,5,4,1,1]) sixNode49x116 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion49x53
  exact E

private theorem sixMotion49x54 : ([8,6,5,4,1,1]++[4,4]).Perm [8,6,6,6,3,2,1,1] ∨ ConjugateTable ([8,6,5,4,1,1]++[4,4]) [8,6,6,6,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x118 : Both (rowsShape [8,6,6,6,3,2,1,1]) (six 7 7 7 7 3 2) := by
  have E := six_join (w:=[8,6,6,6,3,2,1,1]) sixNode49x117 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x54
  exact E

private theorem sixNode49x119 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 9 4 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x118 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion49x47
  exact E

private theorem sixPath49x37 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 10 5 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x120 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 9 5 2) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x118 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x47
  exact E

private theorem sixPath49x38 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 10 6 3) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x121 : Both (rowsShape [8,6,5,4,1,1]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[8,6,5,4,1,1]) sixNode49x116 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion49x53
  exact E

private theorem sixNode49x122 : Both (rowsShape [8,6,6,6,3,2,1,1]) (six 7 7 7 7 4 1) := by
  have E := six_join (w:=[8,6,6,6,3,2,1,1]) sixNode49x121 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x54
  exact E

private theorem sixNode49x123 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 9 9 9 9 6 1) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x122 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x47
  exact E

private theorem sixPath49x39 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 10 7 2) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x55 : ([5,3,2]++[2,2]).Perm [5,5,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,2]) [5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x124 : Both (rowsShape [5,5,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion49x55
  exact E

private theorem sixMotion49x56 : ([5,5,2,1,1]++[4,4,2]).Perm [8,6,4,4,2] ∨ ConjugateTable ([5,5,2,1,1]++[4,4,2]) [8,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x125 : Both (rowsShape [8,6,4,4,2]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[8,6,4,4,2]) sixNode49x124 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion49x56
  exact E

private theorem sixMotion49x57 : ([8,6,4,4,2]++[5,4,1]).Perm [8,7,6,6,3,2,1,1] ∨ ConjugateTable ([8,6,4,4,2]++[5,4,1]) [8,7,6,6,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x126 : Both (rowsShape [8,7,6,6,3,2,1,1]) (six 7 7 7 7 5 1) := by
  have E := six_join (w:=[8,7,6,6,3,2,1,1]) sixNode49x125 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x57
  exact E

private theorem sixMotion49x58 : ([8,7,6,6,3,2,1,1]++[5,4,1]).Perm [11,8,7,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,3,2,1,1]++[5,4,1]) [11,8,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x127 : Both (rowsShape [11,8,7,6,5,4,2,1]) (six 9 9 9 9 7 1) := by
  have E := six_join (w:=[11,8,7,6,5,4,2,1]) sixNode49x126 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x58
  exact E

private theorem sixMotion49x59 : ([11,8,7,6,5,4,2,1]++[3,1,1]).Perm (finiteSourceRows 39) ∨ ConjugateTable ([11,8,7,6,5,4,2,1]++[3,1,1]) (finiteSourceRows 39) :=
  by decide +kernel

private theorem sixPath49x40 : Both (rowsShape (finiteSourceRows 39)) (six 10 10 10 10 8 1) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x127 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion49x59
  exact E

private theorem sixNode49x128 : Both (rowsShape [4,4,3,1,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixAtom4_4_3_1x4_4_1_1_1_1 sixAtom1x1 (by decide) sixMotion49x11
  exact E

private theorem sixNode49x129 : Both (rowsShape [8,6,6,5]) (six 7 6 3 3 3 3) := by
  have E := six_join (w:=[8,6,6,5]) sixNode49x128 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion49x12
  exact E

private theorem sixNode49x130 : Both (rowsShape [8,6,6,6,5,4,1,1]) (six 9 8 5 5 5 5) := by
  have E := six_join (w:=[8,6,6,6,5,4,1,1]) sixNode49x129 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x13
  exact E

private theorem sixNode49x131 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 10 9 6 6 6 6) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x14
  exact E

private theorem sixPath49x41 : Both (rowsShape (finiteSourceRows 39)) (six 11 10 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x60 : ([5,3,1,1]++[4,2,1]).Perm [5,4,3,2,1,1,1] ∨ ConjugateTable ([5,3,1,1]++[4,2,1]) [5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x132 : Both (rowsShape [5,4,3,2,1,1,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[5,4,3,2,1,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion49x60
  exact E

private theorem sixMotion49x61 : ([5,4,3,2,1,1,1]++[4,4]).Perm [5,4,4,4,3,2,1,1,1] ∨ ConjugateTable ([5,4,3,2,1,1,1]++[4,4]) [5,4,4,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x133 : Both (rowsShape [5,4,4,4,3,2,1,1,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[5,4,4,4,3,2,1,1,1]) sixNode49x132 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x61
  exact E

private theorem sixMotion49x62 : ([5,4,4,4,3,2,1,1,1]++[4,4]).Perm [11,8,7,6,1] ∨ ConjugateTable ([5,4,4,4,3,2,1,1,1]++[4,4]) [11,8,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x134 : Both (rowsShape [11,8,7,6,1]) (six 8 7 7 7 2 2) := by
  have E := six_join (w:=[11,8,7,6,1]) sixNode49x133 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x62
  exact E

private theorem sixMotion49x63 : ([11,8,7,6,1]++[5,4,1]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([11,8,7,6,1]++[5,4,1]) [11,8,7,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x135 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 10 9 9 9 3 3) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x134 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion49x63
  exact E

private theorem sixPath49x42 : Both (rowsShape (finiteSourceRows 39)) (six 11 10 10 10 4 4) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x64 : ([4,4,4]++[3,3,1]).Perm [4,4,4,3,3,1] ∨ ConjugateTable ([4,4,4]++[3,3,1]) [4,4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x136 : Both (rowsShape [4,4,4,3,3,1]) (six 6 6 2 2 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,1]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion49x64
  exact E

private theorem sixNode49x137 : Both (rowsShape [11,8,7,5]) (six 8 8 4 4 4 3) := by
  have E := six_join (w:=[11,8,7,5]) sixNode49x136 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion49x5
  exact E

private theorem sixNode49x138 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 10 10 6 6 6 5) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x137 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion49x2
  exact E

private theorem sixPath49x43 : Both (rowsShape (finiteSourceRows 39)) (six 11 11 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x138 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x139 : Both (rowsShape [4,4,4,4,3,2,1]) (six 6 6 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x4_4_1_1_1 (by decide) sixMotion49x22
  exact E

private theorem sixNode49x140 : Both (rowsShape [11,8,7,6]) (six 8 8 5 5 5 1) := by
  have E := six_join (w:=[11,8,7,6]) sixNode49x139 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion49x23
  exact E

private theorem sixNode49x141 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 10 10 7 7 7 2) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x140 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion49x10
  exact E

private theorem sixPath49x44 : Both (rowsShape (finiteSourceRows 39)) (six 11 11 8 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x65 : ([5,2,1,1]++[4,4]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,2,1,1]++[4,4]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x142 : Both (rowsShape [5,4,4,2,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_2_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x65
  exact E

private theorem sixMotion49x66 : ([5,4,4,2,1,1]++[4,4]).Perm [5,4,4,4,4,2,1,1] ∨ ConjugateTable ([5,4,4,2,1,1]++[4,4]) [5,4,4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x143 : Both (rowsShape [5,4,4,4,4,2,1,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[5,4,4,4,4,2,1,1]) sixNode49x142 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x66
  exact E

private theorem sixMotion49x67 : ([5,4,4,4,4,2,1,1]++[4,3,1]).Perm [11,8,7,6,1] ∨ ConjugateTable ([5,4,4,4,4,2,1,1]++[4,3,1]) [11,8,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x144 : Both (rowsShape [11,8,7,6,1]) (six 8 8 8 7 1 1) := by
  have E := six_join (w:=[11,8,7,6,1]) sixNode49x143 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion49x67
  exact E

private theorem sixNode49x145 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 10 10 10 9 2 2) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x144 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion49x63
  exact E

private theorem sixPath49x45 : Both (rowsShape (finiteSourceRows 39)) (six 11 11 11 10 3 3) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixNode49x146 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 10 10 10 9 3 1) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x144 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x63
  exact E

private theorem sixPath49x46 : Both (rowsShape (finiteSourceRows 39)) (six 11 11 11 10 4 2) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x68 : ([4,3,2]++[2,2]).Perm [5,5,2,1] ∨ ConjugateTable ([4,3,2]++[2,2]) [5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x147 : Both (rowsShape [5,5,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion49x68
  exact E

private theorem sixMotion49x69 : ([5,5,2,1]++[4,4]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,5,2,1]++[4,4]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x148 : Both (rowsShape [5,5,4,4,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixNode49x147 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x69
  exact E

private theorem sixMotion49x70 : ([5,5,4,4,2,1]++[4,4]).Perm [8,7,6,6,2] ∨ ConjugateTable ([5,5,4,4,2,1]++[4,4]) [8,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x149 : Both (rowsShape [8,7,6,6,2]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode49x148 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x70
  exact E

private theorem sixMotion49x71 : ([8,7,6,6,2]++[5,4,1]).Perm [8,7,6,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,2]++[5,4,1]) [8,7,6,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x150 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 9 9 8 3 1) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode49x149 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x71
  exact E

private theorem sixMotion49x72 : ([8,7,6,6,5,4,2,1]++[3,1,1]).Perm [11,8,7,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,5,4,2,1]++[3,1,1]) [11,8,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x151 : Both (rowsShape [11,8,7,6,5,4,2,1]) (six 10 10 10 9 4 1) := by
  have E := six_join (w:=[11,8,7,6,5,4,2,1]) sixNode49x150 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion49x72
  exact E

private theorem sixPath49x47 : Both (rowsShape (finiteSourceRows 39)) (six 11 11 11 10 5 1) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x151 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion49x59
  exact E

private theorem sixMotion49x73 : ([5,3,1,1]++[4,4]).Perm [6,4,4,3,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [6,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x152 : Both (rowsShape [6,4,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,3,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x73
  exact E

private theorem sixMotion49x74 : ([6,4,4,3,1]++[4,4]).Perm [7,6,6,5,1,1] ∨ ConjugateTable ([6,4,4,3,1]++[4,4]) [7,6,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x153 : Both (rowsShape [7,6,6,5,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,6,5,1,1]) sixNode49x152 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x74
  exact E

private theorem sixMotion49x75 : ([7,6,6,5,1,1]++[4,4]).Perm [8,6,6,6,4,3,1] ∨ ConjugateTable ([7,6,6,5,1,1]++[4,4]) [8,6,6,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x154 : Both (rowsShape [8,6,6,6,4,3,1]) (six 8 8 8 8 1 1) := by
  have E := six_join (w:=[8,6,6,6,4,3,1]) sixNode49x153 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x75
  exact E

private theorem sixMotion49x76 : ([8,6,6,6,4,3,1]++[5,2,1,1]).Perm [11,8,7,6,5,4,1,1] ∨ ConjugateTable ([8,6,6,6,4,3,1]++[5,2,1,1]) [11,8,7,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x155 : Both (rowsShape [11,8,7,6,5,4,1,1]) (six 10 10 10 10 2 1) := by
  have E := six_join (w:=[11,8,7,6,5,4,1,1]) sixNode49x154 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion49x76
  exact E

private theorem sixPath49x48 : Both (rowsShape (finiteSourceRows 39)) (six 11 11 11 11 3 2) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion49x3
  exact E

private theorem sixMotion49x77 : ([5,3,1,1]++[4,4]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x156 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x77
  exact E

private theorem sixMotion49x78 : ([5,4,4,3,1,1]++[4,4]).Perm [5,4,4,4,4,3,1,1] ∨ ConjugateTable ([5,4,4,3,1,1]++[4,4]) [5,4,4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x157 : Both (rowsShape [5,4,4,4,4,3,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[5,4,4,4,4,3,1,1]) sixNode49x156 sixAtom4_4x2_2_2_2 (by decide) sixMotion49x78
  exact E

private theorem sixMotion49x79 : ([5,4,4,4,4,3,1,1]++[5,2,1]).Perm [11,8,7,6,2] ∨ ConjugateTable ([5,4,4,4,4,3,1,1]++[5,2,1]) [11,8,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode49x158 : Both (rowsShape [11,8,7,6,2]) (six 8 8 8 8 1 1) := by
  have E := six_join (w:=[11,8,7,6,2]) sixNode49x157 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion49x79
  exact E

private theorem sixMotion49x80 : ([11,8,7,6,2]++[5,4,1]).Perm [11,8,7,6,5,4,2,1] ∨ ConjugateTable ([11,8,7,6,2]++[5,4,1]) [11,8,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode49x159 : Both (rowsShape [11,8,7,6,5,4,2,1]) (six 10 10 10 10 3 1) := by
  have E := six_join (w:=[11,8,7,6,5,4,2,1]) sixNode49x158 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion49x80
  exact E

private theorem sixPath49x49 : Both (rowsShape (finiteSourceRows 39)) (six 11 11 11 11 4 1) := by
  have E := six_join (w:=(finiteSourceRows 39)) sixNode49x159 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion49x59
  exact E

theorem sixEx49_valid : ∀ x ∈ sixEx49, SixLabel.valid 39 x := by
  simp only [sixEx49,List.forall_mem_cons]
  exact ⟨sixPath49x0,
    sixPath49x1,
    sixPath49x2,
    sixPath49x3,
    sixPath49x4,
    sixPath49x5,
    sixPath49x6,
    sixPath49x7,
    sixPath49x8,
    sixPath49x9,
    sixPath49x10,
    sixPath49x11,
    sixPath49x12,
    sixPath49x13,
    sixPath49x14,
    sixPath49x15,
    sixPath49x16,
    sixPath49x17,
    sixPath49x18,
    sixPath49x19,
    sixPath49x20,
    sixPath49x21,
    sixPath49x22,
    sixPath49x23,
    sixPath49x24,
    sixPath49x25,
    sixPath49x26,
    sixPath49x27,
    sixPath49x28,
    sixPath49x29,
    sixPath49x30,
    sixPath49x31,
    sixPath49x32,
    sixPath49x33,
    sixPath49x34,
    sixPath49x35,
    sixPath49x36,
    sixPath49x37,
    sixPath49x38,
    sixPath49x39,
    sixPath49x40,
    sixPath49x41,
    sixPath49x42,
    sixPath49x43,
    sixPath49x44,
    sixPath49x45,
    sixPath49x46,
    sixPath49x47,
    sixPath49x48,
    sixPath49x49,by simp⟩

#print axioms sixEx49_valid
end
end KiwiLean.S0047.FiniteCore
