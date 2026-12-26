import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion46
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Low
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 46. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion46x0 : ([5,3,1,1]++[3,3,3,3]).Perm [8,6,6,1,1] ∨ ConjugateTable ([5,3,1,1]++[3,3,3,3]) [8,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x0 : Both (rowsShape [8,6,6,1,1]) (six 4 4 4 4 3 3) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3_3_3_3x2_2_2_2_2_2 (by decide) sixMotion46x0
  exact E

private theorem sixMotion46x1 : ([8,6,6,1,1]++[5,4,3]).Perm [8,6,6,5,4,3,1,1] ∨ ConjugateTable ([8,6,6,1,1]++[5,4,3]) [8,6,6,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x1 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 6 6 6 6 5 5) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x0 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixMotion46x2 : ([8,6,6,5,4,3,1,1]++[3,2,1]).Perm [11,8,7,5,4,3,1,1] ∨ ConjugateTable ([8,6,6,5,4,3,1,1]++[3,2,1]) [11,8,7,5,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x2 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 7 7 7 7 6 6) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixMotion46x3 : ([11,8,7,5,4,3,1,1]++[3,2,1]).Perm (finiteSourceRows 36) ∨ ConjugateTable ([11,8,7,5,4,3,1,1]++[3,2,1]) (finiteSourceRows 36) :=
  by decide +kernel

private theorem sixPath46x0 : Both (rowsShape (finiteSourceRows 36)) (six 8 8 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x4 : ([5,3,3,1]++[3,3,3,1]).Perm [8,6,6,1,1] ∨ ConjugateTable ([5,3,3,1]++[3,3,3,1]) [8,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x3 : Both (rowsShape [8,6,6,1,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion46x4
  exact E

private theorem sixNode46x4 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 6 6 6 6 6 4) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x3 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x5 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 7 7 7 7 7 5) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x1 : Both (rowsShape (finiteSourceRows 36)) (six 8 8 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x5 : ([3,3,3,1]++[5,3,3,1]).Perm [8,6,6,1,1] ∨ ConjugateTable ([3,3,3,1]++[5,3,3,1]) [8,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x6 : Both (rowsShape [8,6,6,1,1]) (six 5 4 4 3 3 3) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion46x5
  exact E

private theorem sixNode46x7 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 7 6 6 5 5 5) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x6 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x8 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 7 7 6 6 6) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x2 : Both (rowsShape (finiteSourceRows 36)) (six 9 8 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x6 : ([3,3,3,1,1]++[5,3,3]).Perm [8,6,6,1,1] ∨ ConjugateTable ([3,3,3,1,1]++[5,3,3]) [8,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x9 : Both (rowsShape [8,6,6,1,1]) (six 5 4 4 4 3 2) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom3_3_3_1_1x3_2_2_2_1_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion46x6
  exact E

private theorem sixNode46x10 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 7 6 6 6 5 4) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x9 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x11 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 7 7 7 6 5) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x3 : Both (rowsShape (finiteSourceRows 36)) (six 9 8 8 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x7 : ([4,4,2,1]++[1]).Perm [4,4,2,1,1] ∨ ConjugateTable ([4,4,2,1]++[1]) [4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x12 : Both (rowsShape [4,4,2,1,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion46x7
  exact E

private theorem sixMotion46x8 : ([4,4,2,1,1]++[4,4,3]).Perm [8,6,5,4] ∨ ConjugateTable ([4,4,2,1,1]++[4,4,3]) [8,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x13 : Both (rowsShape [8,6,5,4]) (six 5 4 4 4 4 2) := by
  have E := six_join (w:=[8,6,5,4]) sixNode46x12 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion46x8
  exact E

private theorem sixMotion46x9 : ([8,6,5,4]++[6,3,1,1]).Perm [8,6,6,5,4,3,1,1] ∨ ConjugateTable ([8,6,5,4]++[6,3,1,1]) [8,6,6,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x14 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 7 6 6 6 6 3) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x13 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion46x9
  exact E

private theorem sixNode46x15 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 7 7 7 7 4) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x4 : Both (rowsShape (finiteSourceRows 36)) (six 9 8 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x16 : Both (rowsShape [8,6,6,1,1]) (six 5 5 3 3 3 3) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion46x5
  exact E

private theorem sixNode46x17 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 7 7 5 5 5 5) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x16 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x18 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 6 6 6 6) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x5 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x19 : Both (rowsShape [8,6,6,1,1]) (six 5 5 4 3 3 2) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom3_3_3_1_1x3_3_2_1_1_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion46x6
  exact E

private theorem sixNode46x20 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 7 7 6 5 5 4) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x19 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x21 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 7 6 6 5) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x6 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 8 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x10 : ([3,3,3,3]++[5,3,1,1]).Perm [8,6,6,1,1] ∨ ConjugateTable ([3,3,3,3]++[5,3,1,1]) [8,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x22 : Both (rowsShape [8,6,6,1,1]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom3_3_3_3x3_3_2_2_1_1 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion46x10
  exact E

private theorem sixNode46x23 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 7 7 6 6 4 4) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x22 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x24 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 7 7 5 5) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x7 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x11 : ([3,3,1,1]++[4,3,2,1]).Perm [4,3,3,3,2,1,1,1] ∨ ConjugateTable ([3,3,1,1]++[4,3,2,1]) [4,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x25 : Both (rowsShape [4,3,3,3,2,1,1,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[4,3,3,3,2,1,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion46x11
  exact E

private theorem sixMotion46x12 : ([4,3,3,3,2,1,1,1]++[4,4,3]).Perm [11,8,7,3] ∨ ConjugateTable ([4,3,3,3,2,1,1,1]++[4,4,3]) [11,8,7,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x26 : Both (rowsShape [11,8,7,3]) (six 6 6 5 5 4 3) := by
  have E := six_join (w:=[11,8,7,3]) sixNode46x25 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion46x12
  exact E

private theorem sixMotion46x13 : ([11,8,7,3]++[5,4,1,1]).Perm [11,8,7,5,4,3,1,1] ∨ ConjugateTable ([11,8,7,3]++[5,4,1,1]) [11,8,7,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x27 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 7 7 6 4) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x26 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion46x13
  exact E

private theorem sixPath46x8 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 8 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x28 : Both (rowsShape [4,3,3,3,2,1,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion46x11
  exact E

private theorem sixNode46x29 : Both (rowsShape [11,8,7,3]) (six 6 6 5 5 5 2) := by
  have E := six_join (w:=[11,8,7,3]) sixNode46x28 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion46x12
  exact E

private theorem sixNode46x30 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 7 7 7 3) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x29 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion46x13
  exact E

private theorem sixPath46x9 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 8 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x31 : Both (rowsShape [8,6,6,1,1]) (six 5 5 5 3 2 2) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom5_3_3_1x3_3_3_1_1_1 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion46x4
  exact E

private theorem sixNode46x32 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 7 7 7 5 4 4) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x31 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x33 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 6 5 5) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x10 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x14 : ([4,3,2]++[3,3,1,1,1]).Perm [4,3,3,3,2,1,1,1] ∨ ConjugateTable ([4,3,2]++[3,3,1,1,1]) [4,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x34 : Both (rowsShape [4,3,3,3,2,1,1,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[4,3,3,3,2,1,1,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_1_1_1x2_2_2_1_1_1 (by decide) sixMotion46x14
  exact E

private theorem sixNode46x35 : Both (rowsShape [11,8,7,3]) (six 6 6 6 4 4 3) := by
  have E := six_join (w:=[11,8,7,3]) sixNode46x34 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion46x12
  exact E

private theorem sixNode46x36 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 6 6 4) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x35 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion46x13
  exact E

private theorem sixPath46x11 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x15 : ([3,3,2,1]++[4,3,3]).Perm [4,3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[4,3,3]) [4,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x37 : Both (rowsShape [4,3,3,3,3,2,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[4,3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion46x15
  exact E

private theorem sixMotion46x16 : ([4,3,3,3,3,2,1]++[4,4,1,1]).Perm [11,8,7,3] ∨ ConjugateTable ([4,3,3,3,3,2,1]++[4,4,1,1]) [11,8,7,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x38 : Both (rowsShape [11,8,7,3]) (six 6 6 6 5 3 3) := by
  have E := six_join (w:=[11,8,7,3]) sixNode46x37 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion46x16
  exact E

private theorem sixNode46x39 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 7 5 4) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x38 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion46x13
  exact E

private theorem sixPath46x12 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x17 : ([4,3,2]++[2,2]).Perm [5,5,2,1] ∨ ConjugateTable ([4,3,2]++[2,2]) [5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x40 : Both (rowsShape [5,5,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion46x17
  exact E

private theorem sixMotion46x18 : ([5,5,2,1]++[5,4,1,1]).Perm [5,5,5,4,2,1,1,1] ∨ ConjugateTable ([5,5,2,1]++[5,4,1,1]) [5,5,5,4,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x41 : Both (rowsShape [5,5,5,4,2,1,1,1]) (six 5 5 5 4 3 2) := by
  have E := six_join (w:=[5,5,5,4,2,1,1,1]) sixNode46x40 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion46x18
  exact E

private theorem sixMotion46x19 : ([5,5,5,4,2,1,1,1]++[5,3,3]).Perm [11,8,7,5,4] ∨ ConjugateTable ([5,5,5,4,2,1,1,1]++[5,3,3]) [11,8,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x42 : Both (rowsShape [11,8,7,5,4]) (six 7 7 7 6 5 3) := by
  have E := six_join (w:=[11,8,7,5,4]) sixNode46x41 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion46x19
  exact E

private theorem sixMotion46x20 : ([11,8,7,5,4]++[3,1,1]).Perm [11,8,7,5,4,3,1,1] ∨ ConjugateTable ([11,8,7,5,4]++[3,1,1]) [11,8,7,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x43 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 7 6 3) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x42 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion46x20
  exact E

private theorem sixPath46x13 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x44 : Both (rowsShape [4,3,3,3,3,2,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion46x15
  exact E

private theorem sixNode46x45 : Both (rowsShape [11,8,7,3]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[11,8,7,3]) sixNode46x44 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion46x16
  exact E

private theorem sixNode46x46 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 7 7 2) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x45 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion46x13
  exact E

private theorem sixPath46x14 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x21 : ([5,3,2]++[3,3,3,1]).Perm [5,3,3,3,3,2,1] ∨ ConjugateTable ([5,3,2]++[3,3,3,1]) [5,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x47 : Both (rowsShape [5,3,3,3,3,2,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[5,3,3,3,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion46x21
  exact E

private theorem sixMotion46x22 : ([5,3,3,3,3,2,1]++[4,4,1,1]).Perm [11,8,7,3,1] ∨ ConjugateTable ([5,3,3,3,3,2,1]++[4,4,1,1]) [11,8,7,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x48 : Both (rowsShape [11,8,7,3,1]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[11,8,7,3,1]) sixNode46x47 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion46x22
  exact E

private theorem sixMotion46x23 : ([11,8,7,3,1]++[5,4,1]).Perm [11,8,7,5,4,3,1,1] ∨ ConjugateTable ([11,8,7,3,1]++[5,4,1]) [11,8,7,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x49 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 8 4 4) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x48 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion46x23
  exact E

private theorem sixPath46x15 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 9 5 5) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x50 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 8 5 3) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x48 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion46x23
  exact E

private theorem sixPath46x16 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 9 6 4) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x51 : Both (rowsShape [11,8,7,3,1]) (six 6 6 6 6 4 2) := by
  have E := six_join (w:=[11,8,7,3,1]) sixNode46x47 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion46x22
  exact E

private theorem sixNode46x52 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 8 6 2) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x51 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion46x23
  exact E

private theorem sixPath46x17 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 9 7 3) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x53 : Both (rowsShape [5,3,3,3,3,2,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[5,3,3,3,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion46x21
  exact E

private theorem sixNode46x54 : Both (rowsShape [11,8,7,3,1]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[11,8,7,3,1]) sixNode46x53 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion46x22
  exact E

private theorem sixNode46x55 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 8 8 8 8 7 1) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x54 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion46x23
  exact E

private theorem sixPath46x18 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 9 8 2) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x24 : ([4,3,3,1]++[5,3,2]).Perm [5,4,3,3,3,2,1] ∨ ConjugateTable ([4,3,3,1]++[5,3,2]) [5,4,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x56 : Both (rowsShape [5,4,3,3,3,2,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[5,4,3,3,3,2,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion46x24
  exact E

private theorem sixMotion46x25 : ([5,4,3,3,3,2,1]++[4,4,1,1]).Perm [11,8,7,4,1] ∨ ConjugateTable ([5,4,3,3,3,2,1]++[4,4,1,1]) [11,8,7,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x57 : Both (rowsShape [11,8,7,4,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[11,8,7,4,1]) sixNode46x56 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion46x25
  exact E

private theorem sixMotion46x26 : ([11,8,7,4,1]++[5,3,2]).Perm [11,8,7,5,4,3,2,1] ∨ ConjugateTable ([11,8,7,4,1]++[5,3,2]) [11,8,7,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x58 : Both (rowsShape [11,8,7,5,4,3,2,1]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[11,8,7,5,4,3,2,1]) sixNode46x57 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion46x26
  exact E

private theorem sixMotion46x27 : ([11,8,7,5,4,3,2,1]++[3,1,1]).Perm (finiteSourceRows 36) ∨ ConjugateTable ([11,8,7,5,4,3,2,1]++[3,1,1]) (finiteSourceRows 36) :=
  by decide +kernel

private theorem sixPath46x19 : Both (rowsShape (finiteSourceRows 36)) (six 9 9 9 9 9 1) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x58 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion46x27
  exact E

private theorem sixNode46x59 : Both (rowsShape [8,6,6,1,1]) (six 6 4 3 3 3 3) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom3_3_3_1x4_2_1_1_1_1 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion46x5
  exact E

private theorem sixNode46x60 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 8 6 5 5 5 5) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x59 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x61 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 9 7 6 6 6 6) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x20 : Both (rowsShape (finiteSourceRows 36)) (six 10 8 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixNode46x62 : Both (rowsShape [8,6,6,1,1]) (six 6 4 4 4 2 2) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom5_3_3_1x4_2_2_2_1_1 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion46x4
  exact E

private theorem sixNode46x63 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 8 6 6 6 4 4) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x62 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x64 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 9 7 7 7 5 5) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x21 : Both (rowsShape (finiteSourceRows 36)) (six 10 8 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x28 : ([5,3,1,1]++[4,4]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x65 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion46x28
  exact E

private theorem sixMotion46x29 : ([5,4,4,3,1,1]++[4,4]).Perm [8,6,6,5,1] ∨ ConjugateTable ([5,4,4,3,1,1]++[4,4]) [8,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x66 : Both (rowsShape [8,6,6,5,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[8,6,6,5,1]) sixNode46x65 sixAtom4_4x2_2_2_2 (by decide) sixMotion46x29
  exact E

private theorem sixMotion46x30 : ([8,6,6,5,1]++[4,3,1]).Perm [8,6,6,5,4,3,1,1] ∨ ConjugateTable ([8,6,6,5,1]++[4,3,1]) [8,6,6,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x67 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 8 8 8 8 1 1) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x66 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion46x30
  exact E

private theorem sixNode46x68 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 9 9 9 9 2 2) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x22 : Both (rowsShape (finiteSourceRows 36)) (six 10 10 10 10 3 3) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x31 : ([5,3,2]++[4,4]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x69 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion46x31
  exact E

private theorem sixMotion46x32 : ([5,5,4,3,1]++[5,2,1]).Perm [5,5,5,4,3,2,1,1] ∨ ConjugateTable ([5,5,4,3,1]++[5,2,1]) [5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x70 : Both (rowsShape [5,5,5,4,3,2,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[5,5,5,4,3,2,1,1]) sixNode46x69 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion46x32
  exact E

private theorem sixMotion46x33 : ([5,5,5,4,3,2,1,1]++[5,3,1]).Perm [11,8,7,5,4] ∨ ConjugateTable ([5,5,5,4,3,2,1,1]++[5,3,1]) [11,8,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x71 : Both (rowsShape [11,8,7,5,4]) (six 8 8 8 8 2 1) := by
  have E := six_join (w:=[11,8,7,5,4]) sixNode46x70 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion46x33
  exact E

private theorem sixNode46x72 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 9 9 9 9 3 1) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x71 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion46x20
  exact E

private theorem sixPath46x23 : Both (rowsShape (finiteSourceRows 36)) (six 10 10 10 10 4 2) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

private theorem sixMotion46x34 : ([5,3,2]++[4,4]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x73 : Both (rowsShape [5,4,4,3,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion46x34
  exact E

private theorem sixMotion46x35 : ([5,4,4,3,2]++[4,3,1]).Perm [8,7,6,4,1] ∨ ConjugateTable ([5,4,4,3,2]++[4,3,1]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x74 : Both (rowsShape [8,7,6,4,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode46x73 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion46x35
  exact E

private theorem sixMotion46x36 : ([8,7,6,4,1]++[5,3,2]).Perm [8,7,6,5,4,3,2,1] ∨ ConjugateTable ([8,7,6,4,1]++[5,3,2]) [8,7,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode46x75 : Both (rowsShape [8,7,6,5,4,3,2,1]) (six 8 8 8 8 3 1) := by
  have E := six_join (w:=[8,7,6,5,4,3,2,1]) sixNode46x74 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion46x36
  exact E

private theorem sixMotion46x37 : ([8,7,6,5,4,3,2,1]++[3,1,1]).Perm [11,8,7,5,4,3,2,1] ∨ ConjugateTable ([8,7,6,5,4,3,2,1]++[3,1,1]) [11,8,7,5,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode46x76 : Both (rowsShape [11,8,7,5,4,3,2,1]) (six 9 9 9 9 4 1) := by
  have E := six_join (w:=[11,8,7,5,4,3,2,1]) sixNode46x75 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion46x37
  exact E

private theorem sixPath46x24 : Both (rowsShape (finiteSourceRows 36)) (six 10 10 10 10 5 1) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x76 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion46x27
  exact E

private theorem sixNode46x77 : Both (rowsShape [8,6,6,1,1]) (six 7 3 3 3 3 3) := by
  have E := six_join (w:=[8,6,6,1,1]) sixAtom5_3_1_1x5_1_1_1_1_1 sixAtom3_3_3_3x2_2_2_2_2_2 (by decide) sixMotion46x0
  exact E

private theorem sixNode46x78 : Both (rowsShape [8,6,6,5,4,3,1,1]) (six 9 5 5 5 5 5) := by
  have E := six_join (w:=[8,6,6,5,4,3,1,1]) sixNode46x77 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion46x1
  exact E

private theorem sixNode46x79 : Both (rowsShape [11,8,7,5,4,3,1,1]) (six 10 6 6 6 6 6) := by
  have E := six_join (w:=[11,8,7,5,4,3,1,1]) sixNode46x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x2
  exact E

private theorem sixPath46x25 : Both (rowsShape (finiteSourceRows 36)) (six 11 7 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 36)) sixNode46x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion46x3
  exact E

theorem sixEx46_valid : ∀ x ∈ sixEx46, SixLabel.valid 36 x := by
  simp only [sixEx46,List.forall_mem_cons]
  exact ⟨sixPath46x0,
    sixPath46x1,
    sixPath46x2,
    sixPath46x3,
    sixPath46x4,
    sixPath46x5,
    sixPath46x6,
    sixPath46x7,
    sixPath46x8,
    sixPath46x9,
    sixPath46x10,
    sixPath46x11,
    sixPath46x12,
    sixPath46x13,
    sixPath46x14,
    sixPath46x15,
    sixPath46x16,
    sixPath46x17,
    sixPath46x18,
    sixPath46x19,
    sixPath46x20,
    sixPath46x21,
    sixPath46x22,
    sixPath46x23,
    sixPath46x24,
    sixPath46x25,by simp⟩

#print axioms sixEx46_valid
end
end KiwiLean.S0047.FiniteCore
