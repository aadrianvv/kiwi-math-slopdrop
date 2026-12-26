import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion26
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 29. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion29x0 : ([4,4,2,1]++[5,3,3,1]).Perm [8,6,5,3,1] ∨ ConjugateTable ([4,4,2,1]++[5,3,3,1]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x0 : Both (rowsShape [8,6,5,3,1]) (six 4 4 4 4 4 3) := by
  have E := six_join (w:=[8,6,5,3,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion29x0
  exact E

private theorem sixMotion29x1 : ([8,6,5,3,1]++[3,2,1]).Perm (finiteSourceRows 19) ∨ ConjugateTable ([8,6,5,3,1]++[3,2,1]) (finiteSourceRows 19) :=
  by decide +kernel

private theorem sixPath29x0 : Both (rowsShape (finiteSourceRows 19)) (six 5 5 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x0 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x1 : Both (rowsShape [8,6,5,3,1]) (six 5 4 4 4 3 3) := by
  have E := six_join (w:=[8,6,5,3,1]) sixAtom4_4_2_1x3_2_2_2_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion29x0
  exact E

private theorem sixPath29x1 : Both (rowsShape (finiteSourceRows 19)) (six 6 5 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x2 : ([4,4,2,1]++[1]).Perm [4,4,2,1,1] ∨ ConjugateTable ([4,4,2,1]++[1]) [4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x2 : Both (rowsShape [4,4,2,1,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion29x2
  exact E

private theorem sixMotion29x3 : ([4,4,2,1,1]++[5,3,3]).Perm [8,6,5,3,1] ∨ ConjugateTable ([4,4,2,1,1]++[5,3,3]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x3 : Both (rowsShape [8,6,5,3,1]) (six 5 4 4 4 4 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x2 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion29x3
  exact E

private theorem sixPath29x2 : Both (rowsShape (finiteSourceRows 19)) (six 6 5 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x4 : Both (rowsShape [8,6,5,3,1]) (six 5 5 4 3 3 3) := by
  have E := six_join (w:=[8,6,5,3,1]) sixAtom4_4_2_1x3_3_2_1_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion29x0
  exact E

private theorem sixPath29x3 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x4 : ([4,3,1]++[2,2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,1]++[2,2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x5 : Both (rowsShape [5,4,2,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion29x4
  exact E

private theorem sixMotion29x5 : ([5,4,2,1]++[4,3,3,1]).Perm [8,6,5,3,1] ∨ ConjugateTable ([5,4,2,1]++[4,3,3,1]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x6 : Both (rowsShape [8,6,5,3,1]) (six 5 5 4 4 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x5 ⟨true,sixAtom4_3_3_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion29x5
  exact E

private theorem sixPath29x4 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x6 : ([3,2,2,1]++[5,2,2,1]).Perm [8,6,2,1,1] ∨ ConjugateTable ([3,2,2,1]++[5,2,2,1]) [8,6,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x7 : Both (rowsShape [8,6,2,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[8,6,2,1,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion29x6
  exact E

private theorem sixMotion29x7 : ([8,6,2,1,1]++[5,3,3]).Perm (finiteSourceRows 19) ∨ ConjugateTable ([8,6,2,1,1]++[5,3,3]) (finiteSourceRows 19) :=
  by decide +kernel

private theorem sixPath29x5 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x7 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion29x7
  exact E

private theorem sixMotion29x8 : ([4,3,2]++[2,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2]++[2,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x8 : Both (rowsShape [5,4,2,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion29x8
  exact E

private theorem sixNode29x9 : Both (rowsShape [8,6,5,3,1]) (six 5 5 5 3 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x8 ⟨true,sixAtom4_3_3_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion29x5
  exact E

private theorem sixPath29x6 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x9 : ([5,3,2]++[2,1]).Perm [5,4,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,1]) [5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x10 : Both (rowsShape [5,4,2,1,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion29x9
  exact E

private theorem sixMotion29x10 : ([5,4,2,1,1]++[4,3,3]).Perm [8,6,5,3,1] ∨ ConjugateTable ([5,4,2,1,1]++[4,3,3]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x11 : Both (rowsShape [8,6,5,3,1]) (six 5 5 5 4 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x10 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion29x10
  exact E

private theorem sixPath29x7 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x12 : Both (rowsShape [8,6,5,3,1]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x10 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion29x10
  exact E

private theorem sixPath29x8 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x11 : ([4,2,2,1]++[4,4,1,1]).Perm [8,5,3,3] ∨ ConjugateTable ([4,2,2,1]++[4,4,1,1]) [8,5,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x13 : Both (rowsShape [8,5,3,3]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[8,5,3,3]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x11
  exact E

private theorem sixMotion29x12 : ([8,5,3,3]++[6,2,1,1]).Perm (finiteSourceRows 19) ∨ ConjugateTable ([8,5,3,3]++[6,2,1,1]) (finiteSourceRows 19) :=
  by decide +kernel

private theorem sixPath29x9 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x13 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion29x12
  exact E

private theorem sixMotion29x13 : ([5,3,2]++[4,4]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x14 : Both (rowsShape [5,4,4,3,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x13
  exact E

private theorem sixMotion29x14 : ([5,4,4,3,2]++[3,1,1]).Perm [8,6,5,3,1] ∨ ConjugateTable ([5,4,4,3,2]++[3,1,1]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x15 : Both (rowsShape [8,6,5,3,1]) (six 5 5 5 5 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x14 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x10 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x15 : ([5,3,2]++[2,2]).Perm [5,5,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,2]) [5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x16 : Both (rowsShape [5,5,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion29x15
  exact E

private theorem sixMotion29x16 : ([5,5,2,1,1]++[4,3,3]).Perm [8,6,5,3,2] ∨ ConjugateTable ([5,5,2,1,1]++[4,3,3]) [8,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x17 : Both (rowsShape [8,6,5,3,2]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x16 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion29x16
  exact E

private theorem sixMotion29x17 : ([8,6,5,3,2]++[3,1,1]).Perm (finiteSourceRows 19) ∨ ConjugateTable ([8,6,5,3,2]++[3,1,1]) (finiteSourceRows 19) :=
  by decide +kernel

private theorem sixPath29x11 : Both (rowsShape (finiteSourceRows 19)) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x17 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x18 : Both (rowsShape [8,6,5,3,1]) (six 6 4 4 3 3 3) := by
  have E := six_join (w:=[8,6,5,3,1]) sixAtom4_4_2_1x4_2_2_1_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion29x0
  exact E

private theorem sixPath29x12 : Both (rowsShape (finiteSourceRows 19)) (six 7 5 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x19 : Both (rowsShape [4,4,2,1,1]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x3_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion29x2
  exact E

private theorem sixNode29x20 : Both (rowsShape [8,6,5,3,1]) (six 6 4 4 4 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x19 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion29x3
  exact E

private theorem sixPath29x13 : Both (rowsShape (finiteSourceRows 19)) (six 7 5 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x18 : ([4,3,3,1]++[2]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,3,1]++[2]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x21 : Both (rowsShape [4,3,3,2,1]) (six 4 2 2 2 2 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom2x2 (by decide) sixMotion29x18
  exact E

private theorem sixMotion29x19 : ([4,3,3,2,1]++[5,4,1]).Perm [8,6,5,3,1] ∨ ConjugateTable ([4,3,3,2,1]++[5,4,1]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x22 : Both (rowsShape [8,6,5,3,1]) (six 6 4 4 4 4 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x21 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion29x19
  exact E

private theorem sixPath29x14 : Both (rowsShape (finiteSourceRows 19)) (six 7 5 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x23 : Both (rowsShape [8,6,5,3,1]) (six 6 5 3 3 3 3) := by
  have E := six_join (w:=[8,6,5,3,1]) sixAtom4_4_2_1x4_3_1_1_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion29x0
  exact E

private theorem sixPath29x15 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x24 : Both (rowsShape [4,4,2,1,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x3_3_2_1_1_1 sixAtom1x1 (by decide) sixMotion29x2
  exact E

private theorem sixNode29x25 : Both (rowsShape [8,6,5,3,1]) (six 6 5 4 3 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x24 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion29x3
  exact E

private theorem sixPath29x16 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x20 : ([5,3,1]++[4,4]).Perm [5,4,4,3,1] ∨ ConjugateTable ([5,3,1]++[4,4]) [5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x26 : Both (rowsShape [5,4,4,3,1]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x20
  exact E

private theorem sixMotion29x21 : ([5,4,4,3,1]++[3,2,1]).Perm [8,6,5,3,1] ∨ ConjugateTable ([5,4,4,3,1]++[3,2,1]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x27 : Both (rowsShape [8,6,5,3,1]) (six 6 5 4 4 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x17 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x22 : ([4,3,1]++[3,2]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,1]++[3,2]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x28 : Both (rowsShape [4,3,3,2,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion29x22
  exact E

private theorem sixNode29x29 : Both (rowsShape [8,6,5,3,1]) (six 6 5 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x28 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion29x19
  exact E

private theorem sixPath29x18 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x30 : Both (rowsShape [8,5,3,3]) (six 5 4 3 3 3 1) := by
  have E := six_join (w:=[8,5,3,3]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x11
  exact E

private theorem sixPath29x19 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x30 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion29x12
  exact E

private theorem sixMotion29x23 : ([5,4,1]++[4,3]).Perm [5,4,4,3,1] ∨ ConjugateTable ([5,4,1]++[4,3]) [5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x31 : Both (rowsShape [5,4,4,3,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x23
  exact E

private theorem sixNode29x32 : Both (rowsShape [8,6,5,3,1]) (six 6 5 5 3 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x20 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x24 : ([4,3,3]++[2,1]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,3]++[2,1]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x33 : Both (rowsShape [4,3,3,2,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion29x24
  exact E

private theorem sixNode29x34 : Both (rowsShape [8,6,5,3,1]) (six 6 5 5 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x33 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion29x19
  exact E

private theorem sixPath29x21 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x35 : Both (rowsShape [5,4,4,3,2]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x36 : Both (rowsShape [8,6,5,3,1]) (six 6 5 5 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x35 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x22 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x25 : ([5,3,2]++[3,1]).Perm [5,4,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,1]) [5,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x37 : Both (rowsShape [5,4,3,1,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion29x25
  exact E

private theorem sixMotion29x26 : ([5,4,3,1,1]++[5,3,2]).Perm [8,6,5,3,2] ∨ ConjugateTable ([5,4,3,1,1]++[5,3,2]) [8,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x38 : Both (rowsShape [8,6,5,3,2]) (six 6 5 5 4 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x37 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x23 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 6 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x38 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x27 : ([5,3,2]++[3,1,1]).Perm [5,3,3,2,1,1] ∨ ConjugateTable ([5,3,2]++[3,1,1]) [5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x39 : Both (rowsShape [5,3,3,2,1,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[5,3,3,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion29x27
  exact E

private theorem sixMotion29x28 : ([5,3,3,2,1,1]++[4,4]).Perm [8,6,5,3,1] ∨ ConjugateTable ([5,3,3,2,1,1]++[4,4]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x40 : Both (rowsShape [8,6,5,3,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x39 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x28
  exact E

private theorem sixPath29x24 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 6 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x29 : ([5,3,2]++[5,4]).Perm [5,5,4,3,2] ∨ ConjugateTable ([5,3,2]++[5,4]) [5,5,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x41 : Both (rowsShape [5,5,4,3,2]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4x3_2_2_2 (by decide) sixMotion29x29
  exact E

private theorem sixMotion29x30 : ([5,5,4,3,2]++[3,1,1]).Perm [8,6,5,3,2] ∨ ConjugateTable ([5,5,4,3,2]++[3,1,1]) [8,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x42 : Both (rowsShape [8,6,5,3,2]) (six 6 5 5 5 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x41 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x25 : Both (rowsShape (finiteSourceRows 19)) (six 7 6 6 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x42 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x31 : ([4,3,1]++[3,1]).Perm [4,3,3,1,1] ∨ ConjugateTable ([4,3,1]++[3,1]) [4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x43 : Both (rowsShape [4,3,3,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion29x31
  exact E

private theorem sixMotion29x32 : ([4,3,3,1,1]++[5,4,2]).Perm [8,6,5,3,1] ∨ ConjugateTable ([4,3,3,1,1]++[5,4,2]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x44 : Both (rowsShape [8,6,5,3,1]) (six 6 6 3 3 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x43 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion29x32
  exact E

private theorem sixPath29x26 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x33 : ([4,3,1]++[5,4]).Perm [5,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[5,4]) [5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x45 : Both (rowsShape [5,4,4,3,1]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4x3_3_2_1 (by decide) sixMotion29x33
  exact E

private theorem sixNode29x46 : Both (rowsShape [8,6,5,3,1]) (six 6 6 4 3 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x27 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x47 : Both (rowsShape [4,3,3,2,1]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion29x24
  exact E

private theorem sixNode29x48 : Both (rowsShape [8,6,5,3,1]) (six 6 6 4 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x47 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion29x19
  exact E

private theorem sixPath29x28 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x49 : Both (rowsShape [5,4,4,3,2]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x50 : Both (rowsShape [8,6,5,3,1]) (six 6 6 4 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x49 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x29 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x51 : Both (rowsShape [5,4,3,1,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_2 (by decide) sixMotion29x25
  exact E

private theorem sixNode29x52 : Both (rowsShape [8,6,5,3,2]) (six 6 6 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x51 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x30 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x52 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x53 : Both (rowsShape [5,4,4,3,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4x3_3_3 (by decide) sixMotion29x33
  exact E

private theorem sixNode29x54 : Both (rowsShape [8,6,5,3,1]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x31 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x34 : ([3,3,2]++[2,1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2]++[2,1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x55 : Both (rowsShape [5,4,2]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion29x34
  exact E

private theorem sixMotion29x35 : ([5,4,2]++[4,3]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,4,2]++[4,3]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x56 : Both (rowsShape [5,4,4,3,2]) (six 5 5 4 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x55 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x35
  exact E

private theorem sixNode29x57 : Both (rowsShape [8,6,5,3,1]) (six 6 6 5 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x56 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x32 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x36 : ([4,3,1]++[4,2]).Perm [5,4,3,2] ∨ ConjugateTable ([4,3,1]++[4,2]) [5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x58 : Both (rowsShape [5,4,3,2]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion29x36
  exact E

private theorem sixMotion29x37 : ([5,4,3,2]++[5,3,1,1]).Perm [8,6,5,3,2] ∨ ConjugateTable ([5,4,3,2]++[5,3,1,1]) [8,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x59 : Both (rowsShape [8,6,5,3,2]) (six 6 6 5 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x58 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion29x37
  exact E

private theorem sixPath29x33 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 6 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x59 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x38 : ([4,3,1]++[4,3]).Perm [4,4,3,3,1] ∨ ConjugateTable ([4,3,1]++[4,3]) [4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x60 : Both (rowsShape [4,4,3,3,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x38
  exact E

private theorem sixMotion29x39 : ([4,4,3,3,1]++[5,2,1]).Perm [8,6,5,3,1] ∨ ConjugateTable ([4,4,3,3,1]++[5,2,1]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x61 : Both (rowsShape [8,6,5,3,1]) (six 6 6 5 4 1 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x60 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion29x39
  exact E

private theorem sixPath29x34 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 6 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x40 : ([3,3,2]++[2,2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2]++[2,2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x62 : Both (rowsShape [5,5,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion29x40
  exact E

private theorem sixMotion29x41 : ([5,5,2]++[4,3]).Perm [5,5,4,3,2] ∨ ConjugateTable ([5,5,2]++[4,3]) [5,5,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x63 : Both (rowsShape [5,5,4,3,2]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixNode29x62 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x41
  exact E

private theorem sixNode29x64 : Both (rowsShape [8,6,5,3,2]) (six 6 6 5 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x63 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x35 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 6 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x64 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x42 : ([3,3,2]++[4,4]).Perm [5,5,4,2] ∨ ConjugateTable ([3,3,2]++[4,4]) [5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x65 : Both (rowsShape [5,5,4,2]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[5,5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x42
  exact E

private theorem sixMotion29x43 : ([5,5,4,2]++[3,3,1,1]).Perm [8,6,5,3,2] ∨ ConjugateTable ([5,5,4,2]++[3,3,1,1]) [8,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x66 : Both (rowsShape [8,6,5,3,2]) (six 6 6 5 5 1 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x65 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion29x43
  exact E

private theorem sixPath29x36 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 6 6 2 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x66 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x44 : ([4,3,2]++[5,4]).Perm [5,4,4,3,2] ∨ ConjugateTable ([4,3,2]++[5,4]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x67 : Both (rowsShape [5,4,4,3,2]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4x3_3_3 (by decide) sixMotion29x44
  exact E

private theorem sixNode29x68 : Both (rowsShape [8,6,5,3,1]) (six 6 6 6 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x67 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x37 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 7 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x45 : ([5,2,1,1]++[3,3]).Perm [5,3,3,2,1,1] ∨ ConjugateTable ([5,2,1,1]++[3,3]) [5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x69 : Both (rowsShape [5,3,3,2,1,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,3,3,2,1,1]) sixAtom5_2_1_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion29x45
  exact E

private theorem sixNode29x70 : Both (rowsShape [8,6,5,3,1]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x69 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x28
  exact E

private theorem sixPath29x38 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 7 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x46 : ([4,3,2]++[5,5]).Perm [5,5,4,3,2] ∨ ConjugateTable ([4,3,2]++[5,5]) [5,5,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x71 : Both (rowsShape [5,5,4,3,2]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion29x46
  exact E

private theorem sixNode29x72 : Both (rowsShape [8,6,5,3,2]) (six 6 6 6 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x71 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x39 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 7 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x72 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x47 : ([5,3,2]++[3,3]).Perm [5,5,4,1,1] ∨ ConjugateTable ([5,3,2]++[3,3]) [5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x73 : Both (rowsShape [5,5,4,1,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion29x47
  exact E

private theorem sixMotion29x48 : ([5,5,4,1,1]++[3,3,2]).Perm [8,6,5,3,2] ∨ ConjugateTable ([5,5,4,1,1]++[3,3,2]) [8,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x74 : Both (rowsShape [8,6,5,3,2]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x73 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x48
  exact E

private theorem sixPath29x40 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 7 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x49 : ([5,2,1,1]++[4,4]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,2,1,1]++[4,4]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x75 : Both (rowsShape [5,4,4,2,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_2_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x49
  exact E

private theorem sixMotion29x50 : ([5,4,4,2,1,1]++[2,2]).Perm [8,6,3,3,1] ∨ ConjugateTable ([5,4,4,2,1,1]++[2,2]) [8,6,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x76 : Both (rowsShape [8,6,3,3,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[8,6,3,3,1]) sixNode29x75 sixAtom2_2x1_1_1_1 (by decide) sixMotion29x50
  exact E

private theorem sixMotion29x51 : ([8,6,3,3,1]++[5,2,1]).Perm (finiteSourceRows 19) ∨ ConjugateTable ([8,6,3,3,1]++[5,2,1]) (finiteSourceRows 19) :=
  by decide +kernel

private theorem sixPath29x41 : Both (rowsShape (finiteSourceRows 19)) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x76 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion29x51
  exact E

private theorem sixNode29x77 : Both (rowsShape [8,6,5,3,1]) (six 7 4 3 3 3 3) := by
  have E := six_join (w:=[8,6,5,3,1]) sixAtom4_4_2_1x5_2_1_1_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion29x0
  exact E

private theorem sixPath29x42 : Both (rowsShape (finiteSourceRows 19)) (six 8 5 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x77 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x78 : Both (rowsShape [4,4,2,1,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x4_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion29x2
  exact E

private theorem sixNode29x79 : Both (rowsShape [8,6,5,3,1]) (six 7 4 4 3 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x78 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion29x3
  exact E

private theorem sixPath29x43 : Both (rowsShape (finiteSourceRows 19)) (six 8 5 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x52 : ([5,3,2]++[3]).Perm [5,3,3,2] ∨ ConjugateTable ([5,3,2]++[3]) [5,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x80 : Both (rowsShape [5,3,3,2]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[5,3,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion29x52
  exact E

private theorem sixMotion29x53 : ([5,3,3,2]++[4,4,1,1]).Perm [8,6,5,3,1] ∨ ConjugateTable ([5,3,3,2]++[4,4,1,1]) [8,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x81 : Both (rowsShape [8,6,5,3,1]) (six 7 4 4 4 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x80 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion29x53
  exact E

private theorem sixPath29x44 : Both (rowsShape (finiteSourceRows 19)) (six 8 5 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x82 : Both (rowsShape [8,6,5,3,1]) (six 7 4 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x80 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x53
  exact E

private theorem sixPath29x45 : Both (rowsShape (finiteSourceRows 19)) (six 8 5 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x83 : Both (rowsShape [8,5,3,3]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[8,5,3,3]) sixAtom4_2_2_1x4_1_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x11
  exact E

private theorem sixPath29x46 : Both (rowsShape (finiteSourceRows 19)) (six 8 5 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x83 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion29x12
  exact E

private theorem sixNode29x84 : Both (rowsShape [4,4,2,1,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x4_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion29x2
  exact E

private theorem sixNode29x85 : Both (rowsShape [8,6,5,3,1]) (six 7 5 3 3 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x84 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion29x3
  exact E

private theorem sixPath29x47 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x86 : Both (rowsShape [5,4,4,3,1]) (six 6 4 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_4_1x4_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x23
  exact E

private theorem sixNode29x87 : Both (rowsShape [8,6,5,3,1]) (six 7 5 4 3 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x48 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x54 : ([4,3,1]++[4,1]).Perm [5,3,3,2] ∨ ConjugateTable ([4,3,1]++[4,1]) [5,3,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x88 : Both (rowsShape [5,3,3,2]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[5,3,3,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_1x3_1_1 (by decide) sixMotion29x54
  exact E

private theorem sixNode29x89 : Both (rowsShape [8,6,5,3,1]) (six 7 5 4 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x88 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x53
  exact E

private theorem sixPath29x49 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x90 : Both (rowsShape [5,4,4,3,2]) (six 6 4 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x4_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x91 : Both (rowsShape [8,6,5,3,1]) (six 7 5 4 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x90 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x50 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x91 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x55 : ([4,3,1]++[3,2]).Perm [5,4,3,1] ∨ ConjugateTable ([4,3,1]++[3,2]) [5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x92 : Both (rowsShape [5,4,3,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion29x55
  exact E

private theorem sixMotion29x56 : ([5,4,3,1]++[1]).Perm [5,4,3,1,1] ∨ ConjugateTable ([5,4,3,1]++[1]) [5,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x93 : Both (rowsShape [5,4,3,1,1]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixNode29x92 sixAtom1x1 (by decide) sixMotion29x56
  exact E

private theorem sixNode29x94 : Both (rowsShape [8,6,5,3,2]) (six 7 5 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x93 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x51 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x94 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x95 : Both (rowsShape [5,4,4,3,1]) (six 6 4 4 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_3x3_2_2 (by decide) sixMotion29x23
  exact E

private theorem sixNode29x96 : Both (rowsShape [8,6,5,3,1]) (six 7 5 5 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x52 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x57 : ([3,3,2,2]++[1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2,2]++[1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x97 : Both (rowsShape [5,4,2]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion29x57
  exact E

private theorem sixNode29x98 : Both (rowsShape [5,4,4,3,2]) (six 6 4 4 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x97 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x35
  exact E

private theorem sixNode29x99 : Both (rowsShape [8,6,5,3,1]) (six 7 5 5 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x98 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x53 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x58 : ([3,3,3,1]++[1]).Perm [5,3,3] ∨ ConjugateTable ([3,3,3,1]++[1]) [5,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x100 : Both (rowsShape [5,3,3]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion29x58
  exact E

private theorem sixMotion29x59 : ([5,3,3]++[2,1]).Perm [5,4,3,1,1] ∨ ConjugateTable ([5,3,3]++[2,1]) [5,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x101 : Both (rowsShape [5,4,3,1,1]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixNode29x100 sixAtom2_1x1_1_1 (by decide) sixMotion29x59
  exact E

private theorem sixNode29x102 : Both (rowsShape [8,6,5,3,2]) (six 7 5 5 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x101 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x54 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 6 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x102 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x103 : Both (rowsShape [5,5,4,3,2]) (six 6 4 4 3 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom5_4x3_2_2_2 (by decide) sixMotion29x29
  exact E

private theorem sixNode29x104 : Both (rowsShape [8,6,5,3,2]) (six 7 5 5 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x103 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x55 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 6 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x104 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x105 : Both (rowsShape [5,5,4,1,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,4,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion29x47
  exact E

private theorem sixNode29x106 : Both (rowsShape [8,6,5,3,2]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x105 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x48
  exact E

private theorem sixPath29x56 : Both (rowsShape (finiteSourceRows 19)) (six 8 6 6 6 2 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x106 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x107 : Both (rowsShape [5,4,4,3,1]) (six 6 5 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion29x20
  exact E

private theorem sixNode29x108 : Both (rowsShape [8,6,5,3,1]) (six 7 6 3 3 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x57 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x109 : Both (rowsShape [5,3,3,2]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[5,3,3,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_1x3_2 (by decide) sixMotion29x54
  exact E

private theorem sixNode29x110 : Both (rowsShape [8,6,5,3,1]) (six 7 6 3 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x109 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x53
  exact E

private theorem sixPath29x58 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x111 : Both (rowsShape [5,4,4,3,1]) (six 6 5 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_3x3_3_1 (by decide) sixMotion29x23
  exact E

private theorem sixNode29x112 : Both (rowsShape [8,6,5,3,1]) (six 7 6 4 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x59 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x113 : Both (rowsShape [5,4,2]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion29x34
  exact E

private theorem sixNode29x114 : Both (rowsShape [5,4,4,3,2]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x113 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x35
  exact E

private theorem sixNode29x115 : Both (rowsShape [8,6,5,3,1]) (six 7 6 4 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x114 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x60 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x116 : Both (rowsShape [5,3,3]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion29x58
  exact E

private theorem sixNode29x117 : Both (rowsShape [5,4,3,1,1]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixNode29x116 sixAtom2_1x1_1_1 (by decide) sixMotion29x59
  exact E

private theorem sixNode29x118 : Both (rowsShape [8,6,5,3,2]) (six 7 6 4 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x117 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x61 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x118 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x119 : Both (rowsShape [5,5,4,3,2]) (six 6 5 3 3 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom5_4x3_2_2_2 (by decide) sixMotion29x29
  exact E

private theorem sixNode29x120 : Both (rowsShape [8,6,5,3,2]) (six 7 6 4 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x119 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x62 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x120 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x60 : ([3,3,2]++[3,1]).Perm [5,4,3] ∨ ConjugateTable ([3,3,2]++[3,1]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x121 : Both (rowsShape [5,4,3]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion29x60
  exact E

private theorem sixMotion29x61 : ([5,4,3]++[4,2]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,4,3]++[4,2]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x122 : Both (rowsShape [5,4,4,3,2]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x121 sixAtom4_2x2_2_2 (by decide) sixMotion29x61
  exact E

private theorem sixNode29x123 : Both (rowsShape [8,6,5,3,1]) (six 7 6 5 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x122 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x63 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x62 : ([3,3,2]++[3,2]).Perm [5,5,3] ∨ ConjugateTable ([3,3,2]++[3,2]) [5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x124 : Both (rowsShape [5,5,3]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion29x62
  exact E

private theorem sixMotion29x63 : ([5,5,3]++[4,2]).Perm [5,5,4,3,2] ∨ ConjugateTable ([5,5,3]++[4,2]) [5,5,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x125 : Both (rowsShape [5,5,4,3,2]) (six 6 5 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixNode29x124 sixAtom4_2x2_2_2 (by decide) sixMotion29x63
  exact E

private theorem sixNode29x126 : Both (rowsShape [8,6,5,3,2]) (six 7 6 5 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x125 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x64 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 6 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x126 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x64 : ([3,3,2]++[4,3]).Perm [5,5,4,1] ∨ ConjugateTable ([3,3,2]++[4,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x127 : Both (rowsShape [5,5,4,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x64
  exact E

private theorem sixMotion29x65 : ([5,5,4,1]++[1]).Perm [5,5,4,1,1] ∨ ConjugateTable ([5,5,4,1]++[1]) [5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x128 : Both (rowsShape [5,5,4,1,1]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[5,5,4,1,1]) sixNode29x127 sixAtom1x1 (by decide) sixMotion29x65
  exact E

private theorem sixNode29x129 : Both (rowsShape [8,6,5,3,2]) (six 7 6 5 4 1 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x128 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x48
  exact E

private theorem sixPath29x65 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 6 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x129 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x66 : ([5,3,2]++[1]).Perm [5,3,2,1] ∨ ConjugateTable ([5,3,2]++[1]) [5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x130 : Both (rowsShape [5,3,2,1]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[5,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion29x66
  exact E

private theorem sixMotion29x67 : ([5,3,2,1]++[3,3,3,1]).Perm [8,6,5,1,1] ∨ ConjugateTable ([5,3,2,1]++[3,3,3,1]) [8,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x131 : Both (rowsShape [8,6,5,1,1]) (six 6 5 4 4 1 1) := by
  have E := six_join (w:=[8,6,5,1,1]) sixNode29x130 sixAtom3_3_3_1x3_3_2_2 (by decide) sixMotion29x67
  exact E

private theorem sixMotion29x68 : ([8,6,5,1,1]++[3,3,2]).Perm (finiteSourceRows 19) ∨ ConjugateTable ([8,6,5,1,1]++[3,3,2]) (finiteSourceRows 19) :=
  by decide +kernel

private theorem sixPath29x66 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 6 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x131 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x68
  exact E

private theorem sixNode29x132 : Both (rowsShape [5,5,4,3,2]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom5_4x3_3_3 (by decide) sixMotion29x29
  exact E

private theorem sixNode29x133 : Both (rowsShape [8,6,5,3,2]) (six 7 6 6 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x132 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x67 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 7 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x133 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x134 : Both (rowsShape [5,5,4,1,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1,1]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion29x47
  exact E

private theorem sixNode29x135 : Both (rowsShape [8,6,5,3,2]) (six 7 6 6 3 1 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x134 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x48
  exact E

private theorem sixPath29x68 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 7 4 2 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x135 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x69 : ([5,3,2]++[3,1]).Perm [5,3,3,2,1] ∨ ConjugateTable ([5,3,2]++[3,1]) [5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x136 : Both (rowsShape [5,3,3,2,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[5,3,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion29x69
  exact E

private theorem sixMotion29x70 : ([5,3,3,2,1]++[3,3,1]).Perm [8,6,5,1,1] ∨ ConjugateTable ([5,3,3,2,1]++[3,3,1]) [8,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x137 : Both (rowsShape [8,6,5,1,1]) (six 6 5 5 3 1 1) := by
  have E := six_join (w:=[8,6,5,1,1]) sixNode29x136 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion29x70
  exact E

private theorem sixPath29x69 : Both (rowsShape (finiteSourceRows 19)) (six 8 7 7 5 1 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x137 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x68
  exact E

private theorem sixNode29x138 : Both (rowsShape [5,4,4,3,1]) (six 6 6 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4x4_4_1 (by decide) sixMotion29x33
  exact E

private theorem sixNode29x139 : Both (rowsShape [8,6,5,3,1]) (six 7 7 3 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x138 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x70 : Both (rowsShape (finiteSourceRows 19)) (six 8 8 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x140 : Both (rowsShape [5,4,4,3,2]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x141 : Both (rowsShape [8,6,5,3,1]) (six 7 7 3 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x140 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x71 : Both (rowsShape (finiteSourceRows 19)) (six 8 8 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x142 : Both (rowsShape [5,4,3,1,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion29x25
  exact E

private theorem sixNode29x143 : Both (rowsShape [8,6,5,3,2]) (six 7 7 3 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x142 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x72 : Both (rowsShape (finiteSourceRows 19)) (six 8 8 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x143 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x144 : Both (rowsShape [5,4,3]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion29x60
  exact E

private theorem sixNode29x145 : Both (rowsShape [5,4,4,3,2]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x144 sixAtom4_2x2_2_2 (by decide) sixMotion29x61
  exact E

private theorem sixNode29x146 : Both (rowsShape [8,6,5,3,1]) (six 7 7 4 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x145 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x73 : Both (rowsShape (finiteSourceRows 19)) (six 8 8 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x147 : Both (rowsShape [5,5,2]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion29x40
  exact E

private theorem sixNode29x148 : Both (rowsShape [5,5,4,3,2]) (six 6 6 3 2 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixNode29x147 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x41
  exact E

private theorem sixNode29x149 : Both (rowsShape [8,6,5,3,2]) (six 7 7 4 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x148 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x74 : Both (rowsShape (finiteSourceRows 19)) (six 8 8 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x149 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x71 : ([3,3,2]++[5,3]).Perm [5,5,4,1,1] ∨ ConjugateTable ([3,3,2]++[5,3]) [5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x150 : Both (rowsShape [5,5,4,1,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[5,5,4,1,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom5_3x3_3_1_1 (by decide) sixMotion29x71
  exact E

private theorem sixNode29x151 : Both (rowsShape [8,6,5,3,2]) (six 7 7 4 4 1 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x150 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x48
  exact E

private theorem sixPath29x75 : Both (rowsShape (finiteSourceRows 19)) (six 8 8 5 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x151 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x152 : Both (rowsShape [5,5,3]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion29x62
  exact E

private theorem sixNode29x153 : Both (rowsShape [5,5,4,3,2]) (six 6 6 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixNode29x152 sixAtom4_2x2_2_2 (by decide) sixMotion29x63
  exact E

private theorem sixNode29x154 : Both (rowsShape [8,6,5,3,2]) (six 7 7 5 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x153 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x76 : Both (rowsShape (finiteSourceRows 19)) (six 8 8 6 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x154 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x155 : Both (rowsShape [8,6,5,3,1]) (six 8 3 3 3 3 3) := by
  have E := six_join (w:=[8,6,5,3,1]) sixAtom4_4_2_1x6_1_1_1_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion29x0
  exact E

private theorem sixPath29x77 : Both (rowsShape (finiteSourceRows 19)) (six 9 4 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x156 : Both (rowsShape [4,4,2,1,1]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x5_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion29x2
  exact E

private theorem sixNode29x157 : Both (rowsShape [8,6,5,3,1]) (six 8 4 3 3 3 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x156 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion29x3
  exact E

private theorem sixPath29x78 : Both (rowsShape (finiteSourceRows 19)) (six 9 5 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x157 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x158 : Both (rowsShape [5,4,4,3,1]) (six 7 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_3x4_1_1_1 (by decide) sixMotion29x23
  exact E

private theorem sixNode29x159 : Both (rowsShape [8,6,5,3,1]) (six 8 4 4 3 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x79 : Both (rowsShape (finiteSourceRows 19)) (six 9 5 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x72 : ([4,3,3]++[2]).Perm [4,4,3,1] ∨ ConjugateTable ([4,3,3]++[2]) [4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x160 : Both (rowsShape [4,4,3,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion29x72
  exact E

private theorem sixMotion29x73 : ([4,4,3,1]++[1]).Perm [5,3,3,2] ∨ ConjugateTable ([4,4,3,1]++[1]) [5,3,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x161 : Both (rowsShape [5,3,3,2]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3,2]) sixNode29x160 sixAtom1x1 (by decide) sixMotion29x73
  exact E

private theorem sixNode29x162 : Both (rowsShape [8,6,5,3,1]) (six 8 4 4 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x161 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x53
  exact E

private theorem sixPath29x80 : Both (rowsShape (finiteSourceRows 19)) (six 9 5 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x163 : Both (rowsShape [5,4,4,3,2]) (six 7 3 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x5_1_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x164 : Both (rowsShape [8,6,5,3,1]) (six 8 4 4 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x163 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x81 : Both (rowsShape (finiteSourceRows 19)) (six 9 5 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x164 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x74 : ([4,3,2,1]++[3]).Perm [5,4,3,1] ∨ ConjugateTable ([4,3,2,1]++[3]) [5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x165 : Both (rowsShape [5,4,3,1]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion29x74
  exact E

private theorem sixNode29x166 : Both (rowsShape [5,4,3,1,1]) (six 6 2 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixNode29x165 sixAtom1x1 (by decide) sixMotion29x56
  exact E

private theorem sixNode29x167 : Both (rowsShape [8,6,5,3,2]) (six 8 4 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x166 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x82 : Both (rowsShape (finiteSourceRows 19)) (six 9 5 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x167 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x168 : Both (rowsShape [5,4,4,3,1]) (six 7 4 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_4_1x4_2_1_1_1_1 sixAtom4_3x3_2_1_1 (by decide) sixMotion29x23
  exact E

private theorem sixNode29x169 : Both (rowsShape [8,6,5,3,1]) (six 8 5 3 3 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x168 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x83 : Both (rowsShape (finiteSourceRows 19)) (six 9 6 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x169 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x170 : Both (rowsShape [4,4,3,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion29x72
  exact E

private theorem sixNode29x171 : Both (rowsShape [5,3,3,2]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[5,3,3,2]) sixNode29x170 sixAtom1x1 (by decide) sixMotion29x73
  exact E

private theorem sixNode29x172 : Both (rowsShape [8,6,5,3,1]) (six 8 5 3 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x171 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x53
  exact E

private theorem sixPath29x84 : Both (rowsShape (finiteSourceRows 19)) (six 9 6 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x172 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x75 : ([4,3,1]++[4,4]).Perm [5,4,4,3] ∨ ConjugateTable ([4,3,1]++[4,4]) [5,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x173 : Both (rowsShape [5,4,4,3]) (six 6 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x4_2_2 (by decide) sixMotion29x75
  exact E

private theorem sixMotion29x76 : ([5,4,4,3]++[1]).Perm [5,4,4,3,1] ∨ ConjugateTable ([5,4,4,3]++[1]) [5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x174 : Both (rowsShape [5,4,4,3,1]) (six 7 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixNode29x173 sixAtom1x1 (by decide) sixMotion29x76
  exact E

private theorem sixNode29x175 : Both (rowsShape [8,6,5,3,1]) (six 8 5 4 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x85 : Both (rowsShape (finiteSourceRows 19)) (six 9 6 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x175 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x176 : Both (rowsShape [5,4,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2_2x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion29x57
  exact E

private theorem sixNode29x177 : Both (rowsShape [5,4,4,3,2]) (six 7 4 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x176 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x35
  exact E

private theorem sixNode29x178 : Both (rowsShape [8,6,5,3,1]) (six 8 5 4 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x177 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x86 : Both (rowsShape (finiteSourceRows 19)) (six 9 6 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x178 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x77 : ([3,3,3,1]++[2]).Perm [5,4,3] ∨ ConjugateTable ([3,3,3,1]++[2]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x179 : Both (rowsShape [5,4,3]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion29x77
  exact E

private theorem sixNode29x180 : Both (rowsShape [5,4,4,3,2]) (six 7 4 4 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x179 sixAtom4_2x2_2_2 (by decide) sixMotion29x61
  exact E

private theorem sixNode29x181 : Both (rowsShape [8,6,5,3,1]) (six 8 5 5 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x180 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x87 : Both (rowsShape (finiteSourceRows 19)) (six 9 6 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x78 : ([3,3,2,2]++[2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2,2]++[2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x182 : Both (rowsShape [5,5,2]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion29x78
  exact E

private theorem sixNode29x183 : Both (rowsShape [5,5,4,3,2]) (six 7 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixNode29x182 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x41
  exact E

private theorem sixNode29x184 : Both (rowsShape [8,6,5,3,2]) (six 8 5 5 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x183 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x88 : Both (rowsShape (finiteSourceRows 19)) (six 9 6 6 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x184 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixMotion29x79 : ([5,3,1,1]++[3]).Perm [5,3,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[3]) [5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x185 : Both (rowsShape [5,3,3,1,1]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[5,3,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion29x79
  exact E

private theorem sixMotion29x80 : ([5,3,3,1,1]++[3,3,2]).Perm [8,6,5,1,1] ∨ ConjugateTable ([5,3,3,1,1]++[3,3,2]) [8,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x186 : Both (rowsShape [8,6,5,1,1]) (six 7 4 4 4 1 1) := by
  have E := six_join (w:=[8,6,5,1,1]) sixNode29x185 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x80
  exact E

private theorem sixPath29x89 : Both (rowsShape (finiteSourceRows 19)) (six 9 6 6 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x186 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion29x68
  exact E

private theorem sixNode29x187 : Both (rowsShape [5,4,4,3,1]) (six 7 5 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_4_1x4_2_1_1_1_1 sixAtom4_3x3_3_1 (by decide) sixMotion29x23
  exact E

private theorem sixNode29x188 : Both (rowsShape [8,6,5,3,1]) (six 8 6 3 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x187 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x90 : Both (rowsShape (finiteSourceRows 19)) (six 9 7 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x188 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x81 : ([3,3,2]++[3,3]).Perm [5,5,4] ∨ ConjugateTable ([3,3,2]++[3,3]) [5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x189 : Both (rowsShape [5,5,4]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion29x81
  exact E

private theorem sixMotion29x82 : ([5,5,4]++[3,1]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,5,4]++[3,1]) [5,4,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x190 : Both (rowsShape [5,4,4,3,2]) (six 7 5 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x189 sixAtom3_1x2_2 (by decide) sixMotion29x82
  exact E

private theorem sixNode29x191 : Both (rowsShape [8,6,5,3,1]) (six 8 6 3 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x190 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x91 : Both (rowsShape (finiteSourceRows 19)) (six 9 7 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x191 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x192 : Both (rowsShape [5,4,3]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion29x77
  exact E

private theorem sixNode29x193 : Both (rowsShape [5,4,4,3,2]) (six 7 5 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x192 sixAtom4_2x2_2_2 (by decide) sixMotion29x61
  exact E

private theorem sixNode29x194 : Both (rowsShape [8,6,5,3,1]) (six 8 6 4 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x193 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x92 : Both (rowsShape (finiteSourceRows 19)) (six 9 7 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x194 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x195 : Both (rowsShape [5,4,4,3,1]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom4_4x4_4 (by decide) sixMotion29x20
  exact E

private theorem sixNode29x196 : Both (rowsShape [8,6,5,3,1]) (six 8 7 2 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x195 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x93 : Both (rowsShape (finiteSourceRows 19)) (six 9 8 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x197 : Both (rowsShape [5,4,4,3,2]) (six 7 6 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x113 sixAtom4_3x3_3_1 (by decide) sixMotion29x35
  exact E

private theorem sixNode29x198 : Both (rowsShape [8,6,5,3,1]) (six 8 7 3 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x197 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x94 : Both (rowsShape (finiteSourceRows 19)) (six 9 8 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x198 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x199 : Both (rowsShape [5,4,4,3,2]) (six 7 7 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom4_4x4_4 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x200 : Both (rowsShape [8,6,5,3,1]) (six 8 8 2 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x199 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x95 : Both (rowsShape (finiteSourceRows 19)) (six 9 9 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x201 : Both (rowsShape [5,5,4,3,2]) (six 7 7 2 1 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixNode29x147 sixAtom4_3x3_3_1 (by decide) sixMotion29x41
  exact E

private theorem sixNode29x202 : Both (rowsShape [8,6,5,3,2]) (six 8 8 3 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x201 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x96 : Both (rowsShape (finiteSourceRows 19)) (six 9 9 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x202 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x203 : Both (rowsShape [5,4,4,3]) (six 7 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x5_1_1_1 (by decide) sixMotion29x75
  exact E

private theorem sixNode29x204 : Both (rowsShape [5,4,4,3,1]) (six 8 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixNode29x203 sixAtom1x1 (by decide) sixMotion29x76
  exact E

private theorem sixNode29x205 : Both (rowsShape [8,6,5,3,1]) (six 9 4 3 3 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x204 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x97 : Both (rowsShape (finiteSourceRows 19)) (six 10 5 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x83 : ([3,3,2]++[3]).Perm [4,4,3] ∨ ConjugateTable ([3,3,2]++[3]) [4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x206 : Both (rowsShape [4,4,3]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion29x83
  exact E

private theorem sixMotion29x84 : ([4,4,3]++[1]).Perm [4,4,3,1] ∨ ConjugateTable ([4,4,3]++[1]) [4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x207 : Both (rowsShape [4,4,3,1]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixNode29x206 sixAtom1x1 (by decide) sixMotion29x84
  exact E

private theorem sixNode29x208 : Both (rowsShape [5,3,3,2]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[5,3,3,2]) sixNode29x207 sixAtom1x1 (by decide) sixMotion29x73
  exact E

private theorem sixNode29x209 : Both (rowsShape [8,6,5,3,1]) (six 9 4 3 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x208 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion29x53
  exact E

private theorem sixPath29x98 : Both (rowsShape (finiteSourceRows 19)) (six 10 5 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x85 : ([3,3,3,1]++[3]).Perm [5,4,4] ∨ ConjugateTable ([3,3,3,1]++[3]) [5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x210 : Both (rowsShape [5,4,4]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[5,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion29x85
  exact E

private theorem sixMotion29x86 : ([5,4,4]++[3,1]).Perm [5,4,4,3,1] ∨ ConjugateTable ([5,4,4]++[3,1]) [5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x211 : Both (rowsShape [5,4,4,3,1]) (six 8 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixNode29x210 sixAtom3_1x2_1_1 (by decide) sixMotion29x86
  exact E

private theorem sixNode29x212 : Both (rowsShape [8,6,5,3,1]) (six 9 4 4 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x211 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x99 : Both (rowsShape (finiteSourceRows 19)) (six 10 5 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x87 : ([3,3,2,1]++[2]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2,1]++[2]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x213 : Both (rowsShape [5,4,2]) (six 6 1 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom2x2 (by decide) sixMotion29x87
  exact E

private theorem sixNode29x214 : Both (rowsShape [5,4,4,3,2]) (six 8 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x213 sixAtom4_3x2_2_2_1 (by decide) sixMotion29x35
  exact E

private theorem sixNode29x215 : Both (rowsShape [8,6,5,3,1]) (six 9 4 4 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x214 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x100 : Both (rowsShape (finiteSourceRows 19)) (six 10 5 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x215 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x88 : ([5,4,3]++[1]).Perm [5,4,3,1] ∨ ConjugateTable ([5,4,3]++[1]) [5,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x216 : Both (rowsShape [5,4,3,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,1]) sixNode29x179 sixAtom1x1 (by decide) sixMotion29x88
  exact E

private theorem sixNode29x217 : Both (rowsShape [5,4,3,1,1]) (six 7 2 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixNode29x216 sixAtom1x1 (by decide) sixMotion29x56
  exact E

private theorem sixNode29x218 : Both (rowsShape [8,6,5,3,2]) (six 9 4 4 3 3 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x217 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion29x26
  exact E

private theorem sixPath29x101 : Both (rowsShape (finiteSourceRows 19)) (six 10 5 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x218 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x219 : Both (rowsShape [5,5,4,3,2]) (six 8 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixAtom5_3_2x5_1_1_1_1_1 sixAtom5_4x3_2_2_2 (by decide) sixMotion29x29
  exact E

private theorem sixNode29x220 : Both (rowsShape [8,6,5,3,2]) (six 9 4 4 4 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x219 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x102 : Both (rowsShape (finiteSourceRows 19)) (six 10 5 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x220 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x221 : Both (rowsShape [5,4,4,3,1]) (six 8 4 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixNode29x210 sixAtom3_1x2_2 (by decide) sixMotion29x86
  exact E

private theorem sixNode29x222 : Both (rowsShape [8,6,5,3,1]) (six 9 5 3 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x221 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x103 : Both (rowsShape (finiteSourceRows 19)) (six 10 6 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x222 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x223 : Both (rowsShape [5,4,4,3,2]) (six 8 4 2 2 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x5_1_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x224 : Both (rowsShape [8,6,5,3,1]) (six 9 5 3 3 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x223 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x104 : Both (rowsShape (finiteSourceRows 19)) (six 10 6 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x224 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x89 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x225 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion29x89
  exact E

private theorem sixMotion29x90 : ([3,3,3,2]++[1]).Perm [5,4,3] ∨ ConjugateTable ([3,3,3,2]++[1]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x226 : Both (rowsShape [5,4,3]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixNode29x225 sixAtom1x1 (by decide) sixMotion29x90
  exact E

private theorem sixNode29x227 : Both (rowsShape [5,4,4,3,2]) (six 8 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x226 sixAtom4_2x2_2_2 (by decide) sixMotion29x61
  exact E

private theorem sixNode29x228 : Both (rowsShape [8,6,5,3,1]) (six 9 5 4 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x227 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x105 : Both (rowsShape (finiteSourceRows 19)) (six 10 6 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x228 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x91 : ([3,3,2,2]++[3]).Perm [5,5,3] ∨ ConjugateTable ([3,3,2,2]++[3]) [5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode29x229 : Both (rowsShape [5,5,3]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion29x91
  exact E

private theorem sixNode29x230 : Both (rowsShape [5,5,4,3,2]) (six 8 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,3,2]) sixNode29x229 sixAtom4_2x2_2_2 (by decide) sixMotion29x63
  exact E

private theorem sixNode29x231 : Both (rowsShape [8,6,5,3,2]) (six 9 5 5 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,2]) sixNode29x230 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x30
  exact E

private theorem sixPath29x106 : Both (rowsShape (finiteSourceRows 19)) (six 10 6 6 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x231 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x17
  exact E

private theorem sixNode29x232 : Both (rowsShape [5,4,4]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion29x85
  exact E

private theorem sixNode29x233 : Both (rowsShape [5,4,4,3,1]) (six 8 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixNode29x232 sixAtom3_1x2_2 (by decide) sixMotion29x86
  exact E

private theorem sixNode29x234 : Both (rowsShape [8,6,5,3,1]) (six 9 6 2 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x233 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x107 : Both (rowsShape (finiteSourceRows 19)) (six 10 7 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x234 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixMotion29x92 : ([5,4,4]++[3,2]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,4,4]++[3,2]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode29x235 : Both (rowsShape [5,4,4,3,2]) (six 8 5 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x232 sixAtom3_2x2_2_1 (by decide) sixMotion29x92
  exact E

private theorem sixNode29x236 : Both (rowsShape [8,6,5,3,1]) (six 9 6 3 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x235 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x108 : Both (rowsShape (finiteSourceRows 19)) (six 10 7 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x236 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x237 : Both (rowsShape [5,5,4]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[5,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x4_2 (by decide) sixMotion29x81
  exact E

private theorem sixNode29x238 : Both (rowsShape [5,4,4,3,2]) (six 8 6 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x237 sixAtom3_1x2_2 (by decide) sixMotion29x82
  exact E

private theorem sixNode29x239 : Both (rowsShape [8,6,5,3,1]) (six 9 7 2 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x238 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x109 : Both (rowsShape (finiteSourceRows 19)) (six 10 8 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x239 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x240 : Both (rowsShape [5,4,4]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[5,4,4]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion29x85
  exact E

private theorem sixNode29x241 : Both (rowsShape [5,4,4,3,1]) (six 9 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,1]) sixNode29x240 sixAtom3_1x2_2 (by decide) sixMotion29x86
  exact E

private theorem sixNode29x242 : Both (rowsShape [8,6,5,3,1]) (six 10 5 2 2 2 2) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x241 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x21
  exact E

private theorem sixPath29x110 : Both (rowsShape (finiteSourceRows 19)) (six 11 6 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x242 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x243 : Both (rowsShape [5,4,4,3,2]) (six 9 4 2 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixNode29x240 sixAtom3_2x2_2_1 (by decide) sixMotion29x92
  exact E

private theorem sixNode29x244 : Both (rowsShape [8,6,5,3,1]) (six 10 5 3 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x243 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x111 : Both (rowsShape (finiteSourceRows 19)) (six 11 6 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x244 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

private theorem sixNode29x245 : Both (rowsShape [5,4,4,3,2]) (six 9 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_3_2x5_1_1_1_1_1 sixAtom4_4x4_4 (by decide) sixMotion29x13
  exact E

private theorem sixNode29x246 : Both (rowsShape [8,6,5,3,1]) (six 10 6 2 2 2 1) := by
  have E := six_join (w:=[8,6,5,3,1]) sixNode29x245 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion29x14
  exact E

private theorem sixPath29x112 : Both (rowsShape (finiteSourceRows 19)) (six 11 7 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 19)) sixNode29x246 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion29x1
  exact E

theorem sixEx29_valid : ∀ x ∈ sixEx29, SixLabel.valid 19 x := by
  simp only [sixEx29,List.forall_mem_cons]
  exact ⟨sixPath29x0,
    sixPath29x1,
    sixPath29x2,
    sixPath29x3,
    sixPath29x4,
    sixPath29x5,
    sixPath29x6,
    sixPath29x7,
    sixPath29x8,
    sixPath29x9,
    sixPath29x10,
    sixPath29x11,
    sixPath29x12,
    sixPath29x13,
    sixPath29x14,
    sixPath29x15,
    sixPath29x16,
    sixPath29x17,
    sixPath29x18,
    sixPath29x19,
    sixPath29x20,
    sixPath29x21,
    sixPath29x22,
    sixPath29x23,
    sixPath29x24,
    sixPath29x25,
    sixPath29x26,
    sixPath29x27,
    sixPath29x28,
    sixPath29x29,
    sixPath29x30,
    sixPath29x31,
    sixPath29x32,
    sixPath29x33,
    sixPath29x34,
    sixPath29x35,
    sixPath29x36,
    sixPath29x37,
    sixPath29x38,
    sixPath29x39,
    sixPath29x40,
    sixPath29x41,
    sixPath29x42,
    sixPath29x43,
    sixPath29x44,
    sixPath29x45,
    sixPath29x46,
    sixPath29x47,
    sixPath29x48,
    sixPath29x49,
    sixPath29x50,
    sixPath29x51,
    sixPath29x52,
    sixPath29x53,
    sixPath29x54,
    sixPath29x55,
    sixPath29x56,
    sixPath29x57,
    sixPath29x58,
    sixPath29x59,
    sixPath29x60,
    sixPath29x61,
    sixPath29x62,
    sixPath29x63,
    sixPath29x64,
    sixPath29x65,
    sixPath29x66,
    sixPath29x67,
    sixPath29x68,
    sixPath29x69,
    sixPath29x70,
    sixPath29x71,
    sixPath29x72,
    sixPath29x73,
    sixPath29x74,
    sixPath29x75,
    sixPath29x76,
    sixPath29x77,
    sixPath29x78,
    sixPath29x79,
    sixPath29x80,
    sixPath29x81,
    sixPath29x82,
    sixPath29x83,
    sixPath29x84,
    sixPath29x85,
    sixPath29x86,
    sixPath29x87,
    sixPath29x88,
    sixPath29x89,
    sixPath29x90,
    sixPath29x91,
    sixPath29x92,
    sixPath29x93,
    sixPath29x94,
    sixPath29x95,
    sixPath29x96,
    sixPath29x97,
    sixPath29x98,
    sixPath29x99,
    sixPath29x100,
    sixPath29x101,
    sixPath29x102,
    sixPath29x103,
    sixPath29x104,
    sixPath29x105,
    sixPath29x106,
    sixPath29x107,
    sixPath29x108,
    sixPath29x109,
    sixPath29x110,
    sixPath29x111,
    sixPath29x112,by simp⟩

#print axioms sixEx29_valid
end
end KiwiLean.S0047.FiniteCore
