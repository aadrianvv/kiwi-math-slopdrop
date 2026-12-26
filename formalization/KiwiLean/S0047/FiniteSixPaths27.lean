import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion26
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 27. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion27x0 : ([4,2,2,1]++[5,3,3,1]).Perm [8,6,4,2,1] ∨ ConjugateTable ([4,2,2,1]++[5,3,3,1]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x0 : Both (rowsShape [8,6,4,2,1]) (six 4 4 4 3 3 3) := by
  have E := six_join (w:=[8,6,4,2,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion27x0
  exact E

private theorem sixMotion27x1 : ([8,6,4,2,1]++[3,2,1]).Perm (finiteSourceRows 17) ∨ ConjugateTable ([8,6,4,2,1]++[3,2,1]) (finiteSourceRows 17) :=
  by decide +kernel

private theorem sixPath27x0 : Both (rowsShape (finiteSourceRows 17)) (six 5 5 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x0 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x2 : ([4,2,2,1,1]++[5,3,3]).Perm [8,6,4,2,1] ∨ ConjugateTable ([4,2,2,1,1]++[5,3,3]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x1 : Both (rowsShape [8,6,4,2,1]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixAtom4_2_2_1_1x2_2_2_2_1_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion27x2
  exact E

private theorem sixPath27x1 : Both (rowsShape (finiteSourceRows 17)) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x3 : ([4,3,3,1]++[5,2,2,1]).Perm [8,6,4,2,1] ∨ ConjugateTable ([4,3,3,1]++[5,2,2,1]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x2 : Both (rowsShape [8,6,4,2,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion27x3
  exact E

private theorem sixPath27x2 : Both (rowsShape (finiteSourceRows 17)) (six 5 5 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x3 : Both (rowsShape [8,6,4,2,1]) (six 5 4 3 3 3 3) := by
  have E := six_join (w:=[8,6,4,2,1]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom5_3_3_1x2_2_2_2_2_2 (by decide) sixMotion27x0
  exact E

private theorem sixPath27x3 : Both (rowsShape (finiteSourceRows 17)) (six 6 5 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x4 : ([5,4,2]++[3,1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x4 : Both (rowsShape [5,4,3,2,1]) (six 4 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1x2_1_1 (by decide) sixMotion27x4
  exact E

private theorem sixMotion27x5 : ([5,4,3,2,1]++[3,2,1]).Perm [8,6,4,2,1] ∨ ConjugateTable ([5,4,3,2,1]++[3,2,1]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x5 : Both (rowsShape [8,6,4,2,1]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x4 : Both (rowsShape (finiteSourceRows 17)) (six 6 5 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x6 : ([4,3,2,1]++[1]).Perm [4,3,2,1,1] ∨ ConjugateTable ([4,3,2,1]++[1]) [4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x6 : Both (rowsShape [4,3,2,1,1]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[4,3,2,1,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion27x6
  exact E

private theorem sixMotion27x7 : ([4,3,2,1,1]++[5,3,2]).Perm [8,6,4,2,1] ∨ ConjugateTable ([4,3,2,1,1]++[5,3,2]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x7 : Both (rowsShape [8,6,4,2,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x6 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion27x7
  exact E

private theorem sixPath27x5 : Both (rowsShape (finiteSourceRows 17)) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x8 : Both (rowsShape [8,6,4,2,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x6 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion27x7
  exact E

private theorem sixPath27x6 : Both (rowsShape (finiteSourceRows 17)) (six 6 5 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x8 : ([4,3,3,1]++[1]).Perm [5,3,3,1] ∨ ConjugateTable ([4,3,3,1]++[1]) [5,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x9 : Both (rowsShape [5,3,3,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[5,3,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion27x8
  exact E

private theorem sixMotion27x9 : ([5,3,3,1]++[5,2,2,1]).Perm [8,6,4,2,2] ∨ ConjugateTable ([5,3,3,1]++[5,2,2,1]) [8,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x10 : Both (rowsShape [8,6,4,2,2]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x9 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion27x9
  exact E

private theorem sixMotion27x10 : ([8,6,4,2,2]++[3,1,1]).Perm (finiteSourceRows 17) ∨ ConjugateTable ([8,6,4,2,2]++[3,1,1]) (finiteSourceRows 17) :=
  by decide +kernel

private theorem sixPath27x7 : Both (rowsShape (finiteSourceRows 17)) (six 6 5 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x10 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x11 : Both (rowsShape [5,4,3,2,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1x2_2 (by decide) sixMotion27x4
  exact E

private theorem sixNode27x12 : Both (rowsShape [8,6,4,2,1]) (six 5 5 3 3 3 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x8 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x11 : ([4,3,1]++[5,3,1]).Perm [5,4,3,3,1,1] ∨ ConjugateTable ([4,3,1]++[5,3,1]) [5,4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x13 : Both (rowsShape [5,4,3,3,1,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[5,4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion27x11
  exact E

private theorem sixMotion27x12 : ([5,4,3,3,1,1]++[2,2]).Perm [8,6,4,2,1] ∨ ConjugateTable ([5,4,3,3,1,1]++[2,2]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x14 : Both (rowsShape [8,6,4,2,1]) (six 5 5 4 3 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x13 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x12
  exact E

private theorem sixPath27x9 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x13 : ([4,3,1]++[2,1]).Perm [4,3,2,1,1] ∨ ConjugateTable ([4,3,1]++[2,1]) [4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x15 : Both (rowsShape [4,3,2,1,1]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[4,3,2,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion27x13
  exact E

private theorem sixNode27x16 : Both (rowsShape [8,6,4,2,1]) (six 5 5 4 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x15 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion27x7
  exact E

private theorem sixPath27x10 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x17 : Both (rowsShape [5,4,3,3,1,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[5,4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion27x11
  exact E

private theorem sixNode27x18 : Both (rowsShape [8,6,4,2,1]) (six 5 5 4 4 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x17 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x12
  exact E

private theorem sixPath27x11 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x14 : ([4,2,2]++[2,2]).Perm [5,5,1,1] ∨ ConjugateTable ([4,2,2]++[2,2]) [5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x19 : Both (rowsShape [5,5,1,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,1,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x14
  exact E

private theorem sixMotion27x15 : ([5,5,1,1]++[3,3,2,2]).Perm [8,6,4,2,2] ∨ ConjugateTable ([5,5,1,1]++[3,3,2,2]) [8,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x20 : Both (rowsShape [8,6,4,2,2]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x19 sixAtom3_3_2_2x2_2_2_2_2 (by decide) sixMotion27x15
  exact E

private theorem sixPath27x12 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x20 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x16 : ([3,3,2,1]++[3,3,2,1]).Perm [8,6,4] ∨ ConjugateTable ([3,3,2,1]++[3,3,2,1]) [8,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x21 : Both (rowsShape [8,6,4]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[8,6,4]) sixAtom3_3_2_1x2_2_2_1_1_1 ⟨true,sixAtom3_3_2_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion27x16
  exact E

private theorem sixMotion27x17 : ([8,6,4]++[2,1]).Perm [8,6,4,2,1] ∨ ConjugateTable ([8,6,4]++[2,1]) [8,6,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x22 : Both (rowsShape [8,6,4,2,1]) (six 5 5 5 2 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x21 sixAtom2_1x1_1_1 (by decide) sixMotion27x17
  exact E

private theorem sixPath27x13 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x18 : ([5,3,2]++[4,2]).Perm [5,4,3,2,2] ∨ ConjugateTable ([5,3,2]++[4,2]) [5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x23 : Both (rowsShape [5,4,3,2,2]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion27x18
  exact E

private theorem sixMotion27x19 : ([5,4,3,2,2]++[3,1,1]).Perm [8,6,4,2,1] ∨ ConjugateTable ([5,4,3,2,2]++[3,1,1]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x24 : Both (rowsShape [8,6,4,2,1]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x23 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x14 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x20 : ([4,2,1,1,1]++[4,3,1]).Perm [8,4,3,2] ∨ ConjugateTable ([4,2,1,1,1]++[4,3,1]) [8,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x25 : Both (rowsShape [8,4,3,2]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[8,4,3,2]) sixAtom4_2_1_1_1x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion27x20
  exact E

private theorem sixMotion27x21 : ([8,4,3,2]++[6,2,1,1]).Perm (finiteSourceRows 17) ∨ ConjugateTable ([8,4,3,2]++[6,2,1,1]) (finiteSourceRows 17) :=
  by decide +kernel

private theorem sixPath27x15 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 6 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x25 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion27x21
  exact E

private theorem sixNode27x26 : Both (rowsShape [8,6,4]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[8,6,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_2_1x2_2_2_2_1 (by decide) sixMotion27x16
  exact E

private theorem sixMotion27x22 : ([8,6,4]++[2,2]).Perm [8,6,4,2,2] ∨ ConjugateTable ([8,6,4]++[2,2]) [8,6,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x27 : Both (rowsShape [8,6,4,2,2]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x26 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x22
  exact E

private theorem sixPath27x16 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x27 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x23 : ([3,3,2,1,1]++[3,3,2]).Perm [8,6,4] ∨ ConjugateTable ([3,3,2,1,1]++[3,3,2]) [8,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x28 : Both (rowsShape [8,6,4]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[8,6,4]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion27x23
  exact E

private theorem sixNode27x29 : Both (rowsShape [8,6,4,2,2]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x28 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x22
  exact E

private theorem sixPath27x17 : Both (rowsShape (finiteSourceRows 17)) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x29 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x24 : ([5,4,2,1]++[3]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,2,1]++[3]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x30 : Both (rowsShape [5,4,3,2,1]) (six 5 2 2 2 2 2) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_2_1x2_2_2_2_2_2 sixAtom3x3 (by decide) sixMotion27x24
  exact E

private theorem sixNode27x31 : Both (rowsShape [8,6,4,2,1]) (six 6 3 3 3 3 3) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x18 : Both (rowsShape (finiteSourceRows 17)) (six 7 4 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x32 : Both (rowsShape [5,4,3,2,1]) (six 5 3 2 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1x3_1 (by decide) sixMotion27x4
  exact E

private theorem sixNode27x33 : Both (rowsShape [8,6,4,2,1]) (six 6 4 3 3 3 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x19 : Both (rowsShape (finiteSourceRows 17)) (six 7 5 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x25 : ([5,4,1]++[3,2]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,1]++[3,2]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x34 : Both (rowsShape [5,4,3,2,1]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion27x25
  exact E

private theorem sixNode27x35 : Both (rowsShape [8,6,4,2,1]) (six 6 4 4 3 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x20 : Both (rowsShape (finiteSourceRows 17)) (six 7 5 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x26 : ([3,3,3,1]++[1]).Perm [5,3,3] ∨ ConjugateTable ([3,3,3,1]++[1]) [5,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x36 : Both (rowsShape [5,3,3]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion27x26
  exact E

private theorem sixMotion27x27 : ([5,3,3]++[4,2,2,1,1]).Perm [8,6,4,2,1] ∨ ConjugateTable ([5,3,3]++[4,2,2,1,1]) [8,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x37 : Both (rowsShape [8,6,4,2,1]) (six 6 4 4 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x36 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion27x27
  exact E

private theorem sixPath27x21 : Both (rowsShape (finiteSourceRows 17)) (six 7 5 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x38 : Both (rowsShape [5,4,3,2,2]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_2x3_1_1_1 (by decide) sixMotion27x18
  exact E

private theorem sixNode27x39 : Both (rowsShape [8,6,4,2,1]) (six 6 4 4 4 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x38 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x22 : Both (rowsShape (finiteSourceRows 17)) (six 7 5 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x28 : ([5,3,2]++[1]).Perm [5,3,2,1] ∨ ConjugateTable ([5,3,2]++[1]) [5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x40 : Both (rowsShape [5,3,2,1]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[5,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion27x28
  exact E

private theorem sixMotion27x29 : ([5,3,2,1]++[1]).Perm [5,3,2,1,1] ∨ ConjugateTable ([5,3,2,1]++[1]) [5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x41 : Both (rowsShape [5,3,2,1,1]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[5,3,2,1,1]) sixNode27x40 sixAtom1x1 (by decide) sixMotion27x29
  exact E

private theorem sixMotion27x30 : ([5,3,2,1,1]++[5,3,2]).Perm [8,6,4,2,2] ∨ ConjugateTable ([5,3,2,1,1]++[5,3,2]) [8,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x42 : Both (rowsShape [8,6,4,2,2]) (six 6 4 4 4 3 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x41 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion27x30
  exact E

private theorem sixPath27x23 : Both (rowsShape (finiteSourceRows 17)) (six 7 5 5 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x42 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x31 : ([5,3,2]++[4,1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,3,2]++[4,1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x43 : Both (rowsShape [5,4,3,2,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_1x3_2 (by decide) sixMotion27x31
  exact E

private theorem sixNode27x44 : Both (rowsShape [8,6,4,2,1]) (six 6 5 3 3 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x24 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x45 : Both (rowsShape [5,3,3]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion27x26
  exact E

private theorem sixNode27x46 : Both (rowsShape [8,6,4,2,1]) (six 6 5 3 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x45 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion27x27
  exact E

private theorem sixPath27x25 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x32 : ([3,3,2]++[3,1]).Perm [5,4,3] ∨ ConjugateTable ([3,3,2]++[3,1]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x47 : Both (rowsShape [5,4,3]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion27x32
  exact E

private theorem sixMotion27x33 : ([5,4,3]++[2,1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,3]++[2,1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x48 : Both (rowsShape [5,4,3,2,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixNode27x47 sixAtom2_1x1_1_1 (by decide) sixMotion27x33
  exact E

private theorem sixNode27x49 : Both (rowsShape [8,6,4,2,1]) (six 6 5 4 2 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x26 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x34 : ([5,4,3]++[2,2]).Perm [5,4,3,2,2] ∨ ConjugateTable ([5,4,3]++[2,2]) [5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x50 : Both (rowsShape [5,4,3,2,2]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x47 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x34
  exact E

private theorem sixNode27x51 : Both (rowsShape [8,6,4,2,1]) (six 6 5 4 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x50 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x27 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x35 : ([4,3,1]++[3,1]).Perm [5,3,3,1] ∨ ConjugateTable ([4,3,1]++[3,1]) [5,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x52 : Both (rowsShape [5,3,3,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[5,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion27x35
  exact E

private theorem sixNode27x53 : Both (rowsShape [8,6,4,2,2]) (six 6 5 4 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x52 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion27x9
  exact E

private theorem sixPath27x28 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x36 : ([3,3,2]++[3,2]).Perm [5,5,3] ∨ ConjugateTable ([3,3,2]++[3,2]) [5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x54 : Both (rowsShape [5,5,3]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion27x36
  exact E

private theorem sixMotion27x37 : ([5,5,3]++[2,2]).Perm [5,5,3,2,2] ∨ ConjugateTable ([5,5,3]++[2,2]) [5,5,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x55 : Both (rowsShape [5,5,3,2,2]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x54 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x37
  exact E

private theorem sixMotion27x38 : ([5,5,3,2,2]++[3,1,1]).Perm [8,6,4,2,2] ∨ ConjugateTable ([5,5,3,2,2]++[3,1,1]) [8,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x56 : Both (rowsShape [8,6,4,2,2]) (six 6 5 4 4 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x55 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x29 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x56 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x57 : Both (rowsShape [5,4,3,2,2]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion27x18
  exact E

private theorem sixNode27x58 : Both (rowsShape [8,6,4,2,1]) (six 6 5 5 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x57 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x30 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x39 : ([5,3,2]++[5,2]).Perm [5,5,3,2,2] ∨ ConjugateTable ([5,3,2]++[5,2]) [5,5,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x59 : Both (rowsShape [5,5,3,2,2]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_2x3_2_2 (by decide) sixMotion27x39
  exact E

private theorem sixNode27x60 : Both (rowsShape [8,6,4,2,2]) (six 6 5 5 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x59 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x31 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 6 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x60 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x40 : ([4,2,2,1,1]++[1]).Perm [6,3,1,1] ∨ ConjugateTable ([4,2,2,1,1]++[1]) [6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x61 : Both (rowsShape [6,3,1,1]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[6,3,1,1]) sixAtom4_2_2_1_1x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion27x40
  exact E

private theorem sixMotion27x41 : ([6,3,1,1]++[4,4]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,3,1,1]++[4,4]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x62 : Both (rowsShape [6,4,4,3,1,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode27x61 sixAtom4_4x2_2_2_2 (by decide) sixMotion27x41
  exact E

private theorem sixMotion27x42 : ([6,4,4,3,1,1]++[2,2]).Perm [8,6,4,3,1,1] ∨ ConjugateTable ([6,4,4,3,1,1]++[2,2]) [8,6,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x63 : Both (rowsShape [8,6,4,3,1,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[8,6,4,3,1,1]) sixNode27x62 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x42
  exact E

private theorem sixMotion27x43 : ([8,6,4,3,1,1]++[2,2]).Perm (finiteSourceRows 17) ∨ ConjugateTable ([8,6,4,3,1,1]++[2,2]) (finiteSourceRows 17) :=
  by decide +kernel

private theorem sixPath27x32 : Both (rowsShape (finiteSourceRows 17)) (six 7 6 6 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x63 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x43
  exact E

private theorem sixNode27x64 : Both (rowsShape [5,4,3]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion27x32
  exact E

private theorem sixNode27x65 : Both (rowsShape [5,4,3,2,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixNode27x64 sixAtom2_1x1_1_1 (by decide) sixMotion27x33
  exact E

private theorem sixNode27x66 : Both (rowsShape [8,6,4,2,1]) (six 6 6 3 2 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x33 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x67 : Both (rowsShape [5,4,3,2,2]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x64 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x34
  exact E

private theorem sixNode27x68 : Both (rowsShape [8,6,4,2,1]) (six 6 6 3 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x67 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x34 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x69 : Both (rowsShape [5,3,3,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion27x35
  exact E

private theorem sixNode27x70 : Both (rowsShape [8,6,4,2,2]) (six 6 6 3 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x69 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion27x9
  exact E

private theorem sixPath27x35 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x70 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x71 : Both (rowsShape [5,5,3]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion27x36
  exact E

private theorem sixMotion27x44 : ([5,5,3]++[2,1]).Perm [5,4,3,2,2] ∨ ConjugateTable ([5,5,3]++[2,1]) [5,4,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x72 : Both (rowsShape [5,4,3,2,2]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x71 sixAtom2_1x1_1_1 (by decide) sixMotion27x44
  exact E

private theorem sixNode27x73 : Both (rowsShape [8,6,4,2,1]) (six 6 6 4 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x72 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x36 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x73 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x74 : Both (rowsShape [5,5,3,2,2]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x71 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x37
  exact E

private theorem sixNode27x75 : Both (rowsShape [8,6,4,2,2]) (six 6 6 4 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x37 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x75 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x76 : Both (rowsShape [8,6,4]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[8,6,4]) sixAtom3_3_2_1_1x3_3_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion27x23
  exact E

private theorem sixNode27x77 : Both (rowsShape [8,6,4,2,2]) (six 6 6 4 4 1 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x76 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x22
  exact E

private theorem sixPath27x38 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 5 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x77 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x45 : ([4,2,2]++[4,2]).Perm [5,5,2,2] ∨ ConjugateTable ([4,2,2]++[4,2]) [5,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x78 : Both (rowsShape [5,5,2,2]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion27x45
  exact E

private theorem sixMotion27x46 : ([5,5,2,2]++[3,3,1,1]).Perm [8,6,4,2,2] ∨ ConjugateTable ([5,5,2,2]++[3,3,1,1]) [8,6,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x79 : Both (rowsShape [8,6,4,2,2]) (six 6 6 5 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x78 sixAtom3_3_1_1x2_2_2_1_1 (by decide) sixMotion27x46
  exact E

private theorem sixPath27x39 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 6 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x79 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x47 : ([3,3,1,1]++[3,3]).Perm [3,3,3,3,1,1] ∨ ConjugateTable ([3,3,1,1]++[3,3]) [3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x80 : Both (rowsShape [3,3,3,3,1,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion27x47
  exact E

private theorem sixMotion27x48 : ([3,3,3,3,1,1]++[2,2]).Perm [8,6,4] ∨ ConjugateTable ([3,3,3,3,1,1]++[2,2]) [8,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x81 : Both (rowsShape [8,6,4]) (six 5 5 4 2 1 1) := by
  have E := six_join (w:=[8,6,4]) sixNode27x80 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x48
  exact E

private theorem sixNode27x82 : Both (rowsShape [8,6,4,2,2]) (six 6 6 5 3 1 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x81 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x22
  exact E

private theorem sixPath27x40 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 6 4 2 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x82 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x49 : ([3,3,2,1]++[3,3]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x83 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion27x49
  exact E

private theorem sixMotion27x50 : ([3,3,3,3,2,1]++[2,1]).Perm [8,6,4] ∨ ConjugateTable ([3,3,3,3,2,1]++[2,1]) [8,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x84 : Both (rowsShape [8,6,4]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[8,6,4]) sixNode27x83 sixAtom2_1x1_1_1 (by decide) sixMotion27x50
  exact E

private theorem sixNode27x85 : Both (rowsShape [8,6,4,2,2]) (six 6 6 6 2 1 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x84 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x22
  exact E

private theorem sixPath27x41 : Both (rowsShape (finiteSourceRows 17)) (six 7 7 7 3 2 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x85 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x51 : ([4,3,1]++[4,2]).Perm [5,4,3,2] ∨ ConjugateTable ([4,3,1]++[4,2]) [5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x86 : Both (rowsShape [5,4,3,2]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2x3_1_1_1 (by decide) sixMotion27x51
  exact E

private theorem sixMotion27x52 : ([5,4,3,2]++[1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,3,2]++[1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x87 : Both (rowsShape [5,4,3,2,1]) (six 6 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixNode27x86 sixAtom1x1 (by decide) sixMotion27x52
  exact E

private theorem sixNode27x88 : Both (rowsShape [8,6,4,2,1]) (six 7 4 3 3 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x42 : Both (rowsShape (finiteSourceRows 17)) (six 8 5 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x89 : Both (rowsShape [5,3,3]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion27x26
  exact E

private theorem sixNode27x90 : Both (rowsShape [8,6,4,2,1]) (six 7 4 3 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x89 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion27x27
  exact E

private theorem sixPath27x43 : Both (rowsShape (finiteSourceRows 17)) (six 8 5 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x53 : ([3,3,3,1]++[2]).Perm [5,4,3] ∨ ConjugateTable ([3,3,3,1]++[2]) [5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x91 : Both (rowsShape [5,4,3]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion27x53
  exact E

private theorem sixNode27x92 : Both (rowsShape [5,4,3,2,1]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixNode27x91 sixAtom2_1x1_1_1 (by decide) sixMotion27x33
  exact E

private theorem sixNode27x93 : Both (rowsShape [8,6,4,2,1]) (six 7 4 4 2 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x44 : Both (rowsShape (finiteSourceRows 17)) (six 8 5 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x94 : Both (rowsShape [5,4,3,2,2]) (six 6 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x91 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x34
  exact E

private theorem sixNode27x95 : Both (rowsShape [8,6,4,2,1]) (six 7 4 4 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x94 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x45 : Both (rowsShape (finiteSourceRows 17)) (six 8 5 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x54 : ([5,3,3]++[1]).Perm [5,3,3,1] ∨ ConjugateTable ([5,3,3]++[1]) [5,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x96 : Both (rowsShape [5,3,3,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3,1]) sixNode27x36 sixAtom1x1 (by decide) sixMotion27x54
  exact E

private theorem sixNode27x97 : Both (rowsShape [8,6,4,2,2]) (six 7 4 4 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x96 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion27x9
  exact E

private theorem sixPath27x46 : Both (rowsShape (finiteSourceRows 17)) (six 8 5 5 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x97 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x98 : Both (rowsShape [5,5,3,2,2]) (six 6 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_2x4_1_1_1 (by decide) sixMotion27x39
  exact E

private theorem sixNode27x99 : Both (rowsShape [8,6,4,2,2]) (six 7 4 4 4 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x98 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x47 : Both (rowsShape (finiteSourceRows 17)) (six 8 5 5 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x99 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x100 : Both (rowsShape [5,4,3]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion27x53
  exact E

private theorem sixNode27x101 : Both (rowsShape [5,4,3,2,1]) (six 6 4 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixNode27x100 sixAtom2_1x1_1_1 (by decide) sixMotion27x33
  exact E

private theorem sixNode27x102 : Both (rowsShape [8,6,4,2,1]) (six 7 5 3 2 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x101 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x48 : Both (rowsShape (finiteSourceRows 17)) (six 8 6 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x103 : Both (rowsShape [5,4,3,2,2]) (six 6 4 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x100 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x34
  exact E

private theorem sixNode27x104 : Both (rowsShape [8,6,4,2,1]) (six 7 5 3 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x103 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x49 : Both (rowsShape (finiteSourceRows 17)) (six 8 6 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x105 : Both (rowsShape [5,3,3,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[5,3,3,1]) sixNode27x45 sixAtom1x1 (by decide) sixMotion27x54
  exact E

private theorem sixNode27x106 : Both (rowsShape [8,6,4,2,2]) (six 7 5 3 3 3 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x105 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion27x9
  exact E

private theorem sixPath27x50 : Both (rowsShape (finiteSourceRows 17)) (six 8 6 4 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x106 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x107 : Both (rowsShape [5,5,3]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x3_1_1 (by decide) sixMotion27x36
  exact E

private theorem sixNode27x108 : Both (rowsShape [5,4,3,2,2]) (six 6 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x107 sixAtom2_1x1_1_1 (by decide) sixMotion27x44
  exact E

private theorem sixNode27x109 : Both (rowsShape [8,6,4,2,1]) (six 7 5 4 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x108 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x51 : Both (rowsShape (finiteSourceRows 17)) (six 8 6 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x110 : Both (rowsShape [5,5,3,2,2]) (six 6 4 3 2 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x107 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x37
  exact E

private theorem sixNode27x111 : Both (rowsShape [8,6,4,2,2]) (six 7 5 4 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x110 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x52 : Both (rowsShape (finiteSourceRows 17)) (six 8 6 5 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x111 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x112 : Both (rowsShape [5,5,3,2,2]) (six 6 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixAtom5_3_2x3_2_2_1_1_1 sixAtom5_2x3_2_2 (by decide) sixMotion27x39
  exact E

private theorem sixNode27x113 : Both (rowsShape [8,6,4,2,2]) (six 7 5 5 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x112 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x53 : Both (rowsShape (finiteSourceRows 17)) (six 8 6 6 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x113 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x55 : ([3,3,2]++[2,1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2]++[2,1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x114 : Both (rowsShape [5,4,2]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion27x55
  exact E

private theorem sixNode27x115 : Both (rowsShape [5,4,3,2,1]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixNode27x114 sixAtom3_1x2_2 (by decide) sixMotion27x4
  exact E

private theorem sixNode27x116 : Both (rowsShape [8,6,4,2,1]) (six 7 6 2 2 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x54 : Both (rowsShape (finiteSourceRows 17)) (six 8 7 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x117 : Both (rowsShape [5,5,3]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion27x36
  exact E

private theorem sixNode27x118 : Both (rowsShape [5,4,3,2,2]) (six 6 5 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x117 sixAtom2_1x1_1_1 (by decide) sixMotion27x44
  exact E

private theorem sixNode27x119 : Both (rowsShape [8,6,4,2,1]) (six 7 6 3 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x118 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x55 : Both (rowsShape (finiteSourceRows 17)) (six 8 7 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x120 : Both (rowsShape [5,5,3,2,2]) (six 6 5 2 2 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x117 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x37
  exact E

private theorem sixNode27x121 : Both (rowsShape [8,6,4,2,2]) (six 7 6 3 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x120 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x56 : Both (rowsShape (finiteSourceRows 17)) (six 8 7 4 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x121 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x56 : ([5,2,2]++[5,3]).Perm [5,5,3,2,2] ∨ ConjugateTable ([5,2,2]++[5,3]) [5,5,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x122 : Both (rowsShape [5,5,3,2,2]) (six 6 5 3 1 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixAtom5_2_2x3_2_1_1_1_1 sixAtom5_3x3_3_2 (by decide) sixMotion27x56
  exact E

private theorem sixNode27x123 : Both (rowsShape [8,6,4,2,2]) (six 7 6 4 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x122 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x57 : Both (rowsShape (finiteSourceRows 17)) (six 8 7 5 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x123 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x124 : Both (rowsShape [5,4,3,2,2]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x64 sixAtom2_2x2_2 (by decide) sixMotion27x34
  exact E

private theorem sixNode27x125 : Both (rowsShape [8,6,4,2,1]) (six 7 7 2 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x124 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x58 : Both (rowsShape (finiteSourceRows 17)) (six 8 8 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x125 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixMotion27x57 : ([3,3,2]++[2,2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2]++[2,2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x126 : Both (rowsShape [5,5,2]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion27x57
  exact E

private theorem sixMotion27x58 : ([5,5,2]++[3,2]).Perm [5,5,3,2,2] ∨ ConjugateTable ([5,5,2]++[3,2]) [5,5,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode27x127 : Both (rowsShape [5,5,3,2,2]) (six 6 6 2 1 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x126 sixAtom3_2x2_2_1 (by decide) sixMotion27x58
  exact E

private theorem sixNode27x128 : Both (rowsShape [8,6,4,2,2]) (six 7 7 3 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x127 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x59 : Both (rowsShape (finiteSourceRows 17)) (six 8 8 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x128 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x59 : ([3,3,2,2]++[1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2,2]++[1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x129 : Both (rowsShape [5,4,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2_2x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion27x59
  exact E

private theorem sixNode27x130 : Both (rowsShape [5,4,3,2,1]) (six 7 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixNode27x129 sixAtom3_1x2_2 (by decide) sixMotion27x4
  exact E

private theorem sixNode27x131 : Both (rowsShape [8,6,4,2,1]) (six 8 5 2 2 2 2) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x5
  exact E

private theorem sixPath27x60 : Both (rowsShape (finiteSourceRows 17)) (six 9 6 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x132 : Both (rowsShape [5,5,3]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x4_1 (by decide) sixMotion27x36
  exact E

private theorem sixNode27x133 : Both (rowsShape [5,4,3,2,2]) (six 7 4 2 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x132 sixAtom2_1x1_1_1 (by decide) sixMotion27x44
  exact E

private theorem sixNode27x134 : Both (rowsShape [8,6,4,2,1]) (six 8 5 3 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x133 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x61 : Both (rowsShape (finiteSourceRows 17)) (six 9 6 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x134 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x135 : Both (rowsShape [5,5,3,2,2]) (six 7 4 2 2 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x132 sixAtom2_2x1_1_1_1 (by decide) sixMotion27x37
  exact E

private theorem sixNode27x136 : Both (rowsShape [8,6,4,2,2]) (six 8 5 3 3 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x135 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x62 : Both (rowsShape (finiteSourceRows 17)) (six 9 6 4 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x136 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixMotion27x60 : ([3,3,2,2]++[2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2,2]++[2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode27x137 : Both (rowsShape [5,5,2]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion27x60
  exact E

private theorem sixNode27x138 : Both (rowsShape [5,5,3,2,2]) (six 7 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x137 sixAtom3_2x2_2_1 (by decide) sixMotion27x58
  exact E

private theorem sixNode27x139 : Both (rowsShape [8,6,4,2,2]) (six 8 5 4 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x138 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x63 : Both (rowsShape (finiteSourceRows 17)) (six 9 6 5 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x139 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x140 : Both (rowsShape [5,4,3,2,2]) (six 7 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,2]) sixNode27x100 sixAtom2_2x2_2 (by decide) sixMotion27x34
  exact E

private theorem sixNode27x141 : Both (rowsShape [8,6,4,2,1]) (six 8 6 2 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,1]) sixNode27x140 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x19
  exact E

private theorem sixPath27x64 : Both (rowsShape (finiteSourceRows 17)) (six 9 7 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion27x1
  exact E

private theorem sixNode27x142 : Both (rowsShape [5,5,3,2,2]) (six 7 5 2 1 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x107 sixAtom2_2x2_2 (by decide) sixMotion27x37
  exact E

private theorem sixNode27x143 : Both (rowsShape [8,6,4,2,2]) (six 8 6 3 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x142 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x65 : Both (rowsShape (finiteSourceRows 17)) (six 9 7 4 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x143 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x144 : Both (rowsShape [5,5,3,2,2]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x117 sixAtom2_2x2_2 (by decide) sixMotion27x37
  exact E

private theorem sixNode27x145 : Both (rowsShape [8,6,4,2,2]) (six 8 7 2 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x144 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x66 : Both (rowsShape (finiteSourceRows 17)) (six 9 8 3 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x145 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

private theorem sixNode27x146 : Both (rowsShape [5,5,3,2,2]) (six 8 5 1 1 1 1) := by
  have E := six_join (w:=[5,5,3,2,2]) sixNode27x132 sixAtom2_2x2_2 (by decide) sixMotion27x37
  exact E

private theorem sixNode27x147 : Both (rowsShape [8,6,4,2,2]) (six 9 6 2 2 2 1) := by
  have E := six_join (w:=[8,6,4,2,2]) sixNode27x146 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x38
  exact E

private theorem sixPath27x67 : Both (rowsShape (finiteSourceRows 17)) (six 10 7 3 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 17)) sixNode27x147 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion27x10
  exact E

theorem sixEx27_valid : ∀ x ∈ sixEx27, SixLabel.valid 17 x := by
  simp only [sixEx27,List.forall_mem_cons]
  exact ⟨sixPath27x0,
    sixPath27x1,
    sixPath27x2,
    sixPath27x3,
    sixPath27x4,
    sixPath27x5,
    sixPath27x6,
    sixPath27x7,
    sixPath27x8,
    sixPath27x9,
    sixPath27x10,
    sixPath27x11,
    sixPath27x12,
    sixPath27x13,
    sixPath27x14,
    sixPath27x15,
    sixPath27x16,
    sixPath27x17,
    sixPath27x18,
    sixPath27x19,
    sixPath27x20,
    sixPath27x21,
    sixPath27x22,
    sixPath27x23,
    sixPath27x24,
    sixPath27x25,
    sixPath27x26,
    sixPath27x27,
    sixPath27x28,
    sixPath27x29,
    sixPath27x30,
    sixPath27x31,
    sixPath27x32,
    sixPath27x33,
    sixPath27x34,
    sixPath27x35,
    sixPath27x36,
    sixPath27x37,
    sixPath27x38,
    sixPath27x39,
    sixPath27x40,
    sixPath27x41,
    sixPath27x42,
    sixPath27x43,
    sixPath27x44,
    sixPath27x45,
    sixPath27x46,
    sixPath27x47,
    sixPath27x48,
    sixPath27x49,
    sixPath27x50,
    sixPath27x51,
    sixPath27x52,
    sixPath27x53,
    sixPath27x54,
    sixPath27x55,
    sixPath27x56,
    sixPath27x57,
    sixPath27x58,
    sixPath27x59,
    sixPath27x60,
    sixPath27x61,
    sixPath27x62,
    sixPath27x63,
    sixPath27x64,
    sixPath27x65,
    sixPath27x66,
    sixPath27x67,by simp⟩

#print axioms sixEx27_valid
end
end KiwiLean.S0047.FiniteCore
