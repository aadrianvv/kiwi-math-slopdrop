import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion30
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 35. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion35x0 : ([4,3,3,1]++[3,2,1]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,1]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x0 : Both (rowsShape [4,3,3,3,2,1,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x0
  exact E

private theorem sixMotion35x1 : ([4,3,3,3,2,1,1]++[3,2,1]).Perm [10,7,5,1] ∨ ConjugateTable ([4,3,3,3,2,1,1]++[3,2,1]) [10,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x1 : Both (rowsShape [10,7,5,1]) (six 4 4 4 4 4 3) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x0 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixMotion35x2 : ([10,7,5,1]++[3,2,1]).Perm [10,7,5,3,2,1,1] ∨ ConjugateTable ([10,7,5,1]++[3,2,1]) [10,7,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x2 : Both (rowsShape [10,7,5,3,2,1,1]) (six 5 5 5 5 5 4) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixMotion35x3 : ([10,7,5,3,2,1,1]++[3,2,1]).Perm (finiteSourceRows 25) ∨ ConjugateTable ([10,7,5,3,2,1,1]++[3,2,1]) (finiteSourceRows 25) :=
  by decide +kernel

private theorem sixPath35x0 : Both (rowsShape (finiteSourceRows 25)) (six 6 6 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x4 : ([4,3,2,1]++[3,3,1]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,1]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x3 : Both (rowsShape [4,3,3,3,2,1,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion35x4
  exact E

private theorem sixNode35x4 : Both (rowsShape [10,7,5,1]) (six 5 4 4 4 3 3) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x5 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 5 5 5 4 4) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x1 : Both (rowsShape (finiteSourceRows 25)) (six 7 6 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x6 : Both (rowsShape [4,3,3,3,2,1,1]) (six 4 3 3 3 3 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2_1x2_1_1_1_1 (by decide) sixMotion35x0
  exact E

private theorem sixNode35x7 : Both (rowsShape [10,7,5,1]) (six 5 4 4 4 4 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x8 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 5 5 5 5 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x2 : Both (rowsShape (finiteSourceRows 25)) (six 7 6 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x5 : ([3,3,1,1]++[4,3,2]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([3,3,1,1]++[4,3,2]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x9 : Both (rowsShape [4,3,3,3,2,1,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion35x5
  exact E

private theorem sixNode35x10 : Both (rowsShape [10,7,5,1]) (six 5 5 4 3 3 3) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x11 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 5 4 4 4) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x3 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x12 : Both (rowsShape [4,3,3,3,2,1,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion35x5
  exact E

private theorem sixNode35x13 : Both (rowsShape [10,7,5,1]) (six 5 5 4 4 3 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x14 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 5 5 4 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x4 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x6 : ([3,3,2]++[4,3,2,1]).Perm [4,3,3,3,2,2,1] ∨ ConjugateTable ([3,3,2]++[4,3,2,1]) [4,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x15 : Both (rowsShape [4,3,3,3,2,2,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion35x6
  exact E

private theorem sixMotion35x7 : ([4,3,3,3,2,2,1]++[3,1,1]).Perm [10,7,5,1] ∨ ConjugateTable ([4,3,3,3,2,2,1]++[3,1,1]) [10,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x16 : Both (rowsShape [10,7,5,1]) (six 5 5 4 4 4 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x15 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x17 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 5 5 5 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x5 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x8 : ([4,3,1,1]++[3,3,2]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,2]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x18 : Both (rowsShape [4,3,3,3,2,1,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion35x8
  exact E

private theorem sixNode35x19 : Both (rowsShape [10,7,5,1]) (six 5 5 5 3 3 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x20 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 6 4 4 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x6 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x21 : Both (rowsShape [4,3,3,3,2,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion35x8
  exact E

private theorem sixNode35x22 : Both (rowsShape [10,7,5,1]) (six 5 5 5 4 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x23 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 6 5 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x7 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x9 : ([3,3,2,1]++[4,3,2]).Perm [4,3,3,3,2,2,1] ∨ ConjugateTable ([3,3,2,1]++[4,3,2]) [4,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x24 : Both (rowsShape [4,3,3,3,2,2,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion35x9
  exact E

private theorem sixNode35x25 : Both (rowsShape [10,7,5,1]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x24 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x26 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 6 5 4 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x8 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 7 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x10 : ([4,3,2]++[4,3,2,1]).Perm [4,4,3,3,2,2,1] ∨ ConjugateTable ([4,3,2]++[4,3,2,1]) [4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x27 : Both (rowsShape [4,4,3,3,2,2,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion35x10
  exact E

private theorem sixMotion35x11 : ([4,4,3,3,2,2,1]++[3,1,1]).Perm [10,7,5,2] ∨ ConjugateTable ([4,4,3,3,2,2,1]++[3,1,1]) [10,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x28 : Both (rowsShape [10,7,5,2]) (six 5 5 5 4 4 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x27 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixMotion35x12 : ([10,7,5,2]++[3,1,1]).Perm [10,7,5,3,2,1,1] ∨ ConjugateTable ([10,7,5,2]++[3,1,1]) [10,7,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x29 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x28 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x9 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x13 : ([4,3,2,1]++[3,3,2]).Perm [4,3,3,3,2,2,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,2]) [4,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x30 : Both (rowsShape [4,3,3,3,2,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion35x13
  exact E

private theorem sixNode35x31 : Both (rowsShape [10,7,5,1]) (six 5 5 5 5 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x30 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x32 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 6 6 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x10 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 7 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x14 : ([4,3,2,1]++[4,3,2]).Perm [4,4,3,3,2,2,1] ∨ ConjugateTable ([4,3,2,1]++[4,3,2]) [4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x33 : Both (rowsShape [4,4,3,3,2,2,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion35x14
  exact E

private theorem sixNode35x34 : Both (rowsShape [10,7,5,2]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x33 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x35 : Both (rowsShape [10,7,5,3,2,1,1]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x34 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x11 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 7 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x15 : ([4,3,2,1]++[3,1,1]).Perm [7,4,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,1,1]) [7,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x36 : Both (rowsShape [7,4,3,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[7,4,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x15
  exact E

private theorem sixMotion35x16 : ([7,4,3,1]++[6,2,2]).Perm [7,6,4,3,2,2,1] ∨ ConjugateTable ([7,4,3,1]++[6,2,2]) [7,6,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x37 : Both (rowsShape [7,6,4,3,2,2,1]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x36 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion35x16
  exact E

private theorem sixMotion35x17 : ([7,6,4,3,2,2,1]++[3,1,1]).Perm [10,7,5,3,2,2,1] ∨ ConjugateTable ([7,6,4,3,2,2,1]++[3,1,1]) [10,7,5,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x38 : Both (rowsShape [10,7,5,3,2,2,1]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x37 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixMotion35x18 : ([10,7,5,3,2,2,1]++[3,1,1]).Perm (finiteSourceRows 25) ∨ ConjugateTable ([10,7,5,3,2,2,1]++[3,1,1]) (finiteSourceRows 25) :=
  by decide +kernel

private theorem sixPath35x12 : Both (rowsShape (finiteSourceRows 25)) (six 7 7 7 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x38 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x19 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x39 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion35x19
  exact E

private theorem sixNode35x40 : Both (rowsShape [4,3,3,3,2,1,1]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixNode35x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x0
  exact E

private theorem sixNode35x41 : Both (rowsShape [10,7,5,1]) (six 6 5 3 3 3 3) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x42 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 4 4 4 4) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x13 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x43 : Both (rowsShape [4,3,3,3,2,1,1]) (six 5 4 3 2 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom4_3_1_1x3_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion35x8
  exact E

private theorem sixNode35x44 : Both (rowsShape [10,7,5,1]) (six 6 5 4 3 3 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x45 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 5 4 4 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x14 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x46 : Both (rowsShape [4,3,3,3,2,1,1]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom4_3_1_1x3_2_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion35x8
  exact E

private theorem sixNode35x47 : Both (rowsShape [10,7,5,1]) (six 6 5 4 4 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x48 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 5 5 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x15 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x49 : Both (rowsShape [4,3,3,3,2,2,1]) (six 5 4 3 3 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion35x9
  exact E

private theorem sixNode35x50 : Both (rowsShape [10,7,5,1]) (six 6 5 4 4 3 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x49 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x51 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 5 5 4 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x16 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x52 : Both (rowsShape [4,4,3,3,2,2,1]) (six 5 4 3 3 3 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion35x10
  exact E

private theorem sixNode35x53 : Both (rowsShape [10,7,5,2]) (six 6 5 4 4 4 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x52 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x54 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 5 5 5 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x17 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x20 : ([3,3,2,1,1]++[4,3]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[4,3]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x55 : Both (rowsShape [4,3,3,3,2,1,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom3_3_2_1_1x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x20
  exact E

private theorem sixNode35x56 : Both (rowsShape [10,7,5,1]) (six 6 5 5 3 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x57 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 6 4 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x18 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x58 : Both (rowsShape [4,3,3,3,2,2,1]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion35x13
  exact E

private theorem sixNode35x59 : Both (rowsShape [10,7,5,1]) (six 6 5 5 3 3 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x58 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x60 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 6 4 4 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x19 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x61 : Both (rowsShape [4,3,3,3,2,2,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion35x13
  exact E

private theorem sixNode35x62 : Both (rowsShape [10,7,5,1]) (six 6 5 5 4 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x61 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x63 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 6 5 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x20 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x21 : ([3,3,2,2]++[4,4,1]).Perm [4,4,3,3,2,2,1] ∨ ConjugateTable ([3,3,2,2]++[4,4,1]) [4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x64 : Both (rowsShape [4,4,3,3,2,2,1]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion35x21
  exact E

private theorem sixNode35x65 : Both (rowsShape [10,7,5,2]) (six 6 5 5 4 3 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x64 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x66 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 6 5 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x65 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x21 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x67 : Both (rowsShape [7,4,3,1]) (six 4 3 3 2 2 1) := by
  have E := six_join (w:=[7,4,3,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x15
  exact E

private theorem sixNode35x68 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 5 5 4 4 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x67 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion35x16
  exact E

private theorem sixNode35x69 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x68 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x22 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x69 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x22 : ([4,3,1,1,1]++[3,3,3]).Perm [4,3,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,1,1,1]++[3,3,3]) [4,3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x70 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion35x22
  exact E

private theorem sixMotion35x23 : ([4,3,3,3,3,1,1,1]++[2,2]).Perm [10,7,5,1] ∨ ConjugateTable ([4,3,3,3,3,1,1,1]++[2,2]) [10,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x71 : Both (rowsShape [10,7,5,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x70 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x72 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 6 6 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x23 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x73 : Both (rowsShape [4,4,3,3,2,2,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_2x3_2_2_2 (by decide) sixMotion35x14
  exact E

private theorem sixNode35x74 : Both (rowsShape [10,7,5,2]) (six 6 5 5 5 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x73 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x75 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 6 6 6 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x24 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x76 : Both (rowsShape [7,4,3,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[7,4,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion35x15
  exact E

private theorem sixNode35x77 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 5 5 5 3 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x76 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion35x16
  exact E

private theorem sixNode35x78 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 6 6 6 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x77 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x25 : Both (rowsShape (finiteSourceRows 25)) (six 8 7 7 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x78 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x24 : ([3,3,3,1]++[4,2,1]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([3,3,3,1]++[4,2,1]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x79 : Both (rowsShape [4,3,3,3,2,1,1]) (six 5 5 2 2 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion35x24
  exact E

private theorem sixNode35x80 : Both (rowsShape [10,7,5,1]) (six 6 6 3 3 3 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x81 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 4 4 4 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x26 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x82 : Both (rowsShape [4,3,3,3,2,1,1]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixAtom3_3_2_1_1x3_3_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x20
  exact E

private theorem sixNode35x83 : Both (rowsShape [10,7,5,1]) (six 6 6 4 3 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x84 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 5 4 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x27 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x85 : Both (rowsShape [4,3,3,3,2,2,1]) (six 5 5 3 2 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion35x13
  exact E

private theorem sixNode35x86 : Both (rowsShape [10,7,5,1]) (six 6 6 4 3 3 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x85 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x87 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 5 4 4 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x28 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x88 : Both (rowsShape [4,3,3,3,2,2,1]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion35x13
  exact E

private theorem sixNode35x89 : Both (rowsShape [10,7,5,1]) (six 6 6 4 4 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x88 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x90 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 5 5 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x29 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x91 : Both (rowsShape [4,4,3,3,2,2,1]) (six 5 5 3 3 2 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion35x14
  exact E

private theorem sixNode35x92 : Both (rowsShape [10,7,5,2]) (six 6 6 4 4 3 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x91 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x93 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 5 5 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x92 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x30 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x94 : Both (rowsShape [7,4,3,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[7,4,3,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x15
  exact E

private theorem sixNode35x95 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x94 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion35x16
  exact E

private theorem sixNode35x96 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 7 5 5 5 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x95 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x31 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x96 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x25 : ([4,3,1]++[3,3]).Perm [4,3,3,3,1] ∨ ConjugateTable ([4,3,1]++[3,3]) [4,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x97 : Both (rowsShape [4,3,3,3,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion35x25
  exact E

private theorem sixMotion35x26 : ([4,3,3,3,1]++[2,1]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,3,3,1]++[2,1]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x98 : Both (rowsShape [4,3,3,3,2,1,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixNode35x97 sixAtom2_1x1_1_1 (by decide) sixMotion35x26
  exact E

private theorem sixNode35x99 : Both (rowsShape [10,7,5,1]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x98 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x100 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 6 3 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x32 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x27 : ([4,3,3,3,1]++[2,2]).Perm [4,3,3,3,2,2,1] ∨ ConjugateTable ([4,3,3,3,1]++[2,2]) [4,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x101 : Both (rowsShape [4,3,3,3,2,2,1]) (six 5 5 4 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x97 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x27
  exact E

private theorem sixNode35x102 : Both (rowsShape [10,7,5,1]) (six 6 6 5 3 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x101 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x103 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 6 4 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x102 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x33 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x104 : Both (rowsShape [4,4,3,3,2,2,1]) (six 5 5 4 2 2 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_2_1x3_3_2_1_1 (by decide) sixMotion35x10
  exact E

private theorem sixNode35x105 : Both (rowsShape [10,7,5,2]) (six 6 6 5 3 3 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x104 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x106 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 6 4 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x105 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x34 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x28 : ([4,3,1,1]++[3,3,3,1]).Perm [4,3,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,3,1]) [4,3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x107 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_3_1x3_3_2_2 (by decide) sixMotion35x28
  exact E

private theorem sixNode35x108 : Both (rowsShape [10,7,5,1]) (six 6 6 5 4 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x107 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x109 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 6 5 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x35 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x29 : ([4,3,1]++[4,3]).Perm [4,4,3,3,1] ∨ ConjugateTable ([4,3,1]++[4,3]) [4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x110 : Both (rowsShape [4,4,3,3,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x29
  exact E

private theorem sixMotion35x30 : ([4,4,3,3,1]++[2,2]).Perm [4,4,3,3,2,2,1] ∨ ConjugateTable ([4,4,3,3,1]++[2,2]) [4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x111 : Both (rowsShape [4,4,3,3,2,2,1]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x110 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x30
  exact E

private theorem sixNode35x112 : Both (rowsShape [10,7,5,2]) (six 6 6 5 4 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x111 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x113 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 6 5 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x112 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x36 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x31 : ([3,3,1,1]++[4,2,1]).Perm [7,4,3,1] ∨ ConjugateTable ([3,3,1,1]++[4,2,1]) [7,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x114 : Both (rowsShape [7,4,3,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[7,4,3,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion35x31
  exact E

private theorem sixNode35x115 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 6 5 4 3 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x114 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion35x16
  exact E

private theorem sixNode35x116 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 7 6 5 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x115 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x37 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x116 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x32 : ([4,3,1,1,1]++[4,3,3]).Perm [4,4,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,1,1,1]++[4,3,3]) [4,4,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x117 : Both (rowsShape [4,4,3,3,3,1,1,1]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,1,1,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_2_2 (by decide) sixMotion35x32
  exact E

private theorem sixMotion35x33 : ([4,4,3,3,3,1,1,1]++[2,2]).Perm [10,7,5,2] ∨ ConjugateTable ([4,4,3,3,3,1,1,1]++[2,2]) [10,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x118 : Both (rowsShape [10,7,5,2]) (six 6 6 5 5 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x117 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x33
  exact E

private theorem sixNode35x119 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 6 6 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x118 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x38 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x34 : ([4,3,1]++[2,2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,1]++[2,2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x120 : Both (rowsShape [5,4,2,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x34
  exact E

private theorem sixMotion35x35 : ([5,4,2,1]++[4,3,2]).Perm [7,6,4,3,1] ∨ ConjugateTable ([5,4,2,1]++[4,3,2]) [7,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x121 : Both (rowsShape [7,6,4,3,1]) (six 5 5 4 4 2 1) := by
  have E := six_join (w:=[7,6,4,3,1]) sixNode35x120 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion35x35
  exact E

private theorem sixMotion35x36 : ([7,6,4,3,1]++[2,2]).Perm [7,6,4,3,2,2,1] ∨ ConjugateTable ([7,6,4,3,1]++[2,2]) [7,6,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x122 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 6 5 5 2 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x121 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x36
  exact E

private theorem sixNode35x123 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 7 6 6 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x122 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x39 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 7 7 4 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x123 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x37 : ([4,3,2]++[3,3]).Perm [4,3,3,3,2] ∨ ConjugateTable ([4,3,2]++[3,3]) [4,3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x124 : Both (rowsShape [4,3,3,3,2]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion35x37
  exact E

private theorem sixMotion35x38 : ([4,3,3,3,2]++[2,1]).Perm [4,3,3,3,2,2,1] ∨ ConjugateTable ([4,3,3,3,2]++[2,1]) [4,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x125 : Both (rowsShape [4,3,3,3,2,2,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x124 sixAtom2_1x1_1_1 (by decide) sixMotion35x38
  exact E

private theorem sixNode35x126 : Both (rowsShape [10,7,5,1]) (six 6 6 6 2 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x125 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x127 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 7 3 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x126 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x40 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x128 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_3_1x3_3_3_1 (by decide) sixMotion35x28
  exact E

private theorem sixNode35x129 : Both (rowsShape [10,7,5,1]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x128 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x130 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 7 4 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x129 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x41 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x39 : ([4,3,2]++[4,3]).Perm [4,4,3,3,2] ∨ ConjugateTable ([4,3,2]++[4,3]) [4,4,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x131 : Both (rowsShape [4,4,3,3,2]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x39
  exact E

private theorem sixMotion35x40 : ([4,4,3,3,2]++[2,1]).Perm [4,4,3,3,2,2,1] ∨ ConjugateTable ([4,4,3,3,2]++[2,1]) [4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x132 : Both (rowsShape [4,4,3,3,2,2,1]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x131 sixAtom2_1x1_1_1 (by decide) sixMotion35x40
  exact E

private theorem sixNode35x133 : Both (rowsShape [10,7,5,2]) (six 6 6 6 3 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x132 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x134 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 7 4 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x133 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x42 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x134 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x41 : ([4,3,1,1]++[3,2,1]).Perm [7,4,3,1] ∨ ConjugateTable ([4,3,1,1]++[3,2,1]) [7,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x135 : Both (rowsShape [7,4,3,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[7,4,3,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion35x41
  exact E

private theorem sixNode35x136 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x135 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion35x16
  exact E

private theorem sixNode35x137 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 7 7 4 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x136 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x43 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x137 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixNode35x138 : Both (rowsShape [4,4,3,3,3,1,1,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,1,1,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_3_1 (by decide) sixMotion35x32
  exact E

private theorem sixNode35x139 : Both (rowsShape [10,7,5,2]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x138 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x33
  exact E

private theorem sixNode35x140 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 7 5 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x139 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x44 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x140 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x42 : ([4,3,2]++[2,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2]++[2,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x141 : Both (rowsShape [5,4,2,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion35x42
  exact E

private theorem sixNode35x142 : Both (rowsShape [7,6,4,3,1]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[7,6,4,3,1]) sixNode35x141 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion35x35
  exact E

private theorem sixNode35x143 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 6 6 4 2 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x142 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x36
  exact E

private theorem sixNode35x144 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 7 7 5 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x143 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x45 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x144 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x43 : ([3,3,2,1]++[5,2,1]).Perm [7,5,3,1,1] ∨ ConjugateTable ([3,3,2,1]++[5,2,1]) [7,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x145 : Both (rowsShape [7,5,3,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,5,3,1,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion35x43
  exact E

private theorem sixMotion35x44 : ([7,5,3,1,1]++[4,3,1]).Perm [7,5,4,3,3,1,1,1] ∨ ConjugateTable ([7,5,3,1,1]++[4,3,1]) [7,5,4,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x146 : Both (rowsShape [7,5,4,3,3,1,1,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[7,5,4,3,3,1,1,1]) sixNode35x145 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x44
  exact E

private theorem sixMotion35x45 : ([7,5,4,3,3,1,1,1]++[2,2]).Perm [10,7,5,3,2,1,1] ∨ ConjugateTable ([7,5,4,3,3,1,1,1]++[2,2]) [10,7,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x147 : Both (rowsShape [10,7,5,3,2,1,1]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x146 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x45
  exact E

private theorem sixPath35x46 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x46 : ([5,3,2]++[2,1]).Perm [5,3,2,2,1] ∨ ConjugateTable ([5,3,2]++[2,1]) [5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x148 : Both (rowsShape [5,3,2,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,3,2,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion35x46
  exact E

private theorem sixMotion35x47 : ([5,3,2,2,1]++[4,4]).Perm [7,6,4,3,1] ∨ ConjugateTable ([5,3,2,2,1]++[4,4]) [7,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x149 : Both (rowsShape [7,6,4,3,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[7,6,4,3,1]) sixNode35x148 sixAtom4_4x2_2_2_2 (by decide) sixMotion35x47
  exact E

private theorem sixNode35x150 : Both (rowsShape [7,6,4,3,2,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[7,6,4,3,2,2,1]) sixNode35x149 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x36
  exact E

private theorem sixNode35x151 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 7 7 6 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x150 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x17
  exact E

private theorem sixPath35x47 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 7 3 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x151 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixMotion35x48 : ([5,2,1,1,1]++[4,4]).Perm [5,4,4,2,1,1,1] ∨ ConjugateTable ([5,2,1,1,1]++[4,4]) [5,4,4,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x152 : Both (rowsShape [5,4,4,2,1,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,2,1,1,1]) sixAtom5_2_1_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion35x48
  exact E

private theorem sixMotion35x49 : ([5,4,4,2,1,1,1]++[3,3,2]).Perm [10,7,5,3,1] ∨ ConjugateTable ([5,4,4,2,1,1,1]++[3,3,2]) [10,7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x153 : Both (rowsShape [10,7,5,3,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[10,7,5,3,1]) sixNode35x152 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion35x49
  exact E

private theorem sixMotion35x50 : ([10,7,5,3,1]++[2,2]).Perm [10,7,5,3,2,2,1] ∨ ConjugateTable ([10,7,5,3,1]++[2,2]) [10,7,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x154 : Both (rowsShape [10,7,5,3,2,2,1]) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=[10,7,5,3,2,2,1]) sixNode35x153 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x50
  exact E

private theorem sixPath35x48 : Both (rowsShape (finiteSourceRows 25)) (six 8 8 8 8 2 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x154 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x18
  exact E

private theorem sixNode35x155 : Both (rowsShape [4,3,3,3,2,1,1]) (six 6 5 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixNode35x39 sixAtom3_2_1x2_2_1_1 (by decide) sixMotion35x0
  exact E

private theorem sixNode35x156 : Both (rowsShape [10,7,5,1]) (six 7 6 3 3 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x157 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 4 4 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x49 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x157 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x51 : ([4,3,3,1]++[3,2,2]).Perm [4,3,3,3,2,2,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,2]) [4,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x158 : Both (rowsShape [4,3,3,3,2,2,1]) (six 6 5 2 2 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x39 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion35x51
  exact E

private theorem sixNode35x159 : Both (rowsShape [10,7,5,1]) (six 7 6 3 3 3 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x158 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x160 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 4 4 4 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x50 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x160 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x52 : ([4,3,3]++[3,1]).Perm [4,3,3,3,1] ∨ ConjugateTable ([4,3,3]++[3,1]) [4,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x161 : Both (rowsShape [4,3,3,3,1]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion35x52
  exact E

private theorem sixNode35x162 : Both (rowsShape [4,3,3,3,2,1,1]) (six 6 5 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixNode35x161 sixAtom2_1x1_1_1 (by decide) sixMotion35x26
  exact E

private theorem sixNode35x163 : Both (rowsShape [10,7,5,1]) (six 7 6 4 2 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x164 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 5 3 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x163 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x51 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x164 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x165 : Both (rowsShape [4,3,3,3,2,2,1]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x161 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x27
  exact E

private theorem sixNode35x166 : Both (rowsShape [10,7,5,1]) (six 7 6 4 3 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x165 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x167 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 5 4 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x166 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x52 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x167 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x53 : ([4,3,3,1]++[4,2,2]).Perm [4,4,3,3,2,2,1] ∨ ConjugateTable ([4,3,3,1]++[4,2,2]) [4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x168 : Both (rowsShape [4,4,3,3,2,2,1]) (six 6 5 3 2 2 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x39 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion35x53
  exact E

private theorem sixNode35x169 : Both (rowsShape [10,7,5,2]) (six 7 6 4 3 3 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x168 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x170 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 5 4 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x169 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x53 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x54 : ([3,3,3,1]++[1]).Perm [3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[1]) [3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x171 : Both (rowsShape [3,3,3,1,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion35x54
  exact E

private theorem sixMotion35x55 : ([3,3,3,1,1]++[4,3,1]).Perm [4,3,3,3,3,1,1,1] ∨ ConjugateTable ([3,3,3,1,1]++[4,3,1]) [4,3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x172 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 6 5 3 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x171 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x55
  exact E

private theorem sixNode35x173 : Both (rowsShape [10,7,5,1]) (six 7 6 4 4 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x172 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x174 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 5 5 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x173 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x54 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x175 : Both (rowsShape [4,4,3,3,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x3_2_1_1 (by decide) sixMotion35x29
  exact E

private theorem sixNode35x176 : Both (rowsShape [4,4,3,3,2,2,1]) (six 6 5 3 3 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x175 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x30
  exact E

private theorem sixNode35x177 : Both (rowsShape [10,7,5,2]) (six 7 6 4 4 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x176 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x178 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 5 5 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x177 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x55 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x178 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x179 : Both (rowsShape [4,3,3,3,2]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion35x37
  exact E

private theorem sixNode35x180 : Both (rowsShape [4,3,3,3,2,2,1]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x179 sixAtom2_1x1_1_1 (by decide) sixMotion35x38
  exact E

private theorem sixNode35x181 : Both (rowsShape [10,7,5,1]) (six 7 6 5 2 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x180 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x182 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 6 3 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x56 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 7 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x182 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x56 : ([3,3,1,1]++[3,1]).Perm [3,3,3,1,1,1] ∨ ConjugateTable ([3,3,1,1]++[3,1]) [3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x183 : Both (rowsShape [3,3,3,1,1,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion35x56
  exact E

private theorem sixMotion35x57 : ([3,3,3,1,1,1]++[4,3]).Perm [4,3,3,3,3,1,1,1] ∨ ConjugateTable ([3,3,3,1,1,1]++[4,3]) [4,3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x184 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 6 5 4 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x183 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x57
  exact E

private theorem sixNode35x185 : Both (rowsShape [10,7,5,1]) (six 7 6 5 3 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x184 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x186 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 6 4 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x185 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x57 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 7 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x186 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x187 : Both (rowsShape [4,4,3,3,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x3_2_2 (by decide) sixMotion35x29
  exact E

private theorem sixNode35x188 : Both (rowsShape [4,4,3,3,2,2,1]) (six 6 5 4 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x187 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x30
  exact E

private theorem sixNode35x189 : Both (rowsShape [10,7,5,2]) (six 7 6 5 3 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x188 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x190 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 6 4 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x189 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x58 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 7 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x190 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x58 : ([4,3,1]++[3,1]).Perm [4,3,3,1,1] ∨ ConjugateTable ([4,3,1]++[3,1]) [4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x191 : Both (rowsShape [4,3,3,1,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion35x58
  exact E

private theorem sixMotion35x59 : ([4,3,3,1,1]++[4,3,1]).Perm [4,4,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,3,1,1]++[4,3,1]) [4,4,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x192 : Both (rowsShape [4,4,3,3,3,1,1,1]) (six 6 5 4 3 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,1,1,1]) sixNode35x191 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x59
  exact E

private theorem sixNode35x193 : Both (rowsShape [10,7,5,2]) (six 7 6 5 4 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x192 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x33
  exact E

private theorem sixNode35x194 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 6 5 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x193 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x59 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 7 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x194 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x195 : Both (rowsShape [7,5,3,1,1]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[7,5,3,1,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion35x43
  exact E

private theorem sixNode35x196 : Both (rowsShape [7,5,4,3,3,1,1,1]) (six 7 6 5 5 1 1) := by
  have E := six_join (w:=[7,5,4,3,3,1,1,1]) sixNode35x195 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x44
  exact E

private theorem sixNode35x197 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 6 6 1 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x196 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x45
  exact E

private theorem sixPath35x60 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 7 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x60 : ([4,3,1,1]++[3,1]).Perm [4,3,3,1,1,1] ∨ ConjugateTable ([4,3,1,1]++[3,1]) [4,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x198 : Both (rowsShape [4,3,3,1,1,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion35x60
  exact E

private theorem sixMotion35x61 : ([4,3,3,1,1,1]++[3,3]).Perm [4,3,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,3,1,1,1]++[3,3]) [4,3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x199 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x198 sixAtom3_3x2_2_2 (by decide) sixMotion35x61
  exact E

private theorem sixNode35x200 : Both (rowsShape [10,7,5,1]) (six 7 6 6 2 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x199 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x201 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 7 3 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x61 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 8 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x62 : ([4,3,3]++[4,2]).Perm [4,4,3,3,2] ∨ ConjugateTable ([4,3,3]++[4,2]) [4,4,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x202 : Both (rowsShape [4,4,3,3,2]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion35x62
  exact E

private theorem sixNode35x203 : Both (rowsShape [4,4,3,3,2,2,1]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x202 sixAtom2_1x1_1_1 (by decide) sixMotion35x40
  exact E

private theorem sixNode35x204 : Both (rowsShape [10,7,5,2]) (six 7 6 6 2 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x203 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x205 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 7 3 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x204 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x62 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 8 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x63 : ([4,3,3,1,1,1]++[4,3]).Perm [4,4,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,3,1,1,1]++[4,3]) [4,4,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x206 : Both (rowsShape [4,4,3,3,3,1,1,1]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,1,1,1]) sixNode35x198 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x63
  exact E

private theorem sixNode35x207 : Both (rowsShape [10,7,5,2]) (six 7 6 6 3 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x206 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x33
  exact E

private theorem sixNode35x208 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 7 4 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x207 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x63 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 8 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x208 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x64 : ([5,3,2]++[3,1]).Perm [5,3,3,2,1] ∨ ConjugateTable ([5,3,2]++[3,1]) [5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x209 : Both (rowsShape [5,3,3,2,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[5,3,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion35x64
  exact E

private theorem sixMotion35x65 : ([5,3,3,2,1]++[2,1]).Perm [7,5,3,1,1] ∨ ConjugateTable ([5,3,3,2,1]++[2,1]) [7,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x210 : Both (rowsShape [7,5,3,1,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,3,1,1]) sixNode35x209 sixAtom2_1x1_1_1 (by decide) sixMotion35x65
  exact E

private theorem sixNode35x211 : Both (rowsShape [7,5,4,3,3,1,1,1]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[7,5,4,3,3,1,1,1]) sixNode35x210 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x44
  exact E

private theorem sixNode35x212 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 7 7 5 1 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x211 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x45
  exact E

private theorem sixPath35x64 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 8 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x66 : ([4,3,1,1,1]++[3,3,3]).Perm [8,5,5,1] ∨ ConjugateTable ([4,3,1,1,1]++[3,3,3]) [8,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x213 : Both (rowsShape [8,5,5,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[8,5,5,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion35x66
  exact E

private theorem sixMotion35x67 : ([8,5,5,1]++[3,3,1,1]).Perm [8,5,5,3,3,1,1,1] ∨ ConjugateTable ([8,5,5,1]++[3,3,1,1]) [8,5,5,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x214 : Both (rowsShape [8,5,5,3,3,1,1,1]) (six 7 6 6 6 1 1) := by
  have E := six_join (w:=[8,5,5,3,3,1,1,1]) sixNode35x213 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion35x67
  exact E

private theorem sixMotion35x68 : ([8,5,5,3,3,1,1,1]++[2,2]).Perm [10,7,5,3,3,1,1,1] ∨ ConjugateTable ([8,5,5,3,3,1,1,1]++[2,2]) [10,7,5,3,3,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x215 : Both (rowsShape [10,7,5,3,3,1,1,1]) (six 8 7 7 7 1 1) := by
  have E := six_join (w:=[10,7,5,3,3,1,1,1]) sixNode35x214 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x68
  exact E

private theorem sixMotion35x69 : ([10,7,5,3,3,1,1,1]++[2,2]).Perm (finiteSourceRows 25) ∨ ConjugateTable ([10,7,5,3,3,1,1,1]++[2,2]) (finiteSourceRows 25) :=
  by decide +kernel

private theorem sixPath35x65 : Both (rowsShape (finiteSourceRows 25)) (six 9 8 8 8 1 1) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x215 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x69
  exact E

private theorem sixNode35x216 : Both (rowsShape [4,3,3,3,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion35x52
  exact E

private theorem sixNode35x217 : Both (rowsShape [4,3,3,3,2,1,1]) (six 6 6 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixNode35x216 sixAtom2_1x1_1_1 (by decide) sixMotion35x26
  exact E

private theorem sixNode35x218 : Both (rowsShape [10,7,5,1]) (six 7 7 3 2 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x217 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x219 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 4 3 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x218 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x66 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x219 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x220 : Both (rowsShape [4,3,3,3,2,2,1]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x216 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x27
  exact E

private theorem sixNode35x221 : Both (rowsShape [10,7,5,1]) (six 7 7 3 3 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x220 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x222 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 4 4 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x221 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x67 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x222 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x223 : Both (rowsShape [4,4,3,3,2,2,1]) (six 6 6 2 2 2 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom4_3_2x3_3_1_1_1 (by decide) sixMotion35x14
  exact E

private theorem sixNode35x224 : Both (rowsShape [10,7,5,2]) (six 7 7 3 3 3 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x223 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x225 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 4 4 4 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x224 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x68 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x225 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x70 : ([4,3,3]++[3,2]).Perm [4,3,3,3,2] ∨ ConjugateTable ([4,3,3]++[3,2]) [4,3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x226 : Both (rowsShape [4,3,3,3,2]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion35x70
  exact E

private theorem sixNode35x227 : Both (rowsShape [4,3,3,3,2,2,1]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x226 sixAtom2_1x1_1_1 (by decide) sixMotion35x38
  exact E

private theorem sixNode35x228 : Both (rowsShape [10,7,5,1]) (six 7 7 4 2 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x227 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x229 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 5 3 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x228 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x69 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x229 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x230 : Both (rowsShape [3,3,3,1,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion35x56
  exact E

private theorem sixNode35x231 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 6 6 3 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x230 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x57
  exact E

private theorem sixNode35x232 : Both (rowsShape [10,7,5,1]) (six 7 7 4 3 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x231 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x233 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 5 4 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x232 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x70 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x233 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x234 : Both (rowsShape [4,4,3,3,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x3_3_1 (by decide) sixMotion35x29
  exact E

private theorem sixNode35x235 : Both (rowsShape [4,4,3,3,2,2,1]) (six 6 6 3 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x234 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x30
  exact E

private theorem sixNode35x236 : Both (rowsShape [10,7,5,2]) (six 7 7 4 3 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x235 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x237 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 5 4 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x236 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x71 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x237 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x238 : Both (rowsShape [4,3,3,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion35x58
  exact E

private theorem sixNode35x239 : Both (rowsShape [4,4,3,3,3,1,1,1]) (six 6 6 3 3 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,1,1,1]) sixNode35x238 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x59
  exact E

private theorem sixNode35x240 : Both (rowsShape [10,7,5,2]) (six 7 7 4 4 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x239 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x33
  exact E

private theorem sixNode35x241 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 5 5 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x240 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x72 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x241 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x71 : ([4,3,1]++[3,1,1]).Perm [4,3,3,1,1,1] ∨ ConjugateTable ([4,3,1]++[3,1,1]) [4,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x242 : Both (rowsShape [4,3,3,1,1,1]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1_1x2_2_1 (by decide) sixMotion35x71
  exact E

private theorem sixNode35x243 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 6 6 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x242 sixAtom3_3x2_2_2 (by decide) sixMotion35x61
  exact E

private theorem sixNode35x244 : Both (rowsShape [10,7,5,1]) (six 7 7 5 2 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x243 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x245 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 6 3 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x244 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x73 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x245 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x246 : Both (rowsShape [4,4,3,3,2]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion35x62
  exact E

private theorem sixNode35x247 : Both (rowsShape [4,4,3,3,2,2,1]) (six 6 6 4 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,2,1]) sixNode35x246 sixAtom2_1x1_1_1 (by decide) sixMotion35x40
  exact E

private theorem sixNode35x248 : Both (rowsShape [10,7,5,2]) (six 7 7 5 2 2 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x247 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x11
  exact E

private theorem sixNode35x249 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 6 3 3 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x248 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x74 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 7 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x249 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x250 : Both (rowsShape [4,4,3,3,3,1,1,1]) (six 6 6 4 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,1,1,1]) sixNode35x242 sixAtom4_3x2_2_2_1 (by decide) sixMotion35x63
  exact E

private theorem sixNode35x251 : Both (rowsShape [10,7,5,2]) (six 7 7 5 3 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x250 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x33
  exact E

private theorem sixNode35x252 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 6 4 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x251 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x75 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 7 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x252 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x253 : Both (rowsShape [5,3,3,2,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[5,3,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_2 (by decide) sixMotion35x64
  exact E

private theorem sixNode35x254 : Both (rowsShape [7,5,3,1,1]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[7,5,3,1,1]) sixNode35x253 sixAtom2_1x1_1_1 (by decide) sixMotion35x65
  exact E

private theorem sixNode35x255 : Both (rowsShape [7,5,4,3,3,1,1,1]) (six 7 7 5 4 1 1) := by
  have E := six_join (w:=[7,5,4,3,3,1,1,1]) sixNode35x254 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x44
  exact E

private theorem sixNode35x256 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 6 5 1 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x255 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x45
  exact E

private theorem sixPath35x76 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 7 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x256 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x72 : ([4,3,1]++[3,3,3]).Perm [4,3,3,3,3,1] ∨ ConjugateTable ([4,3,1]++[3,3,3]) [4,3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x257 : Both (rowsShape [4,3,3,3,3,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion35x72
  exact E

private theorem sixMotion35x73 : ([4,3,3,3,3,1]++[2,1]).Perm [4,3,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,3,3,3,1]++[2,1]) [4,3,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x258 : Both (rowsShape [4,3,3,3,3,2,1,1]) (six 6 6 5 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1,1]) sixNode35x257 sixAtom2_1x1_1_1 (by decide) sixMotion35x73
  exact E

private theorem sixMotion35x74 : ([4,3,3,3,3,2,1,1]++[2,1]).Perm [10,7,5,1] ∨ ConjugateTable ([4,3,3,3,3,2,1,1]++[2,1]) [10,7,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x259 : Both (rowsShape [10,7,5,1]) (six 7 7 6 1 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x258 sixAtom2_1x1_1_1 (by decide) sixMotion35x74
  exact E

private theorem sixNode35x260 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 7 2 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x259 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x77 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 8 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x260 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x75 : ([4,3,1]++[4,1,1]).Perm [4,4,3,1,1,1] ∨ ConjugateTable ([4,3,1]++[4,1,1]) [4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x261 : Both (rowsShape [4,4,3,1,1,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,1,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_1_1x2_2_2 (by decide) sixMotion35x75
  exact E

private theorem sixMotion35x76 : ([4,4,3,1,1,1]++[3,3]).Perm [4,4,3,3,3,1,1,1] ∨ ConjugateTable ([4,4,3,1,1,1]++[3,3]) [4,4,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x262 : Both (rowsShape [4,4,3,3,3,1,1,1]) (six 6 6 5 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,1,1,1]) sixNode35x261 sixAtom3_3x2_2_2 (by decide) sixMotion35x76
  exact E

private theorem sixNode35x263 : Both (rowsShape [10,7,5,2]) (six 7 7 6 2 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x262 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x33
  exact E

private theorem sixNode35x264 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 7 3 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x263 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x78 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 8 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x264 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x77 : ([4,3,1]++[2,1]).Perm [5,3,2,1] ∨ ConjugateTable ([4,3,1]++[2,1]) [5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x265 : Both (rowsShape [5,3,2,1]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[5,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion35x77
  exact E

private theorem sixMotion35x78 : ([5,3,2,1]++[3,2,1]).Perm [7,5,3,1,1] ∨ ConjugateTable ([5,3,2,1]++[3,2,1]) [7,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x266 : Both (rowsShape [7,5,3,1,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[7,5,3,1,1]) sixNode35x265 sixAtom3_2_1x2_2_2 (by decide) sixMotion35x78
  exact E

private theorem sixNode35x267 : Both (rowsShape [7,5,4,3,3,1,1,1]) (six 7 7 6 3 1 1) := by
  have E := six_join (w:=[7,5,4,3,3,1,1,1]) sixNode35x266 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion35x44
  exact E

private theorem sixNode35x268 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 7 4 1 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x267 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x45
  exact E

private theorem sixPath35x79 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 8 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x268 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x79 : ([4,3,1,1]++[3,3]).Perm [4,3,3,3,1,1] ∨ ConjugateTable ([4,3,1,1]++[3,3]) [4,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x269 : Both (rowsShape [4,3,3,3,1,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion35x79
  exact E

private theorem sixMotion35x80 : ([4,3,3,3,1,1]++[4,2]).Perm [4,4,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,3,3,1,1]++[4,2]) [4,4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x270 : Both (rowsShape [4,4,3,3,3,2,1,1]) (six 6 6 6 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,3,2,1,1]) sixNode35x269 sixAtom4_2x2_2_2 (by decide) sixMotion35x80
  exact E

private theorem sixMotion35x81 : ([4,4,3,3,3,2,1,1]++[2,1]).Perm [10,7,5,2] ∨ ConjugateTable ([4,4,3,3,3,2,1,1]++[2,1]) [10,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x271 : Both (rowsShape [10,7,5,2]) (six 7 7 7 1 1 1) := by
  have E := six_join (w:=[10,7,5,2]) sixNode35x270 sixAtom2_1x1_1_1 (by decide) sixMotion35x81
  exact E

private theorem sixNode35x272 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 8 2 2 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x271 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x12
  exact E

private theorem sixPath35x80 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 9 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x272 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x82 : ([3,3,2,1]++[5,3,1]).Perm [7,5,4,1,1] ∨ ConjugateTable ([3,3,2,1]++[5,3,1]) [7,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode35x273 : Both (rowsShape [7,5,4,1,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,5,4,1,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom5_3_1x3_3_3 (by decide) sixMotion35x82
  exact E

private theorem sixMotion35x83 : ([7,5,4,1,1]++[3,3,1]).Perm [7,5,4,3,3,1,1,1] ∨ ConjugateTable ([7,5,4,1,1]++[3,3,1]) [7,5,4,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x274 : Both (rowsShape [7,5,4,3,3,1,1,1]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[7,5,4,3,3,1,1,1]) sixNode35x273 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion35x83
  exact E

private theorem sixNode35x275 : Both (rowsShape [10,7,5,3,2,1,1]) (six 8 8 8 3 1 1) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x274 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x45
  exact E

private theorem sixPath35x81 : Both (rowsShape (finiteSourceRows 25)) (six 9 9 9 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x275 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x84 : ([4,3,2]++[3,1]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,2]++[3,1]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x276 : Both (rowsShape [4,3,3,2,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion35x84
  exact E

private theorem sixMotion35x85 : ([4,3,3,2,1]++[3,1]).Perm [4,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,3,2,1]++[3,1]) [4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x277 : Both (rowsShape [4,3,3,3,2,1,1]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1,1]) sixNode35x276 sixAtom3_1x2_2 (by decide) sixMotion35x85
  exact E

private theorem sixNode35x278 : Both (rowsShape [10,7,5,1]) (six 8 7 2 2 2 2) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x277 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x1
  exact E

private theorem sixNode35x279 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 8 3 3 3 3) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x278 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x82 : Both (rowsShape (finiteSourceRows 25)) (six 10 9 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x279 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x280 : Both (rowsShape [4,3,3,3,2]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion35x70
  exact E

private theorem sixNode35x281 : Both (rowsShape [4,3,3,3,2,2,1]) (six 7 6 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x280 sixAtom2_1x1_1_1 (by decide) sixMotion35x38
  exact E

private theorem sixNode35x282 : Both (rowsShape [10,7,5,1]) (six 8 7 3 2 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x281 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x283 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 8 4 3 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x282 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x83 : Both (rowsShape (finiteSourceRows 25)) (six 10 9 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x283 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x86 : ([4,3,3]++[3,1,1]).Perm [4,3,3,3,1,1] ∨ ConjugateTable ([4,3,3]++[3,1,1]) [4,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x284 : Both (rowsShape [4,3,3,3,1,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,1,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion35x86
  exact E

private theorem sixMotion35x87 : ([4,3,3,3,1,1]++[3,1]).Perm [4,3,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,3,3,1,1]++[3,1]) [4,3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x285 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 7 6 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x284 sixAtom3_1x2_2 (by decide) sixMotion35x87
  exact E

private theorem sixNode35x286 : Both (rowsShape [10,7,5,1]) (six 8 7 3 3 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x285 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x287 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 8 4 4 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x286 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x84 : Both (rowsShape (finiteSourceRows 25)) (six 10 9 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x287 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x288 : Both (rowsShape [4,3,3,1,1,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1,1]) sixAtom4_3_1_1x3_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion35x60
  exact E

private theorem sixNode35x289 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 7 6 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x288 sixAtom3_3x2_2_2 (by decide) sixMotion35x61
  exact E

private theorem sixNode35x290 : Both (rowsShape [10,7,5,1]) (six 8 7 4 2 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x289 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x291 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 8 5 3 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x290 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x85 : Both (rowsShape (finiteSourceRows 25)) (six 10 9 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x291 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x88 : ([4,3,3,1]++[3,3]).Perm [4,3,3,3,3,1] ∨ ConjugateTable ([4,3,3,1]++[3,3]) [4,3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x292 : Both (rowsShape [4,3,3,3,3,1]) (six 6 5 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1]) sixNode35x39 sixAtom3_3x2_2_2 (by decide) sixMotion35x88
  exact E

private theorem sixNode35x293 : Both (rowsShape [4,3,3,3,3,2,1,1]) (six 7 6 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1,1]) sixNode35x292 sixAtom2_1x1_1_1 (by decide) sixMotion35x73
  exact E

private theorem sixNode35x294 : Both (rowsShape [10,7,5,1]) (six 8 7 5 1 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x293 sixAtom2_1x1_1_1 (by decide) sixMotion35x74
  exact E

private theorem sixNode35x295 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 8 6 2 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x294 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x86 : Both (rowsShape (finiteSourceRows 25)) (six 10 9 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x295 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x89 : ([4,3,3]++[2,2]).Perm [4,3,3,2,2] ∨ ConjugateTable ([4,3,3]++[2,2]) [4,3,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x296 : Both (rowsShape [4,3,3,2,2]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion35x89
  exact E

private theorem sixMotion35x90 : ([4,3,3,2,2]++[3,1]).Perm [4,3,3,3,2,2,1] ∨ ConjugateTable ([4,3,3,2,2]++[3,1]) [4,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x297 : Both (rowsShape [4,3,3,3,2,2,1]) (six 7 7 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,2,1]) sixNode35x296 sixAtom3_1x2_2 (by decide) sixMotion35x90
  exact E

private theorem sixNode35x298 : Both (rowsShape [10,7,5,1]) (six 8 8 2 2 2 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x297 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion35x7
  exact E

private theorem sixNode35x299 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 9 3 3 3 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x298 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x87 : Both (rowsShape (finiteSourceRows 25)) (six 10 10 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x299 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x91 : ([4,3,3,3,1]++[3,1,1]).Perm [4,3,3,3,3,1,1,1] ∨ ConjugateTable ([4,3,3,3,1]++[3,1,1]) [4,3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x300 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 7 7 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x216 sixAtom3_1_1x2_2_1 (by decide) sixMotion35x91
  exact E

private theorem sixNode35x301 : Both (rowsShape [10,7,5,1]) (six 8 8 3 2 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x300 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x302 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 9 4 3 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x301 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x88 : Both (rowsShape (finiteSourceRows 25)) (six 10 10 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x92 : ([4,3,3]++[3,3,1]).Perm [4,3,3,3,3,1] ∨ ConjugateTable ([4,3,3]++[3,3,1]) [4,3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x303 : Both (rowsShape [4,3,3,3,3,1]) (six 6 6 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3_1x3_3_1 (by decide) sixMotion35x92
  exact E

private theorem sixNode35x304 : Both (rowsShape [4,3,3,3,3,2,1,1]) (six 7 7 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1,1]) sixNode35x303 sixAtom2_1x1_1_1 (by decide) sixMotion35x73
  exact E

private theorem sixNode35x305 : Both (rowsShape [10,7,5,1]) (six 8 8 4 1 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x304 sixAtom2_1x1_1_1 (by decide) sixMotion35x74
  exact E

private theorem sixNode35x306 : Both (rowsShape [10,7,5,3,2,1,1]) (six 9 9 5 2 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x305 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x89 : Both (rowsShape (finiteSourceRows 25)) (six 10 10 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x306 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x93 : ([4,3,3,1]++[3,1]).Perm [4,3,3,3,1,1] ∨ ConjugateTable ([4,3,3,1]++[3,1]) [4,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x307 : Both (rowsShape [4,3,3,3,1,1]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,1,1]) sixNode35x39 sixAtom3_1x2_2 (by decide) sixMotion35x93
  exact E

private theorem sixNode35x308 : Both (rowsShape [4,3,3,3,3,1,1,1]) (six 8 7 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1,1,1]) sixNode35x307 sixAtom3_1x2_2 (by decide) sixMotion35x87
  exact E

private theorem sixNode35x309 : Both (rowsShape [10,7,5,1]) (six 9 8 2 2 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x308 sixAtom2_2x1_1_1_1 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x310 : Both (rowsShape [10,7,5,3,2,1,1]) (six 10 9 3 3 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x309 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x90 : Both (rowsShape (finiteSourceRows 25)) (six 11 10 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x310 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x311 : Both (rowsShape [4,3,3,3,3,1]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3_1x4_3 (by decide) sixMotion35x92
  exact E

private theorem sixNode35x312 : Both (rowsShape [4,3,3,3,3,2,1,1]) (six 8 7 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1,1]) sixNode35x311 sixAtom2_1x1_1_1 (by decide) sixMotion35x73
  exact E

private theorem sixNode35x313 : Both (rowsShape [10,7,5,1]) (six 9 8 3 1 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x312 sixAtom2_1x1_1_1 (by decide) sixMotion35x74
  exact E

private theorem sixNode35x314 : Both (rowsShape [10,7,5,3,2,1,1]) (six 10 9 4 2 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x313 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x91 : Both (rowsShape (finiteSourceRows 25)) (six 11 10 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x314 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixMotion35x94 : ([4,3,3]++[3,2,1]).Perm [4,3,3,3,2,1] ∨ ConjugateTable ([4,3,3]++[3,2,1]) [4,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x315 : Both (rowsShape [4,3,3,3,2,1]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x3_3 (by decide) sixMotion35x94
  exact E

private theorem sixMotion35x95 : ([4,3,3,3,2,1]++[3,1]).Perm [4,3,3,3,3,2,1,1] ∨ ConjugateTable ([4,3,3,3,2,1]++[3,1]) [4,3,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode35x316 : Both (rowsShape [4,3,3,3,3,2,1,1]) (six 8 8 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1,1]) sixNode35x315 sixAtom3_1x2_2 (by decide) sixMotion35x95
  exact E

private theorem sixNode35x317 : Both (rowsShape [10,7,5,1]) (six 9 9 2 1 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x316 sixAtom2_1x1_1_1 (by decide) sixMotion35x74
  exact E

private theorem sixNode35x318 : Both (rowsShape [10,7,5,3,2,1,1]) (six 10 10 3 2 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x317 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x92 : Both (rowsShape (finiteSourceRows 25)) (six 11 11 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x318 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

private theorem sixNode35x319 : Both (rowsShape [10,7,5,1]) (six 10 9 1 1 1 1) := by
  have E := six_join (w:=[10,7,5,1]) sixNode35x308 sixAtom2_2x2_2 (by decide) sixMotion35x23
  exact E

private theorem sixNode35x320 : Both (rowsShape [10,7,5,3,2,1,1]) (six 11 10 2 2 2 2) := by
  have E := six_join (w:=[10,7,5,3,2,1,1]) sixNode35x319 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x2
  exact E

private theorem sixPath35x93 : Both (rowsShape (finiteSourceRows 25)) (six 12 11 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 25)) sixNode35x320 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion35x3
  exact E

theorem sixEx35_valid : ∀ x ∈ sixEx35, SixLabel.valid 25 x := by
  simp only [sixEx35,List.forall_mem_cons]
  exact ⟨sixPath35x0,
    sixPath35x1,
    sixPath35x2,
    sixPath35x3,
    sixPath35x4,
    sixPath35x5,
    sixPath35x6,
    sixPath35x7,
    sixPath35x8,
    sixPath35x9,
    sixPath35x10,
    sixPath35x11,
    sixPath35x12,
    sixPath35x13,
    sixPath35x14,
    sixPath35x15,
    sixPath35x16,
    sixPath35x17,
    sixPath35x18,
    sixPath35x19,
    sixPath35x20,
    sixPath35x21,
    sixPath35x22,
    sixPath35x23,
    sixPath35x24,
    sixPath35x25,
    sixPath35x26,
    sixPath35x27,
    sixPath35x28,
    sixPath35x29,
    sixPath35x30,
    sixPath35x31,
    sixPath35x32,
    sixPath35x33,
    sixPath35x34,
    sixPath35x35,
    sixPath35x36,
    sixPath35x37,
    sixPath35x38,
    sixPath35x39,
    sixPath35x40,
    sixPath35x41,
    sixPath35x42,
    sixPath35x43,
    sixPath35x44,
    sixPath35x45,
    sixPath35x46,
    sixPath35x47,
    sixPath35x48,
    sixPath35x49,
    sixPath35x50,
    sixPath35x51,
    sixPath35x52,
    sixPath35x53,
    sixPath35x54,
    sixPath35x55,
    sixPath35x56,
    sixPath35x57,
    sixPath35x58,
    sixPath35x59,
    sixPath35x60,
    sixPath35x61,
    sixPath35x62,
    sixPath35x63,
    sixPath35x64,
    sixPath35x65,
    sixPath35x66,
    sixPath35x67,
    sixPath35x68,
    sixPath35x69,
    sixPath35x70,
    sixPath35x71,
    sixPath35x72,
    sixPath35x73,
    sixPath35x74,
    sixPath35x75,
    sixPath35x76,
    sixPath35x77,
    sixPath35x78,
    sixPath35x79,
    sixPath35x80,
    sixPath35x81,
    sixPath35x82,
    sixPath35x83,
    sixPath35x84,
    sixPath35x85,
    sixPath35x86,
    sixPath35x87,
    sixPath35x88,
    sixPath35x89,
    sixPath35x90,
    sixPath35x91,
    sixPath35x92,
    sixPath35x93,by simp⟩

#print axioms sixEx35_valid
end
end KiwiLean.S0047.FiniteCore
