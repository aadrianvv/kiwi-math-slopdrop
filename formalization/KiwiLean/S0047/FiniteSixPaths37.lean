import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion37
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 37. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion37x0 : ([4,3,2,2,1]++[1]).Perm [6,4,2,1] ∨ ConjugateTable ([4,3,2,2,1]++[1]) [6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x0 : Both (rowsShape [6,4,2,1]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[6,4,2,1]) sixAtom4_3_2_2_1x2_2_2_2_2_2 sixAtom1x1 (by decide) sixMotion37x0
  exact E

private theorem sixMotion37x1 : ([6,4,2,1]++[3,2,1]).Perm [7,5,3,2,1,1] ∨ ConjugateTable ([6,4,2,1]++[3,2,1]) [7,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x1 : Both (rowsShape [7,5,3,2,1,1]) (six 4 3 3 3 3 3) := by
  have E := six_join (w:=[7,5,3,2,1,1]) sixNode37x0 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x1
  exact E

private theorem sixMotion37x2 : ([7,5,3,2,1,1]++[5,3,3,1]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([7,5,3,2,1,1]++[5,3,3,1]) [10,7,6,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x2 : Both (rowsShape [10,7,6,3,3,1,1]) (six 6 5 5 5 5 5) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x1 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion37x2
  exact E

private theorem sixMotion37x3 : ([10,7,6,3,3,1,1]++[3,2,1]).Perm (finiteSourceRows 27) ∨ ConjugateTable ([10,7,6,3,3,1,1]++[3,2,1]) (finiteSourceRows 27) :=
  by decide +kernel

private theorem sixPath37x0 : Both (rowsShape (finiteSourceRows 27)) (six 7 6 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x4 : ([3,2,2,1]++[3,2,1]).Perm [3,3,2,2,2,1,1] ∨ ConjugateTable ([3,2,2,1]++[3,2,1]) [3,3,2,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x3 : Both (rowsShape [3,3,2,2,2,1,1]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[3,3,2,2,2,1,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x4
  exact E

private theorem sixMotion37x5 : ([3,3,2,2,2,1,1]++[3,2,1]).Perm [10,7,3] ∨ ConjugateTable ([3,3,2,2,2,1,1]++[3,2,1]) [10,7,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x4 : Both (rowsShape [10,7,3]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[10,7,3]) sixNode37x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x5
  exact E

private theorem sixMotion37x6 : ([10,7,3]++[6,3,1,1]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([10,7,3]++[6,3,1,1]) [10,7,6,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x5 : Both (rowsShape [10,7,6,3,3,1,1]) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x4 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion37x6
  exact E

private theorem sixPath37x1 : Both (rowsShape (finiteSourceRows 27)) (six 7 7 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x7 : ([3,3,2,1]++[3,2,1]).Perm [7,5,3] ∨ ConjugateTable ([3,3,2,1]++[3,2,1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x6 : Both (rowsShape [7,5,3]) (six 3 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x7
  exact E

private theorem sixMotion37x8 : ([7,5,3]++[5,3,1,1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,3]++[5,3,1,1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x7 : Both (rowsShape [7,5,5,3,3,1,1]) (six 5 5 5 4 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x6 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixMotion37x9 : ([7,5,5,3,3,1,1]++[3,2,1]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([7,5,5,3,3,1,1]++[3,2,1]) [10,7,6,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x8 : Both (rowsShape [10,7,6,3,3,1,1]) (six 6 6 6 5 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x2 : Both (rowsShape (finiteSourceRows 27)) (six 7 7 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x9 : Both (rowsShape [7,5,5,3,3,1,1]) (six 5 5 5 4 4 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x6 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x10 : Both (rowsShape [10,7,6,3,3,1,1]) (six 6 6 6 5 5 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x3 : Both (rowsShape (finiteSourceRows 27)) (six 7 7 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x10 : ([4,3,2,1]++[3,2,1]).Perm [7,5,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2,1]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x11 : Both (rowsShape [7,5,3,1]) (six 3 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x10
  exact E

private theorem sixMotion37x11 : ([7,5,3,1]++[5,3,1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,3,1]++[5,3,1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x12 : Both (rowsShape [7,5,5,3,3,1,1]) (six 5 5 5 5 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x11 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x13 : Both (rowsShape [10,7,6,3,3,1,1]) (six 6 6 6 6 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x4 : Both (rowsShape (finiteSourceRows 27)) (six 7 7 7 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x12 : ([7,5,3,1]++[5,3,2]).Perm [7,5,5,3,3,2,1] ∨ ConjugateTable ([7,5,3,1]++[5,3,2]) [7,5,5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x14 : Both (rowsShape [7,5,5,3,3,2,1]) (six 5 5 5 5 4 2) := by
  have E := six_join (w:=[7,5,5,3,3,2,1]) sixNode37x11 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion37x12
  exact E

private theorem sixMotion37x13 : ([7,5,5,3,3,2,1]++[3,1,1]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([7,5,5,3,3,2,1]++[3,1,1]) [10,7,6,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x15 : Both (rowsShape [10,7,6,3,3,1,1]) (six 6 6 6 6 5 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x14 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x13
  exact E

private theorem sixPath37x5 : Both (rowsShape (finiteSourceRows 27)) (six 7 7 7 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x14 : ([4,3,3,1]++[4,4,2]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,3,3,1]++[4,4,2]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x16 : Both (rowsShape [4,4,4,3,3,2,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion37x14
  exact E

private theorem sixMotion37x15 : ([4,4,4,3,3,2,1]++[3,1,1]).Perm [10,7,6,3] ∨ ConjugateTable ([4,4,4,3,3,2,1]++[3,1,1]) [10,7,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x17 : Both (rowsShape [10,7,6,3]) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x16 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixMotion37x16 : ([10,7,6,3]++[3,1,1]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([10,7,6,3]++[3,1,1]) [10,7,6,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x18 : Both (rowsShape [10,7,6,3,3,1,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x17 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x6 : Both (rowsShape (finiteSourceRows 27)) (six 7 7 7 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x17 : ([4,3,3,1]++[3,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x19 : Both (rowsShape [7,5,5,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion37x17
  exact E

private theorem sixMotion37x18 : ([7,5,5,1]++[3,3,1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,5,1]++[3,3,1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x20 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 4 4 4 4 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x19 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion37x18
  exact E

private theorem sixNode37x21 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 5 5 5 5 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x7 : Both (rowsShape (finiteSourceRows 27)) (six 8 6 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x22 : Both (rowsShape [7,5,3]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x7
  exact E

private theorem sixNode37x23 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x22 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x24 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 5 5 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x8 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x25 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x22 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x26 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 5 5 5 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x9 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x27 : Both (rowsShape [7,5,3,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x10
  exact E

private theorem sixNode37x28 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 5 5 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x27 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x29 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 6 4 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x10 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x19 : ([4,3,3]++[4,4,1,1]).Perm [7,5,5,3] ∨ ConjugateTable ([4,3,3]++[4,4,1,1]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x30 : Both (rowsShape [7,5,5,3]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion37x19
  exact E

private theorem sixMotion37x20 : ([7,5,5,3]++[3,1,1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,5,3]++[3,1,1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x31 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 5 5 4 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x30 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x32 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 6 5 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x11 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 7 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x33 : Both (rowsShape [7,5,5,3]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x34 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 5 5 4 4 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x33 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x35 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 6 5 5 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x12 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x21 : ([3,3,2,1,1]++[3,2]).Perm [7,5,3] ∨ ConjugateTable ([3,3,2,1,1]++[3,2]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x36 : Both (rowsShape [7,5,3]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion37x21
  exact E

private theorem sixNode37x37 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x36 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x38 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 6 6 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x13 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x39 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 5 5 5 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x36 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x40 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 6 6 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x14 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 7 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x22 : ([4,3,2,1]++[4,1,1]).Perm [4,4,3,2,1,1,1] ∨ ConjugateTable ([4,3,2,1]++[4,1,1]) [4,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x41 : Both (rowsShape [4,4,3,2,1,1,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[4,4,3,2,1,1,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion37x22
  exact E

private theorem sixMotion37x23 : ([4,4,3,2,1,1,1]++[4,3,3]).Perm [10,7,6,3] ∨ ConjugateTable ([4,4,3,2,1,1,1]++[4,3,3]) [10,7,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x42 : Both (rowsShape [10,7,6,3]) (six 6 5 5 5 4 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x41 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion37x23
  exact E

private theorem sixNode37x43 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 6 6 6 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x42 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x15 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 7 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x24 : ([4,3,2,2]++[3,2,1]).Perm [7,6,3,1] ∨ ConjugateTable ([4,3,2,2]++[3,2,1]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x44 : Both (rowsShape [7,6,3,1]) (six 4 3 3 3 3 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_3_2_2x2_2_2_2_2_1 sixAtom3_2_1x2_1_1_1_1 (by decide) sixMotion37x24
  exact E

private theorem sixMotion37x25 : ([7,6,3,1]++[5,3,2]).Perm [7,6,5,3,3,2,1] ∨ ConjugateTable ([7,6,3,1]++[5,3,2]) [7,6,5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x45 : Both (rowsShape [7,6,5,3,3,2,1]) (six 6 5 5 5 5 1) := by
  have E := six_join (w:=[7,6,5,3,3,2,1]) sixNode37x44 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion37x25
  exact E

private theorem sixMotion37x26 : ([7,6,5,3,3,2,1]++[3,1,1]).Perm [10,7,6,3,3,2,1] ∨ ConjugateTable ([7,6,5,3,3,2,1]++[3,1,1]) [10,7,6,3,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x46 : Both (rowsShape [10,7,6,3,3,2,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[10,7,6,3,3,2,1]) sixNode37x45 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x26
  exact E

private theorem sixMotion37x27 : ([10,7,6,3,3,2,1]++[3,1,1]).Perm (finiteSourceRows 27) ∨ ConjugateTable ([10,7,6,3,3,2,1]++[3,1,1]) (finiteSourceRows 27) :=
  by decide +kernel

private theorem sixPath37x16 : Both (rowsShape (finiteSourceRows 27)) (six 8 7 7 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x46 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x27
  exact E

private theorem sixNode37x47 : Both (rowsShape [7,5,3,1]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x10
  exact E

private theorem sixNode37x48 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x47 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x49 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 5 4 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x17 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x50 : Both (rowsShape [7,5,5,3]) (six 5 5 3 3 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x51 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 4 4 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x50 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x52 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 5 5 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x18 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x53 : Both (rowsShape [7,5,5,3]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x54 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x55 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 5 5 5 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x19 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x28 : ([4,2,1,1]++[3,3,2]).Perm [7,5,3,1] ∨ ConjugateTable ([4,2,1,1]++[3,3,2]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x56 : Both (rowsShape [7,5,3,1]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion37x28
  exact E

private theorem sixNode37x57 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 5 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x56 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x58 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 6 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x57 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x20 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x29 : ([3,2,2,1]++[3,3,1]).Perm [7,5,3] ∨ ConjugateTable ([3,2,2,1]++[3,3,1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x59 : Both (rowsShape [7,5,3]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x29
  exact E

private theorem sixNode37x60 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 5 4 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x59 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x61 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 6 5 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x21 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x62 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 5 4 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x59 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x63 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 6 5 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x22 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 7 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x30 : ([4,3,1]++[3,3,2]).Perm [4,3,3,3,2,1] ∨ ConjugateTable ([4,3,1]++[3,3,2]) [4,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x64 : Both (rowsShape [4,3,3,3,2,1]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion37x30
  exact E

private theorem sixMotion37x31 : ([4,3,3,3,2,1]++[4,4,1,1]).Perm [10,7,6,3] ∨ ConjugateTable ([4,3,3,3,2,1]++[4,4,1,1]) [10,7,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x65 : Both (rowsShape [10,7,6,3]) (six 6 6 5 4 4 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x64 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x66 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 6 5 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x65 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x23 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x67 : Both (rowsShape [7,5,3,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x28
  exact E

private theorem sixNode37x68 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 5 5 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x67 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x69 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 6 6 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x24 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 7 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x69 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x70 : Both (rowsShape [4,3,3,3,2,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x30
  exact E

private theorem sixNode37x71 : Both (rowsShape [10,7,6,3]) (six 6 6 5 5 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x70 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x72 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 6 6 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x71 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x25 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 7 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x32 : ([3,2,2,1]++[4,3,2]).Perm [7,6,3,1] ∨ ConjugateTable ([3,2,2,1]++[4,3,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x73 : Both (rowsShape [7,6,3,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion37x32
  exact E

private theorem sixNode37x74 : Both (rowsShape [7,6,5,3,3,2,1]) (six 6 6 5 5 4 1) := by
  have E := six_join (w:=[7,6,5,3,3,2,1]) sixNode37x73 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion37x25
  exact E

private theorem sixNode37x75 : Both (rowsShape [10,7,6,3,3,2,1]) (six 7 7 6 6 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,2,1]) sixNode37x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x26
  exact E

private theorem sixPath37x26 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 7 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x75 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x27
  exact E

private theorem sixNode37x76 : Both (rowsShape [7,5,3]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion37x7
  exact E

private theorem sixNode37x77 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 6 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x76 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x78 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 7 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x77 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x27 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x79 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x76 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x80 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 7 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x28 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x33 : ([3,3,2,1]++[4,2,1]).Perm [7,5,3,1] ∨ ConjugateTable ([3,3,2,1]++[4,2,1]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x81 : Both (rowsShape [7,5,3,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_2_1x2_2_2_1 (by decide) sixMotion37x33
  exact E

private theorem sixNode37x82 : Both (rowsShape [7,5,5,3,3,1,1]) (six 6 6 6 4 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x81 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x83 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 7 5 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x29 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x34 : ([3,3,2,1]++[4,3]).Perm [4,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[4,3]) [4,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x84 : Both (rowsShape [4,3,3,3,2,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x34
  exact E

private theorem sixNode37x85 : Both (rowsShape [10,7,6,3]) (six 6 6 6 4 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x84 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x86 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 7 5 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x85 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x30 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x35 : ([4,2,2,1]++[3,3,2]).Perm [7,6,3,1] ∨ ConjugateTable ([4,2,2,1]++[3,3,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x87 : Both (rowsShape [7,6,3,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion37x35
  exact E

private theorem sixNode37x88 : Both (rowsShape [7,6,5,3,3,2,1]) (six 6 6 6 4 4 1) := by
  have E := six_join (w:=[7,6,5,3,3,2,1]) sixNode37x87 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion37x25
  exact E

private theorem sixNode37x89 : Both (rowsShape [10,7,6,3,3,2,1]) (six 7 7 7 5 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,2,1]) sixNode37x88 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x26
  exact E

private theorem sixPath37x31 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x89 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x27
  exact E

private theorem sixMotion37x36 : ([4,3,2]++[2,2]).Perm [5,5,2,1] ∨ ConjugateTable ([4,3,2]++[2,2]) [5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x90 : Both (rowsShape [5,5,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion37x36
  exact E

private theorem sixMotion37x37 : ([5,5,2,1]++[5,2,1]).Perm [7,5,3,3,3] ∨ ConjugateTable ([5,5,2,1]++[5,2,1]) [7,5,3,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x91 : Both (rowsShape [7,5,3,3,3]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[7,5,3,3,3]) sixNode37x90 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion37x37
  exact E

private theorem sixMotion37x38 : ([7,5,3,3,3]++[5,2,1,1,1]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([7,5,3,3,3]++[5,2,1,1,1]) [10,7,6,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x92 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 7 6 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x91 ⟨true,sixAtom5_2_1_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x38
  exact E

private theorem sixPath37x32 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x39 : ([4,3,1,1]++[4,4]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1,1]++[4,4]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x93 : Both (rowsShape [4,4,4,3,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x39
  exact E

private theorem sixMotion37x40 : ([4,4,4,3,1,1]++[3,3,2,1]).Perm [10,7,6,3] ∨ ConjugateTable ([4,4,4,3,1,1]++[3,3,2,1]) [10,7,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x94 : Both (rowsShape [10,7,6,3]) (six 6 6 6 5 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x93 sixAtom3_3_2_1x2_2_2_2_1 (by decide) sixMotion37x40
  exact E

private theorem sixNode37x95 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 7 6 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x94 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x33 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x96 : Both (rowsShape [7,6,3,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x35
  exact E

private theorem sixNode37x97 : Both (rowsShape [7,6,5,3,3,2,1]) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=[7,6,5,3,3,2,1]) sixNode37x96 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion37x25
  exact E

private theorem sixNode37x98 : Both (rowsShape [10,7,6,3,3,2,1]) (six 7 7 7 6 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,2,1]) sixNode37x97 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x26
  exact E

private theorem sixPath37x34 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x98 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x27
  exact E

private theorem sixMotion37x41 : ([4,3,1,1,1]++[4,4]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,3,1,1,1]++[4,4]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x99 : Both (rowsShape [4,4,4,3,1,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x41
  exact E

private theorem sixMotion37x42 : ([4,4,4,3,1,1,1]++[3,3,2]).Perm [10,7,6,3] ∨ ConjugateTable ([4,4,4,3,1,1,1]++[3,3,2]) [10,7,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x100 : Both (rowsShape [10,7,6,3]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x99 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x101 : Both (rowsShape [10,7,6,3,3,1,1]) (six 7 7 7 7 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x100 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x35 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 8 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x101 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x43 : ([4,3,2,1]++[4,2,2]).Perm [7,6,3,2] ∨ ConjugateTable ([4,3,2,1]++[4,2,2]) [7,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x102 : Both (rowsShape [7,6,3,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,6,3,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_2_2x2_2_2_2 (by decide) sixMotion37x43
  exact E

private theorem sixMotion37x44 : ([7,6,3,2]++[5,3,1]).Perm [7,6,5,3,3,2,1] ∨ ConjugateTable ([7,6,3,2]++[5,3,1]) [7,6,5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x103 : Both (rowsShape [7,6,5,3,3,2,1]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[7,6,5,3,3,2,1]) sixNode37x102 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion37x44
  exact E

private theorem sixNode37x104 : Both (rowsShape [10,7,6,3,3,2,1]) (six 7 7 7 7 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,2,1]) sixNode37x103 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x26
  exact E

private theorem sixPath37x36 : Both (rowsShape (finiteSourceRows 27)) (six 8 8 8 8 4 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x104 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x27
  exact E

private theorem sixNode37x105 : Both (rowsShape [7,5,3]) (six 5 2 2 2 2 2) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x7
  exact E

private theorem sixNode37x106 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 4 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x105 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x107 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 5 5 5 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x37 : Both (rowsShape (finiteSourceRows 27)) (six 9 6 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x108 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 4 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x105 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x109 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 5 5 5 5 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x38 : Both (rowsShape (finiteSourceRows 27)) (six 9 6 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x110 : Both (rowsShape [7,5,3,1]) (six 5 3 2 2 2 2) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_3_2_1x4_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x10
  exact E

private theorem sixNode37x111 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 5 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x110 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x112 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 5 4 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x39 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x113 : Both (rowsShape [7,5,5,3]) (six 6 4 3 3 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x114 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 5 4 4 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x113 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x115 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 5 5 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x114 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x40 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x116 : Both (rowsShape [7,5,5,3]) (six 6 4 3 3 3 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x117 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 5 4 4 4 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x116 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x118 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 5 5 5 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x117 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x41 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x118 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x45 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x119 : Both (rowsShape [4,3,3,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion37x45
  exact E

private theorem sixMotion37x46 : ([4,3,3,1]++[4,4,1]).Perm [7,5,5,3] ∨ ConjugateTable ([4,3,3,1]++[4,4,1]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x120 : Both (rowsShape [7,5,5,3]) (six 6 4 4 2 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x119 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x121 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 5 5 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x120 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x122 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 6 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x121 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x42 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x47 : ([3,3,3,1]++[1]).Perm [3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[1]) [3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x123 : Both (rowsShape [3,3,3,1,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion37x47
  exact E

private theorem sixMotion37x48 : ([3,3,3,1,1]++[2,2]).Perm [7,5,3] ∨ ConjugateTable ([3,3,3,1,1]++[2,2]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x124 : Both (rowsShape [7,5,3]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x123 sixAtom2_2x1_1_1_1 (by decide) sixMotion37x48
  exact E

private theorem sixNode37x125 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 5 5 4 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x124 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x126 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 6 5 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x125 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x43 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x126 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x127 : Both (rowsShape [7,5,5,3]) (six 6 4 4 3 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x119 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x128 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 5 5 4 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x127 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x129 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 6 5 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x128 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x44 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 7 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x129 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x130 : Both (rowsShape [4,4,4,3,3,2,1]) (six 6 4 4 3 3 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x119 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion37x14
  exact E

private theorem sixNode37x131 : Both (rowsShape [10,7,6,3]) (six 7 5 5 4 4 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x130 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x132 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 6 5 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x131 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x45 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x132 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x133 : Both (rowsShape [7,5,3,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_2_1_1x3_1_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x28
  exact E

private theorem sixNode37x134 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 5 5 5 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x133 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x135 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 6 6 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x134 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x46 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 7 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x49 : ([4,3,2,1]++[3,3]).Perm [4,3,3,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[3,3]) [4,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x136 : Both (rowsShape [4,3,3,3,2,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion37x49
  exact E

private theorem sixNode37x137 : Both (rowsShape [10,7,6,3]) (six 7 5 5 5 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x136 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x138 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 6 6 6 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x137 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x47 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 7 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x138 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x50 : ([4,3,2,1]++[3,2,2]).Perm [7,6,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2,2]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x139 : Both (rowsShape [7,6,3,1]) (six 5 3 3 3 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2_2x3_1_1_1_1 (by decide) sixMotion37x50
  exact E

private theorem sixNode37x140 : Both (rowsShape [7,6,5,3,3,2,1]) (six 7 5 5 5 4 1) := by
  have E := six_join (w:=[7,6,5,3,3,2,1]) sixNode37x139 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion37x25
  exact E

private theorem sixNode37x141 : Both (rowsShape [10,7,6,3,3,2,1]) (six 8 6 6 6 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,2,1]) sixNode37x140 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x26
  exact E

private theorem sixPath37x48 : Both (rowsShape (finiteSourceRows 27)) (six 9 7 7 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x141 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x27
  exact E

private theorem sixMotion37x51 : ([3,3,3,1]++[3,3,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x142 : Both (rowsShape [7,5,5]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion37x51
  exact E

private theorem sixMotion37x52 : ([7,5,5]++[3,3,1,1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,5]++[3,3,1,1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x143 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x142 ⟨true,sixAtom3_3_1_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion37x52
  exact E

private theorem sixNode37x144 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 4 4 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x49 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x144 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x145 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion37x45
  exact E

private theorem sixNode37x146 : Both (rowsShape [7,5,5,3]) (six 6 5 3 2 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x145 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x147 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 4 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x146 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x148 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 5 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x50 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x149 : Both (rowsShape [3,3,3,1,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion37x47
  exact E

private theorem sixNode37x150 : Both (rowsShape [7,5,3]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x149 sixAtom2_2x1_1_1_1 (by decide) sixMotion37x48
  exact E

private theorem sixNode37x151 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 4 4 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x150 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x152 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 5 5 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x51 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x153 : Both (rowsShape [7,5,5,3]) (six 6 5 3 3 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x145 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x154 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 4 4 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x153 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x155 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 5 5 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x154 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x52 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x156 : Both (rowsShape [4,4,4,3,3,2,1]) (six 6 5 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x145 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion37x14
  exact E

private theorem sixNode37x157 : Both (rowsShape [10,7,6,3]) (six 7 6 4 4 4 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x156 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x158 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 5 5 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x157 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x53 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x53 : ([3,3,2]++[3,1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x159 : Both (rowsShape [3,3,3,2,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion37x53
  exact E

private theorem sixMotion37x54 : ([3,3,3,2,1]++[2,1]).Perm [7,5,3] ∨ ConjugateTable ([3,3,3,2,1]++[2,1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x160 : Both (rowsShape [7,5,3]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x159 sixAtom2_1x1_1_1 (by decide) sixMotion37x54
  exact E

private theorem sixNode37x161 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 5 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x160 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x162 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 6 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x54 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x163 : Both (rowsShape [7,5,5,3]) (six 6 5 4 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4_1_1x3_3_2_1_1 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x164 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 5 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x163 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x165 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 6 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x164 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x55 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 7 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x55 : ([4,3,1]++[3,1]).Perm [4,3,3,1,1] ∨ ConjugateTable ([4,3,1]++[3,1]) [4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x166 : Both (rowsShape [4,3,3,1,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion37x55
  exact E

private theorem sixMotion37x56 : ([4,3,3,1,1]++[4,4]).Perm [7,5,5,3] ∨ ConjugateTable ([4,3,3,1,1]++[4,4]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x167 : Both (rowsShape [7,5,5,3]) (six 6 5 4 3 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x166 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x56
  exact E

private theorem sixNode37x168 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 5 4 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x167 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x169 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 6 5 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x168 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x56 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 7 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x169 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x170 : Both (rowsShape [4,3,3,3,2,1]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x34
  exact E

private theorem sixNode37x171 : Both (rowsShape [10,7,6,3]) (six 7 6 5 4 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x170 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x172 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 6 5 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x171 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x57 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 7 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x172 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x57 : ([3,3,1,1]++[3,3,3]).Perm [7,5,5] ∨ ConjugateTable ([3,3,1,1]++[3,3,3]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x173 : Both (rowsShape [7,5,5]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion37x57
  exact E

private theorem sixNode37x174 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 5 5 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x173 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x175 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 6 6 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x58 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 7 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x175 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x58 : ([4,3,1]++[3,2]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,1]++[3,2]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x176 : Both (rowsShape [4,3,3,2,1]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion37x58
  exact E

private theorem sixMotion37x59 : ([4,3,3,2,1]++[4,4]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,3,3,2,1]++[4,4]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x177 : Both (rowsShape [4,4,4,3,3,2,1]) (six 6 5 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x176 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x59
  exact E

private theorem sixNode37x178 : Both (rowsShape [10,7,6,3]) (six 7 6 5 5 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x177 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x179 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 6 6 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x178 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x59 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 7 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x179 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x60 : ([4,3,3]++[2,1]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,3]++[2,1]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x180 : Both (rowsShape [4,3,3,2,1]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion37x60
  exact E

private theorem sixMotion37x61 : ([4,3,3,2,1]++[2,1]).Perm [7,5,3,1] ∨ ConjugateTable ([4,3,3,2,1]++[2,1]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x181 : Both (rowsShape [7,5,3,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x180 sixAtom2_1x1_1_1 (by decide) sixMotion37x61
  exact E

private theorem sixNode37x182 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 6 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x181 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x183 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 7 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x182 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x60 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 8 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x183 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x184 : Both (rowsShape [7,5,5,3]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x185 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 6 3 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x184 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x186 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 7 4 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x185 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x61 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 8 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x186 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x62 : ([4,3,3]++[3,2,1]).Perm [4,3,3,3,2,1] ∨ ConjugateTable ([4,3,3]++[3,2,1]) [4,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x187 : Both (rowsShape [4,3,3,3,2,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion37x62
  exact E

private theorem sixNode37x188 : Both (rowsShape [10,7,6,3]) (six 7 6 6 3 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x187 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x189 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 7 4 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x188 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x62 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 8 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x189 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x190 : Both (rowsShape [7,5,5]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x51
  exact E

private theorem sixNode37x191 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x190 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x192 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 7 5 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x191 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x63 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 8 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x192 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x193 : Both (rowsShape [4,4,4,3,3,2,1]) (six 6 5 5 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x180 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x59
  exact E

private theorem sixNode37x194 : Both (rowsShape [10,7,6,3]) (six 7 6 6 4 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x193 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x195 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 7 5 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x194 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x64 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 8 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x195 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x63 : ([4,4,1,1]++[4,3,1]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,4,1,1]++[4,3,1]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x196 : Both (rowsShape [4,4,4,3,1,1,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion37x63
  exact E

private theorem sixNode37x197 : Both (rowsShape [10,7,6,3]) (six 7 6 6 5 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x196 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x198 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 7 6 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x197 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x65 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 8 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x198 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x64 : ([7,5,3]++[5,1,1,1]).Perm [7,5,5,3,1,1,1] ∨ ConjugateTable ([7,5,3]++[5,1,1,1]) [7,5,5,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x199 : Both (rowsShape [7,5,5,3,1,1,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[7,5,5,3,1,1,1]) sixNode37x36 sixAtom5_1_1_1x2_2_2_2 (by decide) sixMotion37x64
  exact E

private theorem sixMotion37x65 : ([7,5,5,3,1,1,1]++[3,3,2]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([7,5,5,3,1,1,1]++[3,3,2]) [10,7,6,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x200 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 7 7 7 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x199 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x65
  exact E

private theorem sixPath37x66 : Both (rowsShape (finiteSourceRows 27)) (six 9 8 8 8 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x201 : Both (rowsShape [7,5,5,3]) (six 6 6 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 ⟨true,sixAtom4_4_1_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion37x19
  exact E

private theorem sixNode37x202 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x201 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x203 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 4 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x202 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x67 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x203 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x204 : Both (rowsShape [3,3,3,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion37x53
  exact E

private theorem sixNode37x205 : Both (rowsShape [7,5,3]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x204 sixAtom2_1x1_1_1 (by decide) sixMotion37x54
  exact E

private theorem sixNode37x206 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 4 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x205 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x207 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 5 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x68 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x207 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x208 : Both (rowsShape [7,5,5,3]) (six 6 6 3 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1_1x3_3_2_1_1 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x209 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 4 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x208 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x210 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 5 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x69 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x210 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x211 : Both (rowsShape [4,3,3,1,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion37x55
  exact E

private theorem sixNode37x212 : Both (rowsShape [7,5,5,3]) (six 6 6 3 3 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x211 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x56
  exact E

private theorem sixNode37x213 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 4 4 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x212 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x214 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 5 5 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x213 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x70 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x214 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x215 : Both (rowsShape [4,3,3,3,2,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x2_2_1_1 (by decide) sixMotion37x62
  exact E

private theorem sixNode37x216 : Both (rowsShape [10,7,6,3]) (six 7 7 4 4 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x215 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x217 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 5 5 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x216 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x71 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x217 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x66 : ([4,2,2,2]++[3,3,1]).Perm [7,6,3,1] ∨ ConjugateTable ([4,2,2,2]++[3,3,1]) [7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x218 : Both (rowsShape [7,6,3,1]) (six 5 5 2 2 2 1) := by
  have E := six_join (w:=[7,6,3,1]) sixAtom4_2_2_2x3_3_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion37x66
  exact E

private theorem sixNode37x219 : Both (rowsShape [7,6,5,3,3,2,1]) (six 7 7 4 4 4 1) := by
  have E := six_join (w:=[7,6,5,3,3,2,1]) sixNode37x218 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion37x25
  exact E

private theorem sixNode37x220 : Both (rowsShape [10,7,6,3,3,2,1]) (six 8 8 5 5 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,2,1]) sixNode37x219 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x26
  exact E

private theorem sixPath37x72 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x220 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x27
  exact E

private theorem sixNode37x221 : Both (rowsShape [4,3,3,2,1]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion37x60
  exact E

private theorem sixNode37x222 : Both (rowsShape [7,5,3,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x221 sixAtom2_1x1_1_1 (by decide) sixMotion37x61
  exact E

private theorem sixNode37x223 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 5 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x222 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x224 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 6 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x223 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x73 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x224 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x225 : Both (rowsShape [7,5,5,3]) (six 6 6 4 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x226 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 5 3 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x225 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x227 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 6 4 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x226 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x74 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 7 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x227 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x228 : Both (rowsShape [4,3,3,3,2,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion37x62
  exact E

private theorem sixNode37x229 : Both (rowsShape [10,7,6,3]) (six 7 7 5 3 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x228 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x230 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 6 4 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x229 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x75 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 7 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x230 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x231 : Both (rowsShape [7,5,5]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x51
  exact E

private theorem sixNode37x232 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 5 4 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x231 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x233 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 6 5 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x232 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x76 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 7 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x233 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x234 : Both (rowsShape [4,4,4,3,3,2,1]) (six 6 6 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x221 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x59
  exact E

private theorem sixNode37x235 : Both (rowsShape [10,7,6,3]) (six 7 7 5 4 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x234 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x236 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 6 5 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x235 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x77 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 7 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x236 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x237 : Both (rowsShape [4,4,4,3,1,1,1]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion37x63
  exact E

private theorem sixNode37x238 : Both (rowsShape [10,7,6,3]) (six 7 7 5 5 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x237 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x239 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 6 6 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x238 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x78 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x239 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x240 : Both (rowsShape [7,5,5]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion37x57
  exact E

private theorem sixNode37x241 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 6 2 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x240 sixAtom3_3_1_1x2_2_2_1_1 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x242 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 7 3 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x241 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x79 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 8 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x242 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x243 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 6 3 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x240 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x244 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 7 4 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x243 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x80 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 8 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x244 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x67 : ([4,3,1]++[4,2]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,3,1]++[4,2]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x245 : Both (rowsShape [4,4,3,2,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion37x67
  exact E

private theorem sixMotion37x68 : ([4,4,3,2,1]++[4,3]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,4,3,2,1]++[4,3]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x246 : Both (rowsShape [4,4,4,3,3,2,1]) (six 6 6 5 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x245 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x68
  exact E

private theorem sixNode37x247 : Both (rowsShape [10,7,6,3]) (six 7 7 6 3 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x246 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x248 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 7 4 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x247 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x81 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 8 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x248 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x69 : ([4,3,1]++[4,4,1,1]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,3,1]++[4,4,1,1]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x249 : Both (rowsShape [4,4,4,3,1,1,1]) (six 5 5 4 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion37x69
  exact E

private theorem sixNode37x250 : Both (rowsShape [10,7,6,3]) (six 7 7 6 4 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x249 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x251 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 7 5 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x250 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x82 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 8 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x251 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x70 : ([3,3,1,1]++[3,3,1]).Perm [3,3,3,3,1,1,1] ∨ ConjugateTable ([3,3,1,1]++[3,3,1]) [3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x252 : Both (rowsShape [3,3,3,3,1,1,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x70
  exact E

private theorem sixMotion37x71 : ([3,3,3,3,1,1,1]++[3,3,2]).Perm [10,7,6] ∨ ConjugateTable ([3,3,3,3,1,1,1]++[3,3,2]) [10,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x253 : Both (rowsShape [10,7,6]) (six 6 6 5 4 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x252 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x71
  exact E

private theorem sixMotion37x72 : ([10,7,6]++[3,3,1,1]).Perm [10,7,6,3,3,1,1] ∨ ConjugateTable ([10,7,6]++[3,3,1,1]) [10,7,6,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x254 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 7 6 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x253 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x83 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 8 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x254 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x73 : ([4,3,1,1]++[3,3,3]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,3]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x255 : Both (rowsShape [7,5,5,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion37x73
  exact E

private theorem sixNode37x256 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x255 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x18
  exact E

private theorem sixNode37x257 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 8 3 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x256 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x84 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 9 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x257 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x74 : ([4,3,1,1]++[4,4,1]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,3,1,1]++[4,4,1]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x258 : Both (rowsShape [4,4,4,3,1,1,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion37x74
  exact E

private theorem sixNode37x259 : Both (rowsShape [10,7,6,3]) (six 7 7 7 2 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x258 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x260 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 8 3 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x259 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x85 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 9 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x260 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x261 : Both (rowsShape [10,7,6,3]) (six 7 7 7 3 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x258 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x262 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 8 4 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x261 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x86 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 9 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x262 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x75 : ([3,3,2,1]++[3,3]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x263 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion37x75
  exact E

private theorem sixMotion37x76 : ([3,3,3,3,2,1]++[3,3,1,1]).Perm [10,7,6] ∨ ConjugateTable ([3,3,3,3,2,1]++[3,3,1,1]) [10,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x264 : Both (rowsShape [10,7,6]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x263 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x76
  exact E

private theorem sixNode37x265 : Both (rowsShape [10,7,6,3,3,1,1]) (six 8 8 8 5 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x264 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x87 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 9 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x265 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x77 : ([4,2,1,1,1]++[2,2]).Perm [7,4,1,1] ∨ ConjugateTable ([4,2,1,1,1]++[2,2]) [7,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x266 : Both (rowsShape [7,4,1,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[7,4,1,1]) sixAtom4_2_1_1_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion37x77
  exact E

private theorem sixMotion37x78 : ([7,4,1,1]++[4,3,1]).Perm [7,4,4,3,1,1,1] ∨ ConjugateTable ([7,4,1,1]++[4,3,1]) [7,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x267 : Both (rowsShape [7,4,4,3,1,1,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[7,4,4,3,1,1,1]) sixNode37x266 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion37x78
  exact E

private theorem sixMotion37x79 : ([7,4,4,3,1,1,1]++[3,3,2]).Perm [10,7,6,3,1,1,1] ∨ ConjugateTable ([7,4,4,3,1,1,1]++[3,3,2]) [10,7,6,3,1,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x268 : Both (rowsShape [10,7,6,3,1,1,1]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[10,7,6,3,1,1,1]) sixNode37x267 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x79
  exact E

private theorem sixMotion37x80 : ([10,7,6,3,1,1,1]++[3,3,2]).Perm (finiteSourceRows 27) ∨ ConjugateTable ([10,7,6,3,1,1,1]++[3,3,2]) (finiteSourceRows 27) :=
  by decide +kernel

private theorem sixPath37x88 : Both (rowsShape (finiteSourceRows 27)) (six 9 9 9 8 1 1) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x268 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x80
  exact E

private theorem sixNode37x269 : Both (rowsShape [7,5,3,1]) (six 6 2 2 2 2 2) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_3_2_1x5_1_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x10
  exact E

private theorem sixNode37x270 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 4 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x269 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x271 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 5 5 4 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x270 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x89 : Both (rowsShape (finiteSourceRows 27)) (six 10 6 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x271 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x272 : Both (rowsShape [7,5,3]) (six 6 2 2 2 2 1) := by
  have E := six_join (w:=[7,5,3]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_2_1x2_1_1_1_1 (by decide) sixMotion37x7
  exact E

private theorem sixNode37x273 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 4 4 4 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x272 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x274 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 5 5 5 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x273 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x90 : Both (rowsShape (finiteSourceRows 27)) (six 10 6 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x274 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x275 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 4 4 4 4 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x272 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x276 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 5 5 5 5 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x275 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x91 : Both (rowsShape (finiteSourceRows 27)) (six 10 6 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x276 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x277 : Both (rowsShape [7,5,5]) (six 6 3 2 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion37x51
  exact E

private theorem sixNode37x278 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x277 ⟨true,sixAtom3_3_1_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion37x52
  exact E

private theorem sixNode37x279 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 4 4 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x278 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x92 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x279 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x280 : Both (rowsShape [4,3,3,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion37x45
  exact E

private theorem sixNode37x281 : Both (rowsShape [7,5,5,3]) (six 7 4 3 2 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x280 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x282 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 4 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x281 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x283 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 5 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x282 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x93 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x283 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x284 : Both (rowsShape [3,3,3,1,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion37x47
  exact E

private theorem sixNode37x285 : Both (rowsShape [7,5,3]) (six 6 3 2 2 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x284 sixAtom2_2x1_1_1_1 (by decide) sixMotion37x48
  exact E

private theorem sixNode37x286 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 4 4 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x285 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x287 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 5 5 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x286 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x94 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x287 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x288 : Both (rowsShape [7,5,5,3]) (six 7 4 3 3 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x280 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x289 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 4 4 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x288 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x290 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 5 5 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x289 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x95 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x290 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x81 : ([3,3,2]++[3]).Perm [4,4,3] ∨ ConjugateTable ([3,3,2]++[3]) [4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x291 : Both (rowsShape [4,4,3]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion37x81
  exact E

private theorem sixMotion37x82 : ([4,4,3]++[4,3,2,1]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,4,3]++[4,3,2,1]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x292 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 4 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x291 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion37x82
  exact E

private theorem sixNode37x293 : Both (rowsShape [10,7,6,3]) (six 8 5 4 4 4 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x292 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x294 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 5 5 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x293 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x96 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x294 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x83 : ([3,3,3,1]++[2]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,3,1]++[2]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x295 : Both (rowsShape [3,3,3,2,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion37x83
  exact E

private theorem sixNode37x296 : Both (rowsShape [7,5,3]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x295 sixAtom2_1x1_1_1 (by decide) sixMotion37x54
  exact E

private theorem sixNode37x297 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 5 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x296 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x298 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 6 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x297 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x97 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x298 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x84 : ([4,3,3]++[2]).Perm [4,4,3,1] ∨ ConjugateTable ([4,3,3]++[2]) [4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x299 : Both (rowsShape [4,4,3,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion37x84
  exact E

private theorem sixMotion37x85 : ([4,4,3,1]++[4,3,1]).Perm [7,5,5,3] ∨ ConjugateTable ([4,4,3,1]++[4,3,1]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x300 : Both (rowsShape [7,5,5,3]) (six 7 4 4 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x299 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion37x85
  exact E

private theorem sixNode37x301 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 5 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x300 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x302 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 6 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x301 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x98 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 7 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x303 : Both (rowsShape [7,5,5,3]) (six 7 4 4 3 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x299 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion37x85
  exact E

private theorem sixNode37x304 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 5 4 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x303 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x305 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 6 5 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x304 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x99 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 7 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x305 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x86 : ([4,3,3]++[2]).Perm [4,3,3,2] ∨ ConjugateTable ([4,3,3]++[2]) [4,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x306 : Both (rowsShape [4,3,3,2]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion37x86
  exact E

private theorem sixMotion37x87 : ([4,3,3,2]++[4,4,1]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,3,3,2]++[4,4,1]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x307 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 4 4 3 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x306 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion37x87
  exact E

private theorem sixNode37x308 : Both (rowsShape [10,7,6,3]) (six 8 5 5 4 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x307 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x309 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 6 5 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x308 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x100 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 7 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x309 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x88 : ([7,5,3]++[5,3,1]).Perm [7,5,5,3,3,1] ∨ ConjugateTable ([7,5,3]++[5,3,1]) [7,5,5,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x310 : Both (rowsShape [7,5,5,3,3,1]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1]) sixNode37x36 sixAtom5_3_1x3_2_2_2 (by decide) sixMotion37x88
  exact E

private theorem sixMotion37x89 : ([7,5,5,3,3,1]++[1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,5,3,3,1]++[1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x311 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 5 5 5 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x310 sixAtom1x1 (by decide) sixMotion37x89
  exact E

private theorem sixNode37x312 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 6 6 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x311 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x101 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 7 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x312 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x90 : ([4,3,2,1]++[3]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[3]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x313 : Both (rowsShape [4,3,3,2,1]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion37x90
  exact E

private theorem sixNode37x314 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x313 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x59
  exact E

private theorem sixNode37x315 : Both (rowsShape [10,7,6,3]) (six 8 5 5 5 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x314 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x316 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 6 6 6 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x315 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x102 : Both (rowsShape (finiteSourceRows 27)) (six 10 7 7 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x316 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x317 : Both (rowsShape [4,4,3,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion37x84
  exact E

private theorem sixNode37x318 : Both (rowsShape [7,5,5,3]) (six 7 5 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x317 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion37x85
  exact E

private theorem sixNode37x319 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x318 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x320 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 4 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x319 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x103 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x320 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x321 : Both (rowsShape [3,3,3,2,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion37x83
  exact E

private theorem sixNode37x322 : Both (rowsShape [7,5,3]) (six 6 4 2 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x321 sixAtom2_1x1_1_1 (by decide) sixMotion37x54
  exact E

private theorem sixNode37x323 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 4 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x322 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x324 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 5 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x323 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x104 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x324 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x325 : Both (rowsShape [7,5,5,3]) (six 7 5 3 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x317 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion37x85
  exact E

private theorem sixNode37x326 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 4 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x325 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x327 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 5 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x326 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x105 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x327 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x328 : Both (rowsShape [7,5,5,3]) (six 7 5 3 3 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x317 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion37x85
  exact E

private theorem sixNode37x329 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 4 4 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x328 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x330 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 5 5 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x329 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x106 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x330 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x331 : Both (rowsShape [4,3,3,2]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion37x86
  exact E

private theorem sixNode37x332 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 5 3 3 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x331 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion37x87
  exact E

private theorem sixNode37x333 : Both (rowsShape [10,7,6,3]) (six 8 6 4 4 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x332 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x334 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 5 5 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x333 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x107 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x334 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x335 : Both (rowsShape [4,3,3,2,1]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion37x60
  exact E

private theorem sixNode37x336 : Both (rowsShape [7,5,3,1]) (six 6 4 3 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x335 sixAtom2_1x1_1_1 (by decide) sixMotion37x61
  exact E

private theorem sixNode37x337 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 5 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x336 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x338 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 6 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x337 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x108 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x91 : ([4,3,1]++[4,1]).Perm [4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[4,1]) [4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x339 : Both (rowsShape [4,4,3,1,1]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_1x3_1_1 (by decide) sixMotion37x91
  exact E

private theorem sixMotion37x92 : ([4,4,3,1,1]++[4,3]).Perm [7,5,5,3] ∨ ConjugateTable ([4,4,3,1,1]++[4,3]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x340 : Both (rowsShape [7,5,5,3]) (six 7 5 4 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x339 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x92
  exact E

private theorem sixNode37x341 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 5 3 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x340 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x342 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 6 4 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x341 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x109 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 7 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x342 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x343 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 5 4 2 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x119 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion37x14
  exact E

private theorem sixNode37x344 : Both (rowsShape [10,7,6,3]) (six 8 6 5 3 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x343 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x345 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 6 4 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x344 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x110 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 7 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x345 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x346 : Both (rowsShape [7,5,5]) (six 6 4 3 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x51
  exact E

private theorem sixNode37x347 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 5 4 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x346 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x348 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 6 5 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x347 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x111 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 7 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x348 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x349 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 5 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x335 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x59
  exact E

private theorem sixNode37x350 : Both (rowsShape [10,7,6,3]) (six 8 6 5 4 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x349 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x351 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 6 5 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x350 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x112 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 7 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x351 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x352 : Both (rowsShape [4,4,4,3,1,1,1]) (six 6 4 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_4_1_1x4_2_1_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion37x63
  exact E

private theorem sixNode37x353 : Both (rowsShape [10,7,6,3]) (six 8 6 5 5 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x352 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x354 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 6 6 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x353 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x113 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x354 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x355 : Both (rowsShape [7,5,5,3]) (six 7 5 5 1 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x119 sixAtom4_4_1x3_3_3 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x356 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 6 2 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x355 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x357 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 7 3 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x356 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x114 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 8 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x357 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x93 : ([3,3,3,1,1]++[3,3]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,1,1]++[3,3]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x358 : Both (rowsShape [7,5,5]) (six 6 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixNode37x123 sixAtom3_3x2_2_2 (by decide) sixMotion37x93
  exact E

private theorem sixNode37x359 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 6 6 3 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x358 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x360 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 7 4 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x359 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x115 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 8 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x360 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x94 : ([4,4,2]++[3,1]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,4,2]++[3,1]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x361 : Both (rowsShape [4,4,3,2,1]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion37x94
  exact E

private theorem sixNode37x362 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 5 5 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x361 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x68
  exact E

private theorem sixNode37x363 : Both (rowsShape [10,7,6,3]) (six 8 6 6 3 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x362 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x364 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 7 4 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x363 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x116 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 8 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x364 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x95 : ([4,4,1,1]++[1]).Perm [4,4,1,1,1] ∨ ConjugateTable ([4,4,1,1]++[1]) [4,4,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x365 : Both (rowsShape [4,4,1,1,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,1,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion37x95
  exact E

private theorem sixMotion37x96 : ([4,4,1,1,1]++[4,3]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,4,1,1,1]++[4,3]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x366 : Both (rowsShape [4,4,4,3,1,1,1]) (six 6 4 4 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixNode37x365 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x96
  exact E

private theorem sixNode37x367 : Both (rowsShape [10,7,6,3]) (six 8 6 6 4 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x366 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x368 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 7 5 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x367 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x117 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 8 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x368 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x97 : ([3,3,3,1]++[3,1,1]).Perm [3,3,3,3,1,1,1] ∨ ConjugateTable ([3,3,3,1]++[3,1,1]) [3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x369 : Both (rowsShape [3,3,3,3,1,1,1]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion37x97
  exact E

private theorem sixNode37x370 : Both (rowsShape [10,7,6]) (six 7 5 5 4 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x369 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x71
  exact E

private theorem sixNode37x371 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 7 7 6 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x370 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x118 : Both (rowsShape (finiteSourceRows 27)) (six 10 8 8 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x371 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x98 : ([3,3,2]++[2,1]).Perm [3,3,2,2,1] ∨ ConjugateTable ([3,3,2]++[2,1]) [3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x372 : Both (rowsShape [3,3,2,2,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,2,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion37x98
  exact E

private theorem sixMotion37x99 : ([3,3,2,2,1]++[3,1]).Perm [7,5,3] ∨ ConjugateTable ([3,3,2,2,1]++[3,1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x373 : Both (rowsShape [7,5,3]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x372 sixAtom3_1x2_2 (by decide) sixMotion37x99
  exact E

private theorem sixNode37x374 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 3 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x373 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x375 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 4 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x374 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x119 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x375 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x376 : Both (rowsShape [7,5,5,3]) (six 7 6 2 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x145 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x377 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 3 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x376 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x378 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 4 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x377 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x120 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x378 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x100 : ([4,3,2]++[3,1]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,2]++[3,1]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x379 : Both (rowsShape [4,3,3,2,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion37x100
  exact E

private theorem sixNode37x380 : Both (rowsShape [7,5,3,1]) (six 6 5 2 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x379 sixAtom2_1x1_1_1 (by decide) sixMotion37x61
  exact E

private theorem sixNode37x381 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 4 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x380 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x382 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 5 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x381 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x121 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x382 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x383 : Both (rowsShape [4,4,3,1,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_1x3_2 (by decide) sixMotion37x91
  exact E

private theorem sixNode37x384 : Both (rowsShape [7,5,5,3]) (six 7 6 3 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x383 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x92
  exact E

private theorem sixNode37x385 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 4 3 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x384 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x386 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 5 4 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x385 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x122 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x386 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x387 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 6 3 2 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x145 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion37x14
  exact E

private theorem sixNode37x388 : Both (rowsShape [10,7,6,3]) (six 8 7 4 3 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x387 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x389 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 5 4 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x388 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x123 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x389 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x390 : Both (rowsShape [7,5,5]) (six 6 5 2 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x3_2_1_1 (by decide) sixMotion37x51
  exact E

private theorem sixNode37x391 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 4 4 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x390 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x392 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 5 5 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x391 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x124 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x392 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x393 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 6 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x379 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x59
  exact E

private theorem sixNode37x394 : Both (rowsShape [10,7,6,3]) (six 8 7 4 4 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x393 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x395 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 5 5 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x394 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x125 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x395 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x396 : Both (rowsShape [7,5,5,3]) (six 7 6 4 1 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x145 sixAtom4_4_1x3_3_3 (by decide) sixMotion37x46
  exact E

private theorem sixNode37x397 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 5 2 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x396 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x398 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 6 3 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x397 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x126 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 7 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x398 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x399 : Both (rowsShape [7,5,5]) (six 6 5 3 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixNode37x149 sixAtom3_3x2_2_2 (by decide) sixMotion37x93
  exact E

private theorem sixNode37x400 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 5 3 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x399 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x401 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 6 4 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x400 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x127 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 7 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x401 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x101 : ([4,3,3]++[4,4]).Perm [4,4,4,3,3] ∨ ConjugateTable ([4,3,3]++[4,4]) [4,4,4,3,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x402 : Both (rowsShape [4,4,4,3,3]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion37x101
  exact E

private theorem sixMotion37x102 : ([4,4,4,3,3]++[2,1]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,4,4,3,3]++[2,1]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x403 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 6 4 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x402 sixAtom2_1x1_1_1 (by decide) sixMotion37x102
  exact E

private theorem sixNode37x404 : Both (rowsShape [10,7,6,3]) (six 8 7 5 3 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x403 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x405 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 6 4 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x404 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x128 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 7 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x405 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x406 : Both (rowsShape [4,4,1,1,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,1,1,1]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion37x95
  exact E

private theorem sixNode37x407 : Both (rowsShape [4,4,4,3,1,1,1]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixNode37x406 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x96
  exact E

private theorem sixNode37x408 : Both (rowsShape [10,7,6,3]) (six 8 7 5 4 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x407 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x409 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 6 5 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x408 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x129 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 7 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x409 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x410 : Both (rowsShape [3,3,3,3,1,1,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion37x97
  exact E

private theorem sixNode37x411 : Both (rowsShape [10,7,6]) (six 7 6 4 4 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x410 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x71
  exact E

private theorem sixNode37x412 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 6 6 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x411 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x130 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 7 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x412 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x103 : ([4,3,3,1,1]++[3,3]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,3,1,1]++[3,3]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x413 : Both (rowsShape [7,5,5,1]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[7,5,5,1]) sixNode37x166 sixAtom3_3x2_2_2 (by decide) sixMotion37x103
  exact E

private theorem sixNode37x414 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 6 2 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x413 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x18
  exact E

private theorem sixNode37x415 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 7 3 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x414 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x131 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 8 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x415 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x104 : ([4,3,1]++[4,3]).Perm [4,4,3,3,1] ∨ ConjugateTable ([4,3,1]++[4,3]) [4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x416 : Both (rowsShape [4,4,3,3,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x3_2_2 (by decide) sixMotion37x104
  exact E

private theorem sixMotion37x105 : ([4,4,3,3,1]++[4,2]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,4,3,3,1]++[4,2]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x417 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 6 5 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x416 sixAtom4_2x2_2_2 (by decide) sixMotion37x105
  exact E

private theorem sixNode37x418 : Both (rowsShape [10,7,6,3]) (six 8 7 6 2 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x417 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x419 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 7 3 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x418 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x132 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 8 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x419 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x420 : Both (rowsShape [4,4,4,3,1,1,1]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_3_1_1x3_2_1_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion37x74
  exact E

private theorem sixNode37x421 : Both (rowsShape [10,7,6,3]) (six 8 7 6 3 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x420 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x422 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 7 4 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x421 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x133 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 8 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x422 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x106 : ([3,3,1,1,1]++[3,3]).Perm [3,3,3,3,1,1,1] ∨ ConjugateTable ([3,3,1,1,1]++[3,3]) [3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x423 : Both (rowsShape [3,3,3,3,1,1,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1,1]) sixAtom3_3_1_1_1x3_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion37x106
  exact E

private theorem sixNode37x424 : Both (rowsShape [10,7,6]) (six 7 6 5 3 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x423 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x71
  exact E

private theorem sixNode37x425 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 7 5 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x424 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x134 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 8 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x425 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x107 : ([3,3,3,1]++[5,3,1]).Perm [7,5,5,1,1] ∨ ConjugateTable ([3,3,3,1]++[5,3,1]) [7,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x426 : Both (rowsShape [7,5,5,1,1]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom5_3_1x3_3_3 (by decide) sixMotion37x107
  exact E

private theorem sixMotion37x108 : ([7,5,5,1,1]++[3,3]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,5,1,1]++[3,3]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x427 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 7 7 1 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x426 sixAtom3_3x2_2_2 (by decide) sixMotion37x108
  exact E

private theorem sixNode37x428 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 8 2 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x427 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x135 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 9 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x428 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x109 : ([4,4,1,1]++[3,3]).Perm [4,4,3,3,1,1] ∨ ConjugateTable ([4,4,1,1]++[3,3]) [4,4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x429 : Both (rowsShape [4,4,3,3,1,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion37x109
  exact E

private theorem sixMotion37x110 : ([4,4,3,3,1,1]++[4,3]).Perm [4,4,4,3,3,3,1,1] ∨ ConjugateTable ([4,4,3,3,1,1]++[4,3]) [4,4,4,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x430 : Both (rowsShape [4,4,4,3,3,3,1,1]) (six 7 6 6 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,3,1,1]) sixNode37x429 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x110
  exact E

private theorem sixMotion37x111 : ([4,4,4,3,3,3,1,1]++[2,1]).Perm [10,7,6,3] ∨ ConjugateTable ([4,4,4,3,3,3,1,1]++[2,1]) [10,7,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x431 : Both (rowsShape [10,7,6,3]) (six 8 7 7 2 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x430 sixAtom2_1x1_1_1 (by decide) sixMotion37x111
  exact E

private theorem sixNode37x432 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 8 3 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x431 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x136 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 9 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x432 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x112 : ([3,3,3,1]++[3,3,3,1]).Perm [3,3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[3,3,3,1]) [3,3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x433 : Both (rowsShape [3,3,3,3,3,3,1,1]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_3_1x3_3_3_1 (by decide) sixMotion37x112
  exact E

private theorem sixMotion37x113 : ([3,3,3,3,3,3,1,1]++[2,1]).Perm [10,7,6] ∨ ConjugateTable ([3,3,3,3,3,3,1,1]++[2,1]) [10,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x434 : Both (rowsShape [10,7,6]) (six 7 6 6 2 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x433 sixAtom2_1x1_1_1 (by decide) sixMotion37x113
  exact E

private theorem sixNode37x435 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 8 8 4 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x434 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x137 : Both (rowsShape (finiteSourceRows 27)) (six 10 9 9 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x435 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x114 : ([4,2,2]++[3,1]).Perm [4,3,2,2,1] ∨ ConjugateTable ([4,2,2]++[3,1]) [4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x436 : Both (rowsShape [4,3,2,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,2,2,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion37x114
  exact E

private theorem sixMotion37x115 : ([4,3,2,2,1]++[3,1]).Perm [7,5,3,1] ∨ ConjugateTable ([4,3,2,2,1]++[3,1]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x437 : Both (rowsShape [7,5,3,1]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x436 sixAtom3_1x2_2 (by decide) sixMotion37x115
  exact E

private theorem sixNode37x438 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 8 3 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x437 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x439 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 4 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x438 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x138 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x439 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x116 : ([4,3,1]++[4,4]).Perm [4,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[4,4]) [4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x440 : Both (rowsShape [4,4,4,3,1]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion37x116
  exact E

private theorem sixMotion37x117 : ([4,4,4,3,1]++[3,1]).Perm [7,5,5,3] ∨ ConjugateTable ([4,4,4,3,1]++[3,1]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x441 : Both (rowsShape [7,5,5,3]) (six 7 7 2 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x440 sixAtom3_1x2_2 (by decide) sixMotion37x117
  exact E

private theorem sixNode37x442 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 8 3 3 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x441 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x443 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 4 4 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x442 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x139 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x443 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x444 : Both (rowsShape [4,3,3,3,2,1]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3,2,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x3_3 (by decide) sixMotion37x62
  exact E

private theorem sixNode37x445 : Both (rowsShape [10,7,6,3]) (six 8 8 3 3 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x444 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion37x31
  exact E

private theorem sixNode37x446 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 4 4 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x445 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x140 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x446 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x447 : Both (rowsShape [7,5,5,3]) (six 7 7 3 1 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1_1x4_4_2 (by decide) sixMotion37x19
  exact E

private theorem sixNode37x448 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 8 4 2 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x447 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x449 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 5 3 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x448 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x141 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x449 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x450 : Both (rowsShape [7,5,5]) (six 6 6 2 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x3_3_1 (by decide) sixMotion37x51
  exact E

private theorem sixNode37x451 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 8 4 3 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x450 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x452 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 5 4 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x451 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x142 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x452 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x453 : Both (rowsShape [4,4,4,3,3]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion37x101
  exact E

private theorem sixNode37x454 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 7 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x453 sixAtom2_1x1_1_1 (by decide) sixMotion37x102
  exact E

private theorem sixNode37x455 : Both (rowsShape [10,7,6,3]) (six 8 8 4 3 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x454 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x456 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 5 4 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x455 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x143 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x456 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x457 : Both (rowsShape [4,4,4,3,1,1,1]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_3_1x3_3_1_1 (by decide) sixMotion37x63
  exact E

private theorem sixNode37x458 : Both (rowsShape [10,7,6,3]) (six 8 8 4 4 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x457 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x459 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 5 5 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x458 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x144 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x459 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x460 : Both (rowsShape [7,5,5,1]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[7,5,5,1]) sixNode37x211 sixAtom3_3x2_2_2 (by decide) sixMotion37x103
  exact E

private theorem sixNode37x461 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 8 5 2 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x460 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x18
  exact E

private theorem sixNode37x462 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 6 3 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x461 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x145 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x462 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x463 : Both (rowsShape [4,4,3,3,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x3_3_1 (by decide) sixMotion37x104
  exact E

private theorem sixNode37x464 : Both (rowsShape [4,4,4,3,3,2,1]) (six 7 7 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x463 sixAtom4_2x2_2_2 (by decide) sixMotion37x105
  exact E

private theorem sixNode37x465 : Both (rowsShape [10,7,6,3]) (six 8 8 5 2 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x464 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x466 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 6 3 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x465 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x146 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 7 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x466 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x467 : Both (rowsShape [4,4,4,3,1,1,1]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom4_3_1x3_3_2 (by decide) sixMotion37x63
  exact E

private theorem sixNode37x468 : Both (rowsShape [10,7,6,3]) (six 8 8 5 3 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x467 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x469 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 6 4 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x468 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x147 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 7 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x469 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x470 : Both (rowsShape [3,3,3,3,1,1,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1_1x2_2_1 (by decide) sixMotion37x97
  exact E

private theorem sixNode37x471 : Both (rowsShape [10,7,6]) (six 7 7 4 3 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x470 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x71
  exact E

private theorem sixNode37x472 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 6 5 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x471 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x148 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 7 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x472 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x473 : Both (rowsShape [7,5,5,1,1]) (six 6 6 4 1 1 1) := by
  have E := six_join (w:=[7,5,5,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom5_3_1x3_3_3 (by decide) sixMotion37x107
  exact E

private theorem sixNode37x474 : Both (rowsShape [7,5,5,3,3,1,1]) (six 8 8 6 1 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x473 sixAtom3_3x2_2_2 (by decide) sixMotion37x108
  exact E

private theorem sixNode37x475 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 7 2 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x474 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x149 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 8 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x475 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x476 : Both (rowsShape [4,4,3,3,1,1]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1,1]) sixAtom4_4_1_1x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion37x109
  exact E

private theorem sixNode37x477 : Both (rowsShape [4,4,4,3,3,3,1,1]) (six 7 7 5 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,3,1,1]) sixNode37x476 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x110
  exact E

private theorem sixNode37x478 : Both (rowsShape [10,7,6,3]) (six 8 8 6 2 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x477 sixAtom2_1x1_1_1 (by decide) sixMotion37x111
  exact E

private theorem sixNode37x479 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 7 3 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x478 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x150 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 8 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x479 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x118 : ([4,3,1]++[4,4,1]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[4,4,1]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x480 : Both (rowsShape [4,4,4,3,1,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion37x118
  exact E

private theorem sixMotion37x119 : ([4,4,4,3,1,1]++[3,3]).Perm [4,4,4,3,3,3,1,1] ∨ ConjugateTable ([4,4,4,3,1,1]++[3,3]) [4,4,4,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x481 : Both (rowsShape [4,4,4,3,3,3,1,1]) (six 7 7 6 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,3,1,1]) sixNode37x480 sixAtom3_3x2_2_2 (by decide) sixMotion37x119
  exact E

private theorem sixNode37x482 : Both (rowsShape [10,7,6,3]) (six 8 8 7 1 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x481 sixAtom2_1x1_1_1 (by decide) sixMotion37x111
  exact E

private theorem sixNode37x483 : Both (rowsShape [10,7,6,3,3,1,1]) (six 9 9 8 2 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x482 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x151 : Both (rowsShape (finiteSourceRows 27)) (six 10 10 9 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x483 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x120 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x484 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x120
  exact E

private theorem sixMotion37x121 : ([6,5,3]++[5,3,1]).Perm [6,5,5,3,3,1] ∨ ConjugateTable ([6,5,3]++[5,3,1]) [6,5,5,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x485 : Both (rowsShape [6,5,5,3,3,1]) (six 7 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,3,3,1]) sixNode37x484 sixAtom5_3_1x4_1_1_1_1_1 (by decide) sixMotion37x121
  exact E

private theorem sixMotion37x122 : ([6,5,5,3,3,1]++[1]).Perm [7,5,5,3,3,1] ∨ ConjugateTable ([6,5,5,3,3,1]++[1]) [7,5,5,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x486 : Both (rowsShape [7,5,5,3,3,1]) (six 8 4 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1]) sixNode37x485 sixAtom1x1 (by decide) sixMotion37x122
  exact E

private theorem sixNode37x487 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 4 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x486 sixAtom1x1 (by decide) sixMotion37x89
  exact E

private theorem sixNode37x488 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 5 4 4 4 4) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x487 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x152 : Both (rowsShape (finiteSourceRows 27)) (six 11 6 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x488 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x123 : ([4,3,3]++[4,4,1]).Perm [4,4,4,3,3,1] ∨ ConjugateTable ([4,3,3]++[4,4,1]) [4,4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x489 : Both (rowsShape [4,4,4,3,3,1]) (six 7 3 3 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion37x123
  exact E

private theorem sixMotion37x124 : ([4,4,4,3,3,1]++[1]).Perm [7,5,5,3] ∨ ConjugateTable ([4,4,4,3,3,1]++[1]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x490 : Both (rowsShape [7,5,5,3]) (six 8 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x489 sixAtom1x1 (by decide) sixMotion37x124
  exact E

private theorem sixNode37x491 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 4 4 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x490 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x492 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 5 5 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x491 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x153 : Both (rowsShape (finiteSourceRows 27)) (six 11 6 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x492 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x125 : ([3,3,2,1]++[3,2]).Perm [3,3,3,2,2,1] ∨ ConjugateTable ([3,3,2,1]++[3,2]) [3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x493 : Both (rowsShape [3,3,3,2,2,1]) (six 6 2 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,2,2,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion37x125
  exact E

private theorem sixMotion37x126 : ([3,3,3,2,2,1]++[1]).Perm [7,5,3] ∨ ConjugateTable ([3,3,3,2,2,1]++[1]) [7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x494 : Both (rowsShape [7,5,3]) (six 7 2 2 2 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x493 sixAtom1x1 (by decide) sixMotion37x126
  exact E

private theorem sixNode37x495 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 4 4 4 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x494 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x496 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 5 5 5 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x495 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x154 : Both (rowsShape (finiteSourceRows 27)) (six 11 6 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x496 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x497 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 4 4 4 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x494 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion37x8
  exact E

private theorem sixNode37x498 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 5 5 5 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x497 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x155 : Both (rowsShape (finiteSourceRows 27)) (six 11 6 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x498 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x127 : ([4,3,2]++[2]).Perm [4,4,2,1] ∨ ConjugateTable ([4,3,2]++[2]) [4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x499 : Both (rowsShape [4,4,2,1]) (six 6 1 1 1 1 1) := by
  have E := six_join (w:=[4,4,2,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom2x2 (by decide) sixMotion37x127
  exact E

private theorem sixMotion37x128 : ([4,4,2,1]++[4,3,3]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,4,2,1]++[4,3,3]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x500 : Both (rowsShape [4,4,4,3,3,2,1]) (six 8 3 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x499 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion37x128
  exact E

private theorem sixNode37x501 : Both (rowsShape [10,7,6,3]) (six 9 4 4 4 4 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x500 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x502 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 5 5 5 5 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x501 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x156 : Both (rowsShape (finiteSourceRows 27)) (six 11 6 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x502 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x129 : ([4,4,3]++[1]).Perm [4,4,3,1] ∨ ConjugateTable ([4,4,3]++[1]) [4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x503 : Both (rowsShape [4,4,3,1]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixNode37x291 sixAtom1x1 (by decide) sixMotion37x129
  exact E

private theorem sixNode37x504 : Both (rowsShape [7,5,5,3]) (six 8 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x503 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion37x85
  exact E

private theorem sixNode37x505 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 5 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x504 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x506 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 4 4 4 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x505 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x157 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x506 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x130 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x507 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion37x130
  exact E

private theorem sixMotion37x131 : ([3,3,3,2]++[1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,3,2]++[1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x508 : Both (rowsShape [3,3,3,2,1]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixNode37x507 sixAtom1x1 (by decide) sixMotion37x131
  exact E

private theorem sixNode37x509 : Both (rowsShape [7,5,3]) (six 7 3 2 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x508 sixAtom2_1x1_1_1 (by decide) sixMotion37x54
  exact E

private theorem sixNode37x510 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 5 4 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x509 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x511 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 5 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x510 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x158 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x511 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x512 : Both (rowsShape [7,5,5,3]) (six 8 4 3 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x503 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion37x85
  exact E

private theorem sixNode37x513 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 5 4 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x512 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x514 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 5 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x513 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x159 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x514 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x515 : Both (rowsShape [7,5,5,3]) (six 8 4 3 3 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x503 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion37x85
  exact E

private theorem sixNode37x516 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 5 4 4 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x515 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x517 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 5 5 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x516 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x160 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x517 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x132 : ([4,4,3]++[1]).Perm [4,3,3,2] ∨ ConjugateTable ([4,4,3]++[1]) [4,3,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x518 : Both (rowsShape [4,3,3,2]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2]) sixNode37x291 sixAtom1x1 (by decide) sixMotion37x132
  exact E

private theorem sixNode37x519 : Both (rowsShape [4,4,4,3,3,2,1]) (six 8 4 3 3 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x518 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion37x87
  exact E

private theorem sixNode37x520 : Both (rowsShape [10,7,6,3]) (six 9 5 4 4 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x519 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x521 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 5 5 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x520 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x161 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x521 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x133 : ([4,3,3,2]++[1]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,3,2]++[1]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x522 : Both (rowsShape [4,3,3,2,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixNode37x306 sixAtom1x1 (by decide) sixMotion37x133
  exact E

private theorem sixNode37x523 : Both (rowsShape [7,5,3,1]) (six 7 3 3 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x522 sixAtom2_1x1_1_1 (by decide) sixMotion37x61
  exact E

private theorem sixNode37x524 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 5 5 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x523 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x525 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 6 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x524 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x162 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x525 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x134 : ([4,4,3,1]++[1]).Perm [4,4,3,1,1] ∨ ConjugateTable ([4,4,3,1]++[1]) [4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x526 : Both (rowsShape [4,4,3,1,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,1,1]) sixNode37x299 sixAtom1x1 (by decide) sixMotion37x134
  exact E

private theorem sixNode37x527 : Both (rowsShape [7,5,5,3]) (six 8 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x526 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x92
  exact E

private theorem sixNode37x528 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 5 5 3 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x527 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x529 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 6 4 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x528 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x163 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 7 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x529 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x135 : ([4,3,3]++[3]).Perm [4,4,4,1] ∨ ConjugateTable ([4,3,3]++[3]) [4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x530 : Both (rowsShape [4,4,4,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion37x135
  exact E

private theorem sixMotion37x136 : ([4,4,4,1]++[3,3,2]).Perm [4,4,4,3,3,2,1] ∨ ConjugateTable ([4,4,4,1]++[3,3,2]) [4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x531 : Both (rowsShape [4,4,4,3,3,2,1]) (six 8 4 4 2 2 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x530 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion37x136
  exact E

private theorem sixNode37x532 : Both (rowsShape [10,7,6,3]) (six 9 5 5 3 3 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x531 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x533 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 6 4 4 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x532 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x164 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 7 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x533 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x137 : ([3,3,3,1]++[3,3]).Perm [3,3,3,3,3,1] ∨ ConjugateTable ([3,3,3,1]++[3,3]) [3,3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x534 : Both (rowsShape [3,3,3,3,3,1]) (six 6 3 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion37x137
  exact E

private theorem sixMotion37x138 : ([3,3,3,3,3,1]++[1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,3,3,1]++[1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x535 : Both (rowsShape [7,5,5]) (six 7 3 3 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixNode37x534 sixAtom1x1 (by decide) sixMotion37x138
  exact E

private theorem sixNode37x536 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 5 5 4 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x535 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x537 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 6 5 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x536 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x165 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 7 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x537 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x538 : Both (rowsShape [4,4,4,3,3,2,1]) (six 8 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x530 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x136
  exact E

private theorem sixNode37x539 : Both (rowsShape [10,7,6,3]) (six 9 5 5 4 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x538 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x540 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 6 5 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x539 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x166 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 7 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x540 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x541 : Both (rowsShape [4,4,4,3,1,1,1]) (six 7 3 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_3_1_1_1x5_1_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion37x41
  exact E

private theorem sixNode37x542 : Both (rowsShape [10,7,6,3]) (six 9 5 5 5 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x541 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x543 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 6 6 6 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x542 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x167 : Both (rowsShape (finiteSourceRows 27)) (six 11 7 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x543 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x139 : ([3,3,2,2]++[1]).Perm [3,3,2,2,1] ∨ ConjugateTable ([3,3,2,2]++[1]) [3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x544 : Both (rowsShape [3,3,2,2,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,2,2,1]) sixAtom3_3_2_2x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion37x139
  exact E

private theorem sixNode37x545 : Both (rowsShape [7,5,3]) (six 7 4 1 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x544 sixAtom3_1x2_2 (by decide) sixMotion37x99
  exact E

private theorem sixNode37x546 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 6 3 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x545 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x547 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 7 4 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x546 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x168 : Both (rowsShape (finiteSourceRows 27)) (six 11 8 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x547 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x548 : Both (rowsShape [4,4,4,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion37x135
  exact E

private theorem sixMotion37x140 : ([4,4,4,1]++[3,3,1]).Perm [7,5,5,3] ∨ ConjugateTable ([4,4,4,1]++[3,3,1]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x549 : Both (rowsShape [7,5,5,3]) (six 8 5 2 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x548 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion37x140
  exact E

private theorem sixNode37x550 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 6 3 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x549 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x551 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 7 4 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x550 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x169 : Both (rowsShape (finiteSourceRows 27)) (six 11 8 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x551 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x552 : Both (rowsShape [4,3,3,2,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion37x100
  exact E

private theorem sixNode37x553 : Both (rowsShape [7,5,3,1]) (six 7 4 2 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x552 sixAtom2_1x1_1_1 (by decide) sixMotion37x61
  exact E

private theorem sixNode37x554 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 6 4 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x553 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x555 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 7 5 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x554 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x170 : Both (rowsShape (finiteSourceRows 27)) (six 11 8 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x555 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x141 : ([4,3,3,1]++[1]).Perm [4,3,3,1,1] ∨ ConjugateTable ([4,3,3,1]++[1]) [4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x556 : Both (rowsShape [4,3,3,1,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixNode37x119 sixAtom1x1 (by decide) sixMotion37x141
  exact E

private theorem sixNode37x557 : Both (rowsShape [7,5,5,1]) (six 7 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,5,1]) sixNode37x556 sixAtom3_3x2_2_2 (by decide) sixMotion37x103
  exact E

private theorem sixNode37x558 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 6 6 2 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x557 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion37x18
  exact E

private theorem sixNode37x559 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 7 7 3 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x558 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x171 : Both (rowsShape (finiteSourceRows 27)) (six 11 8 8 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x559 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x560 : Both (rowsShape [4,4,4,3,3]) (six 7 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4x4_2_2 (by decide) sixMotion37x101
  exact E

private theorem sixNode37x561 : Both (rowsShape [4,4,4,3,3,2,1]) (six 8 5 5 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x560 sixAtom2_1x1_1_1 (by decide) sixMotion37x102
  exact E

private theorem sixNode37x562 : Both (rowsShape [10,7,6,3]) (six 9 6 6 2 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x561 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x563 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 7 7 3 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x562 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x172 : Both (rowsShape (finiteSourceRows 27)) (six 11 8 8 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x563 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x142 : ([4,4,3,1]++[4,1,1]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,4,3,1]++[4,1,1]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x564 : Both (rowsShape [4,4,4,3,1,1,1]) (six 7 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixNode37x299 sixAtom4_1_1x2_2_2 (by decide) sixMotion37x142
  exact E

private theorem sixNode37x565 : Both (rowsShape [10,7,6,3]) (six 9 6 6 3 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x564 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x566 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 7 7 4 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x565 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x173 : Both (rowsShape (finiteSourceRows 27)) (six 11 8 8 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x566 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x143 : ([3,3,3,1]++[3,1]).Perm [3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x567 : Both (rowsShape [3,3,3,3,1,1]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion37x143
  exact E

private theorem sixMotion37x144 : ([3,3,3,3,1,1]++[1]).Perm [3,3,3,3,1,1,1] ∨ ConjugateTable ([3,3,3,3,1,1]++[1]) [3,3,3,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x568 : Both (rowsShape [3,3,3,3,1,1,1]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1,1]) sixNode37x567 sixAtom1x1 (by decide) sixMotion37x144
  exact E

private theorem sixNode37x569 : Both (rowsShape [10,7,6]) (six 8 5 5 3 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x568 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x71
  exact E

private theorem sixNode37x570 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 7 7 5 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x569 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x174 : Both (rowsShape (finiteSourceRows 27)) (six 11 8 8 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x570 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x145 : ([3,3,2]++[2,1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2]++[2,1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x571 : Both (rowsShape [5,4,2]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion37x145
  exact E

private theorem sixMotion37x146 : ([5,4,2]++[1]).Perm [4,3,2,2,1] ∨ ConjugateTable ([5,4,2]++[1]) [4,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x572 : Both (rowsShape [4,3,2,2,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,2,2,1]) sixNode37x571 sixAtom1x1 (by decide) sixMotion37x146
  exact E

private theorem sixNode37x573 : Both (rowsShape [7,5,3,1]) (six 7 5 1 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x572 sixAtom3_1x2_2 (by decide) sixMotion37x115
  exact E

private theorem sixNode37x574 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 7 3 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x573 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x575 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 8 4 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x574 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x175 : Both (rowsShape (finiteSourceRows 27)) (six 11 9 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x575 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x147 : ([4,4,1,1]++[4,3]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,4,1,1]++[4,3]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x576 : Both (rowsShape [4,4,4,3,1,1]) (six 6 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_3x3_2_2 (by decide) sixMotion37x147
  exact E

private theorem sixNode37x577 : Both (rowsShape [4,4,4,3,3,3,1,1]) (six 8 6 6 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,3,1,1]) sixNode37x576 sixAtom3_3x2_2_2 (by decide) sixMotion37x119
  exact E

private theorem sixNode37x578 : Both (rowsShape [10,7,6,3]) (six 9 7 7 1 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x577 sixAtom2_1x1_1_1 (by decide) sixMotion37x111
  exact E

private theorem sixNode37x579 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 8 8 2 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x578 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x176 : Both (rowsShape (finiteSourceRows 27)) (six 11 9 9 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x579 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x580 : Both (rowsShape [7,5,5]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x4_3 (by decide) sixMotion37x51
  exact E

private theorem sixNode37x581 : Both (rowsShape [7,5,5,3,3,1,1]) (six 9 8 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x580 ⟨true,sixAtom3_3_1_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion37x52
  exact E

private theorem sixNode37x582 : Both (rowsShape [10,7,6,3,3,1,1]) (six 10 9 3 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x581 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x177 : Both (rowsShape (finiteSourceRows 27)) (six 11 10 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x582 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x148 : ([3,3,2,1]++[2]).Perm [3,3,2,2,1] ∨ ConjugateTable ([3,3,2,1]++[2]) [3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x583 : Both (rowsShape [3,3,2,2,1]) (six 6 1 1 1 1 1) := by
  have E := six_join (w:=[3,3,2,2,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom2x2 (by decide) sixMotion37x148
  exact E

private theorem sixNode37x584 : Both (rowsShape [7,5,3]) (six 8 3 1 1 1 1) := by
  have E := six_join (w:=[7,5,3]) sixNode37x583 sixAtom3_1x2_2 (by decide) sixMotion37x99
  exact E

private theorem sixNode37x585 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 5 3 3 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x584 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion37x8
  exact E

private theorem sixNode37x586 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 4 4 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x585 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x178 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x586 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x587 : Both (rowsShape [4,4,4,1]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion37x135
  exact E

private theorem sixNode37x588 : Both (rowsShape [7,5,5,3]) (six 9 4 2 2 2 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x587 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion37x140
  exact E

private theorem sixNode37x589 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 5 3 3 3 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x588 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x590 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 4 4 4 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x589 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x179 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x590 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x591 : Both (rowsShape [4,3,3,2,1]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixNode37x518 sixAtom1x1 (by decide) sixMotion37x133
  exact E

private theorem sixNode37x592 : Both (rowsShape [7,5,3,1]) (six 8 3 2 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x591 sixAtom2_1x1_1_1 (by decide) sixMotion37x61
  exact E

private theorem sixNode37x593 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 5 4 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x592 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x594 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 5 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x593 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x180 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x594 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x149 : ([4,4,4,1]++[1]).Perm [4,4,4,1,1] ∨ ConjugateTable ([4,4,4,1]++[1]) [4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x595 : Both (rowsShape [4,4,4,1,1]) (six 7 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,1,1]) sixNode37x530 sixAtom1x1 (by decide) sixMotion37x149
  exact E

private theorem sixMotion37x150 : ([4,4,4,1,1]++[3,3]).Perm [7,5,5,3] ∨ ConjugateTable ([4,4,4,1,1]++[3,3]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x596 : Both (rowsShape [7,5,5,3]) (six 9 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixNode37x595 sixAtom3_3x2_2_2 (by decide) sixMotion37x150
  exact E

private theorem sixNode37x597 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 5 5 2 2 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x596 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x20
  exact E

private theorem sixNode37x598 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 6 3 3 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x597 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x181 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 7 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x598 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x151 : ([3,3,3,1]++[3]).Perm [3,3,3,3,1] ∨ ConjugateTable ([3,3,3,1]++[3]) [3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x599 : Both (rowsShape [3,3,3,3,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion37x151
  exact E

private theorem sixMotion37x152 : ([3,3,3,3,1]++[3,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,3,1]++[3,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x600 : Both (rowsShape [7,5,5]) (six 8 3 3 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixNode37x599 sixAtom3_1x2_1_1 (by decide) sixMotion37x152
  exact E

private theorem sixNode37x601 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 5 5 3 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x600 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x52
  exact E

private theorem sixNode37x602 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 6 4 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x601 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x182 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 7 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x602 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x603 : Both (rowsShape [4,4,4,3,3]) (six 8 3 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4x5_1_1_1 (by decide) sixMotion37x101
  exact E

private theorem sixNode37x604 : Both (rowsShape [4,4,4,3,3,2,1]) (six 9 4 4 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,2,1]) sixNode37x603 sixAtom2_1x1_1_1 (by decide) sixMotion37x102
  exact E

private theorem sixNode37x605 : Both (rowsShape [10,7,6,3]) (six 10 5 5 3 2 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x604 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x15
  exact E

private theorem sixNode37x606 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 6 4 3 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x605 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x183 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 7 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x606 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x607 : Both (rowsShape [4,4,4,3,1,1]) (six 7 3 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_3x4_1_1_1 (by decide) sixMotion37x147
  exact E

private theorem sixMotion37x153 : ([4,4,4,3,1,1]++[1]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,4,4,3,1,1]++[1]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x608 : Both (rowsShape [4,4,4,3,1,1,1]) (six 8 3 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixNode37x607 sixAtom1x1 (by decide) sixMotion37x153
  exact E

private theorem sixNode37x609 : Both (rowsShape [10,7,6,3]) (six 10 5 5 4 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x608 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion37x42
  exact E

private theorem sixNode37x610 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 6 5 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x609 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x184 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 7 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x610 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x611 : Both (rowsShape [3,3,3,3,2,1]) (six 7 2 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion37x75
  exact E

private theorem sixNode37x612 : Both (rowsShape [10,7,6]) (six 9 4 4 4 1 1) := by
  have E := six_join (w:=[10,7,6]) sixNode37x611 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x76
  exact E

private theorem sixNode37x613 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 6 6 6 1 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x612 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion37x72
  exact E

private theorem sixPath37x185 : Both (rowsShape (finiteSourceRows 27)) (six 12 7 7 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x613 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x154 : ([4,4,2]++[1]).Perm [4,3,2,2] ∨ ConjugateTable ([4,4,2]++[1]) [4,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x614 : Both (rowsShape [4,3,2,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,2,2]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion37x154
  exact E

private theorem sixMotion37x155 : ([4,3,2,2]++[1]).Perm [4,3,2,2,1] ∨ ConjugateTable ([4,3,2,2]++[1]) [4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x615 : Both (rowsShape [4,3,2,2,1]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,2,2,1]) sixNode37x614 sixAtom1x1 (by decide) sixMotion37x155
  exact E

private theorem sixNode37x616 : Both (rowsShape [7,5,3,1]) (six 8 4 1 1 1 1) := by
  have E := six_join (w:=[7,5,3,1]) sixNode37x615 sixAtom3_1x2_2 (by decide) sixMotion37x115
  exact E

private theorem sixNode37x617 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 6 3 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x616 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion37x11
  exact E

private theorem sixNode37x618 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 7 4 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x617 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x186 : Both (rowsShape (finiteSourceRows 27)) (six 12 8 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x618 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x156 : ([3,3,3,1]++[1]).Perm [5,3,3] ∨ ConjugateTable ([3,3,3,1]++[1]) [5,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x619 : Both (rowsShape [5,3,3]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion37x156
  exact E

private theorem sixMotion37x157 : ([5,3,3]++[1]).Perm [5,3,3,1] ∨ ConjugateTable ([5,3,3]++[1]) [5,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x620 : Both (rowsShape [5,3,3,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3,1]) sixNode37x619 sixAtom1x1 (by decide) sixMotion37x157
  exact E

private theorem sixMotion37x158 : ([5,3,3,1]++[1]).Perm [5,3,3,1,1] ∨ ConjugateTable ([5,3,3,1]++[1]) [5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x621 : Both (rowsShape [5,3,3,1,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3,1,1]) sixNode37x620 sixAtom1x1 (by decide) sixMotion37x158
  exact E

private theorem sixMotion37x159 : ([5,3,3,1,1]++[3,3]).Perm [7,5,5,1,1] ∨ ConjugateTable ([5,3,3,1,1]++[3,3]) [7,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode37x622 : Both (rowsShape [7,5,5,1,1]) (six 8 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,5,1,1]) sixNode37x621 sixAtom3_3x2_2_2 (by decide) sixMotion37x159
  exact E

private theorem sixNode37x623 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 6 6 1 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x622 sixAtom3_3x2_2_2 (by decide) sixMotion37x108
  exact E

private theorem sixNode37x624 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 7 7 2 2 2) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x623 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x187 : Both (rowsShape (finiteSourceRows 27)) (six 12 8 8 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x624 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x160 : ([4,3,3]++[4,1]).Perm [4,4,3,3,1] ∨ ConjugateTable ([4,3,3]++[4,1]) [4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x625 : Both (rowsShape [4,4,3,3,1]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_1x3_1_1 (by decide) sixMotion37x160
  exact E

private theorem sixMotion37x161 : ([4,4,3,3,1]++[1]).Perm [4,4,3,3,1,1] ∨ ConjugateTable ([4,4,3,3,1]++[1]) [4,4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x626 : Both (rowsShape [4,4,3,3,1,1]) (six 7 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,3,1,1]) sixNode37x625 sixAtom1x1 (by decide) sixMotion37x161
  exact E

private theorem sixNode37x627 : Both (rowsShape [4,4,4,3,3,3,1,1]) (six 9 5 5 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,3,1,1]) sixNode37x626 sixAtom4_3x2_2_2_1 (by decide) sixMotion37x110
  exact E

private theorem sixNode37x628 : Both (rowsShape [10,7,6,3]) (six 10 6 6 2 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x627 sixAtom2_1x1_1_1 (by decide) sixMotion37x111
  exact E

private theorem sixNode37x629 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 7 7 3 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x628 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x188 : Both (rowsShape (finiteSourceRows 27)) (six 12 8 8 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x629 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x630 : Both (rowsShape [3,3,3,3,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion37x151
  exact E

private theorem sixNode37x631 : Both (rowsShape [7,5,5]) (six 8 5 1 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixNode37x630 sixAtom3_1x2_2 (by decide) sixMotion37x152
  exact E

private theorem sixNode37x632 : Both (rowsShape [7,5,5,3,3,1,1]) (six 10 7 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x631 ⟨true,sixAtom3_3_1_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion37x52
  exact E

private theorem sixNode37x633 : Both (rowsShape [10,7,6,3,3,1,1]) (six 11 8 3 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x632 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x189 : Both (rowsShape (finiteSourceRows 27)) (six 12 9 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x633 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixNode37x634 : Both (rowsShape [3,3,3,3,1]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion37x151
  exact E

private theorem sixNode37x635 : Both (rowsShape [7,5,5]) (six 9 4 1 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixNode37x634 sixAtom3_1x2_2 (by decide) sixMotion37x152
  exact E

private theorem sixNode37x636 : Both (rowsShape [7,5,5,3,3,1,1]) (six 11 6 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode37x635 ⟨true,sixAtom3_3_1_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion37x52
  exact E

private theorem sixNode37x637 : Both (rowsShape [10,7,6,3,3,1,1]) (six 12 7 3 3 3 3) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x636 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x9
  exact E

private theorem sixPath37x190 : Both (rowsShape (finiteSourceRows 27)) (six 13 8 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x637 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

private theorem sixMotion37x162 : ([4,4,4,1]++[3,1]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,4,4,1]++[3,1]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode37x638 : Both (rowsShape [4,4,4,3,1,1]) (six 8 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixNode37x530 sixAtom3_1x2_1_1 (by decide) sixMotion37x162
  exact E

private theorem sixNode37x639 : Both (rowsShape [4,4,4,3,3,3,1,1]) (six 10 5 5 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,3,1,1]) sixNode37x638 sixAtom3_3x2_2_2 (by decide) sixMotion37x119
  exact E

private theorem sixNode37x640 : Both (rowsShape [10,7,6,3]) (six 11 6 6 1 1 1) := by
  have E := six_join (w:=[10,7,6,3]) sixNode37x639 sixAtom2_1x1_1_1 (by decide) sixMotion37x111
  exact E

private theorem sixNode37x641 : Both (rowsShape [10,7,6,3,3,1,1]) (six 12 7 7 2 2 1) := by
  have E := six_join (w:=[10,7,6,3,3,1,1]) sixNode37x640 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion37x16
  exact E

private theorem sixPath37x191 : Both (rowsShape (finiteSourceRows 27)) (six 13 8 8 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 27)) sixNode37x641 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion37x3
  exact E

theorem sixEx37_valid : ∀ x ∈ sixEx37, SixLabel.valid 27 x := by
  simp only [sixEx37,List.forall_mem_cons]
  exact ⟨sixPath37x0,
    sixPath37x1,
    sixPath37x2,
    sixPath37x3,
    sixPath37x4,
    sixPath37x5,
    sixPath37x6,
    sixPath37x7,
    sixPath37x8,
    sixPath37x9,
    sixPath37x10,
    sixPath37x11,
    sixPath37x12,
    sixPath37x13,
    sixPath37x14,
    sixPath37x15,
    sixPath37x16,
    sixPath37x17,
    sixPath37x18,
    sixPath37x19,
    sixPath37x20,
    sixPath37x21,
    sixPath37x22,
    sixPath37x23,
    sixPath37x24,
    sixPath37x25,
    sixPath37x26,
    sixPath37x27,
    sixPath37x28,
    sixPath37x29,
    sixPath37x30,
    sixPath37x31,
    sixPath37x32,
    sixPath37x33,
    sixPath37x34,
    sixPath37x35,
    sixPath37x36,
    sixPath37x37,
    sixPath37x38,
    sixPath37x39,
    sixPath37x40,
    sixPath37x41,
    sixPath37x42,
    sixPath37x43,
    sixPath37x44,
    sixPath37x45,
    sixPath37x46,
    sixPath37x47,
    sixPath37x48,
    sixPath37x49,
    sixPath37x50,
    sixPath37x51,
    sixPath37x52,
    sixPath37x53,
    sixPath37x54,
    sixPath37x55,
    sixPath37x56,
    sixPath37x57,
    sixPath37x58,
    sixPath37x59,
    sixPath37x60,
    sixPath37x61,
    sixPath37x62,
    sixPath37x63,
    sixPath37x64,
    sixPath37x65,
    sixPath37x66,
    sixPath37x67,
    sixPath37x68,
    sixPath37x69,
    sixPath37x70,
    sixPath37x71,
    sixPath37x72,
    sixPath37x73,
    sixPath37x74,
    sixPath37x75,
    sixPath37x76,
    sixPath37x77,
    sixPath37x78,
    sixPath37x79,
    sixPath37x80,
    sixPath37x81,
    sixPath37x82,
    sixPath37x83,
    sixPath37x84,
    sixPath37x85,
    sixPath37x86,
    sixPath37x87,
    sixPath37x88,
    sixPath37x89,
    sixPath37x90,
    sixPath37x91,
    sixPath37x92,
    sixPath37x93,
    sixPath37x94,
    sixPath37x95,
    sixPath37x96,
    sixPath37x97,
    sixPath37x98,
    sixPath37x99,
    sixPath37x100,
    sixPath37x101,
    sixPath37x102,
    sixPath37x103,
    sixPath37x104,
    sixPath37x105,
    sixPath37x106,
    sixPath37x107,
    sixPath37x108,
    sixPath37x109,
    sixPath37x110,
    sixPath37x111,
    sixPath37x112,
    sixPath37x113,
    sixPath37x114,
    sixPath37x115,
    sixPath37x116,
    sixPath37x117,
    sixPath37x118,
    sixPath37x119,
    sixPath37x120,
    sixPath37x121,
    sixPath37x122,
    sixPath37x123,
    sixPath37x124,
    sixPath37x125,
    sixPath37x126,
    sixPath37x127,
    sixPath37x128,
    sixPath37x129,
    sixPath37x130,
    sixPath37x131,
    sixPath37x132,
    sixPath37x133,
    sixPath37x134,
    sixPath37x135,
    sixPath37x136,
    sixPath37x137,
    sixPath37x138,
    sixPath37x139,
    sixPath37x140,
    sixPath37x141,
    sixPath37x142,
    sixPath37x143,
    sixPath37x144,
    sixPath37x145,
    sixPath37x146,
    sixPath37x147,
    sixPath37x148,
    sixPath37x149,
    sixPath37x150,
    sixPath37x151,
    sixPath37x152,
    sixPath37x153,
    sixPath37x154,
    sixPath37x155,
    sixPath37x156,
    sixPath37x157,
    sixPath37x158,
    sixPath37x159,
    sixPath37x160,
    sixPath37x161,
    sixPath37x162,
    sixPath37x163,
    sixPath37x164,
    sixPath37x165,
    sixPath37x166,
    sixPath37x167,
    sixPath37x168,
    sixPath37x169,
    sixPath37x170,
    sixPath37x171,
    sixPath37x172,
    sixPath37x173,
    sixPath37x174,
    sixPath37x175,
    sixPath37x176,
    sixPath37x177,
    sixPath37x178,
    sixPath37x179,
    sixPath37x180,
    sixPath37x181,
    sixPath37x182,
    sixPath37x183,
    sixPath37x184,
    sixPath37x185,
    sixPath37x186,
    sixPath37x187,
    sixPath37x188,
    sixPath37x189,
    sixPath37x190,
    sixPath37x191,by simp⟩

#print axioms sixEx37_valid
end
end KiwiLean.S0047.FiniteCore
