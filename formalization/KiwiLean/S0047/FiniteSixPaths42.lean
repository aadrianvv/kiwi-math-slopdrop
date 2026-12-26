import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion40
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Low
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 42. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion42x0 : ([4,3,2,2,1]++[3,3,3,2,1]).Perm [10,8,5,1] ∨ ConjugateTable ([4,3,2,2,1]++[3,3,3,2,1]) [10,8,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x0 : Both (rowsShape [10,8,5,1]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[10,8,5,1]) sixAtom4_3_2_2_1x2_2_2_2_2_2 sixAtom3_3_3_2_1x2_2_2_2_2_2 (by decide) sixMotion42x0
  exact E

private theorem sixMotion42x1 : ([10,8,5,1]++[6,4,2]).Perm [10,8,6,5,4,2,1] ∨ ConjugateTable ([10,8,5,1]++[6,4,2]) [10,8,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x1 : Both (rowsShape [10,8,6,5,4,2,1]) (six 6 6 6 6 6 6) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x0 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion42x1
  exact E

private theorem sixMotion42x2 : ([10,8,6,5,4,2,1]++[3,2,1]).Perm (finiteSourceRows 32) ∨ ConjugateTable ([10,8,6,5,4,2,1]++[3,2,1]) (finiteSourceRows 32) :=
  by decide +kernel

private theorem sixPath42x0 : Both (rowsShape (finiteSourceRows 32)) (six 7 7 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x3 : ([4,3,3,2]++[3,2,1]).Perm [7,6,4,1] ∨ ConjugateTable ([4,3,3,2]++[3,2,1]) [7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x2 : Both (rowsShape [7,6,4,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[7,6,4,1]) sixAtom4_3_3_2x3_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x3
  exact E

private theorem sixMotion42x4 : ([7,6,4,1]++[5,5,2]).Perm [7,6,5,5,4,2,1] ∨ ConjugateTable ([7,6,4,1]++[5,5,2]) [7,6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x3 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 5 5 5 5 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x2 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion42x4
  exact E

private theorem sixMotion42x5 : ([7,6,5,5,4,2,1]++[3,2,1]).Perm [10,8,6,5,4,2,1] ∨ ConjugateTable ([7,6,5,5,4,2,1]++[3,2,1]) [10,8,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x4 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 6 6 6 6 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x1 : Both (rowsShape (finiteSourceRows 32)) (six 8 7 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x6 : ([3,3,3,3]++[3,2,1]).Perm [7,6,5] ∨ ConjugateTable ([3,3,3,3]++[3,2,1]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x5 : Both (rowsShape [7,6,5]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_3x3_3_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x6
  exact E

private theorem sixMotion42x7 : ([7,6,5]++[5,4,2,1]).Perm [7,6,5,5,4,2,1] ∨ ConjugateTable ([7,6,5]++[5,4,2,1]) [7,6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x6 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 5 5 4 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x5 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion42x7
  exact E

private theorem sixNode42x7 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 6 6 5 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x2 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x8 : ([3,3,2]++[4,3,3,1]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,2]++[4,3,3,1]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x8 : Both (rowsShape [7,6,5,1]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom4_3_3_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x8
  exact E

private theorem sixMotion42x9 : ([7,6,5,1]++[5,4,2]).Perm [7,6,5,5,4,2,1] ∨ ConjugateTable ([7,6,5,1]++[5,4,2]) [7,6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x9 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 5 5 5 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x8 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x10 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 6 6 6 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x3 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x10 : ([3,3,2,1]++[3,3,3]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x11 : Both (rowsShape [7,6,5]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion42x10
  exact E

private theorem sixNode42x12 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 6 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x11 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion42x7
  exact E

private theorem sixNode42x13 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 7 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x4 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 8 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x11 : ([3,3,2,1]++[4,3,3]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,2,1]++[4,3,3]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x14 : Both (rowsShape [7,6,5,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion42x11
  exact E

private theorem sixNode42x15 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 6 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x14 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x16 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 7 6 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x5 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 8 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x17 : Both (rowsShape [7,6,5,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion42x11
  exact E

private theorem sixNode42x18 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 6 5 5 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x17 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x19 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 7 6 6 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x6 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 8 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x12 : ([4,3,2,1]++[4,3,3]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,3]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x20 : Both (rowsShape [7,6,5,2]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion42x12
  exact E

private theorem sixMotion42x13 : ([7,6,5,2]++[5,4,1]).Perm [7,6,5,5,4,2,1] ∨ ConjugateTable ([7,6,5,2]++[5,4,1]) [7,6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x21 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x20 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x22 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 7 7 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x7 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 8 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x23 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 6 6 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x20 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x24 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 7 7 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x8 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 8 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x25 : Both (rowsShape [7,6,5,2]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion42x12
  exact E

private theorem sixNode42x26 : Both (rowsShape [7,6,5,5,4,2,1]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x25 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x27 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 7 7 6 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x9 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 8 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x14 : ([4,3,2,2]++[4,3,3]).Perm [7,7,5,2] ∨ ConjugateTable ([4,3,2,2]++[4,3,3]) [7,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x28 : Both (rowsShape [7,7,5,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[7,7,5,2]) sixAtom4_3_2_2x2_2_2_2_2_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion42x14
  exact E

private theorem sixMotion42x15 : ([7,7,5,2]++[5,4,1]).Perm [7,6,5,5,4,2,2] ∨ ConjugateTable ([7,7,5,2]++[5,4,1]) [7,6,5,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x29 : Both (rowsShape [7,6,5,5,4,2,2]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,2]) sixNode42x28 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x15
  exact E

private theorem sixMotion42x16 : ([7,6,5,5,4,2,2]++[3,1,1]).Perm [10,8,6,5,4,2,1] ∨ ConjugateTable ([7,6,5,5,4,2,2]++[3,1,1]) [10,8,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x30 : Both (rowsShape [10,8,6,5,4,2,1]) (six 7 7 7 7 7 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x29 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion42x16
  exact E

private theorem sixPath42x10 : Both (rowsShape (finiteSourceRows 32)) (six 8 8 8 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x17 : ([3,3,3,2]++[3,3,1]).Perm [7,6,5] ∨ ConjugateTable ([3,3,3,2]++[3,3,1]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x31 : Both (rowsShape [7,6,5]) (six 5 3 3 3 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_2x3_2_2_2_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion42x17
  exact E

private theorem sixNode42x32 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 5 5 5 4 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x31 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion42x7
  exact E

private theorem sixNode42x33 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 6 6 6 5 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x11 : Both (rowsShape (finiteSourceRows 32)) (six 9 7 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x18 : ([4,3,3,1]++[3,3,2]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,2]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x34 : Both (rowsShape [7,6,5,1]) (six 5 3 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_2x3_1_1_1_1_1 (by decide) sixMotion42x18
  exact E

private theorem sixNode42x35 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 5 5 5 5 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x34 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x36 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 6 6 6 6 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x12 : Both (rowsShape (finiteSourceRows 32)) (six 9 7 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x37 : Both (rowsShape [7,6,5]) (six 5 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_3x4_3_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x6
  exact E

private theorem sixNode42x38 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 5 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x37 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion42x7
  exact E

private theorem sixNode42x39 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 6 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x13 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x40 : Both (rowsShape [7,6,5,1]) (six 5 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion42x11
  exact E

private theorem sixNode42x41 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 5 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x40 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x42 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 6 6 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x14 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x43 : Both (rowsShape [7,6,5,1]) (six 5 4 3 3 3 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion42x11
  exact E

private theorem sixNode42x44 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 5 5 5 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x43 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x45 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 6 6 6 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x15 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x19 : ([3,3,3,1]++[4,3,2]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,3,1]++[4,3,2]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x46 : Both (rowsShape [7,6,5,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x19
  exact E

private theorem sixNode42x47 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 6 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x46 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x48 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 7 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x16 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x20 : ([4,3,3]++[4,3,2,1]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,3]++[4,3,2,1]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x49 : Both (rowsShape [7,6,5,2]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x3_2_2_1_1_1 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion42x20
  exact E

private theorem sixNode42x50 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 6 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x49 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x51 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 7 6 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x17 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x52 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 6 5 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x49 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x53 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 7 6 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x18 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x54 : Both (rowsShape [7,6,5,2]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion42x20
  exact E

private theorem sixNode42x55 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x54 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x56 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 7 6 6 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x19 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x57 : Both (rowsShape [7,6,5,2]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x3_2_2_2_1 (by decide) sixMotion42x12
  exact E

private theorem sixNode42x58 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 6 6 3 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x57 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x59 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 7 7 4 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x20 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 8 5 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x60 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 6 6 6 4 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x57 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x61 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 7 7 5 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x21 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 8 6 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x21 : ([4,3,2,1]++[3,2,1]).Perm [4,3,3,2,2,1,1] ∨ ConjugateTable ([4,3,2,1]++[3,2,1]) [4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x62 : Both (rowsShape [4,3,3,2,2,1,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[4,3,3,2,2,1,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2_1x2_1_1_1_1 (by decide) sixMotion42x21
  exact E

private theorem sixMotion42x22 : ([4,3,3,2,2,1,1]++[4,3,3]).Perm [10,8,6,2] ∨ ConjugateTable ([4,3,3,2,2,1,1]++[4,3,3]) [10,8,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x63 : Both (rowsShape [10,8,6,2]) (six 6 5 5 5 4 1) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x62 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion42x22
  exact E

private theorem sixMotion42x23 : ([10,8,6,2]++[5,4,1]).Perm [10,8,6,5,4,2,1] ∨ ConjugateTable ([10,8,6,2]++[5,4,1]) [10,8,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x64 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 7 7 7 6 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x63 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x22 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 8 7 2) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x24 : ([7,7,5,2]++[5,4,2]).Perm [7,7,5,5,4,2,2] ∨ ConjugateTable ([7,7,5,2]++[5,4,2]) [7,7,5,5,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x65 : Both (rowsShape [7,7,5,5,4,2,2]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[7,7,5,5,4,2,2]) sixNode42x28 sixAtom5_4_2x3_2_2_2_2 (by decide) sixMotion42x24
  exact E

private theorem sixMotion42x25 : ([7,7,5,5,4,2,2]++[3,1,1]).Perm [10,8,6,5,4,2,2] ∨ ConjugateTable ([7,7,5,5,4,2,2]++[3,1,1]) [10,8,6,5,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x66 : Both (rowsShape [10,8,6,5,4,2,2]) (six 8 7 7 7 7 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,2]) sixNode42x65 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion42x25
  exact E

private theorem sixMotion42x26 : ([10,8,6,5,4,2,2]++[3,1,1]).Perm (finiteSourceRows 32) ∨ ConjugateTable ([10,8,6,5,4,2,2]++[3,1,1]) (finiteSourceRows 32) :=
  by decide +kernel

private theorem sixPath42x23 : Both (rowsShape (finiteSourceRows 32)) (six 9 8 8 8 8 1) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x66 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion42x26
  exact E

private theorem sixNode42x67 : Both (rowsShape [7,6,5]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_3x4_4_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x6
  exact E

private theorem sixNode42x68 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 4 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x67 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion42x7
  exact E

private theorem sixNode42x69 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 5 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x24 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x69 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x70 : Both (rowsShape [7,6,5,1]) (six 5 5 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x19
  exact E

private theorem sixNode42x71 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 5 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x70 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x72 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 6 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x25 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x73 : Both (rowsShape [7,6,5,2]) (six 5 5 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x3_3_1_1_1_1 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion42x20
  exact E

private theorem sixNode42x74 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x73 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x75 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 6 6 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x26 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x76 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 5 5 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x73 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x77 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 6 6 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x27 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x77 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x78 : Both (rowsShape [7,6,5,2]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion42x20
  exact E

private theorem sixNode42x79 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 5 5 5 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x78 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x80 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 6 6 6 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x28 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x27 : ([3,3,2]++[4,4,1]).Perm [4,4,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[4,4,1]) [4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x81 : Both (rowsShape [4,4,3,3,2,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[4,4,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion42x27
  exact E

private theorem sixMotion42x28 : ([4,4,3,3,2,1]++[3,3,2,1]).Perm [10,8,6,2] ∨ ConjugateTable ([4,4,3,3,2,1]++[3,3,2,1]) [10,8,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x82 : Both (rowsShape [10,8,6,2]) (six 6 6 5 3 3 3) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x81 ⟨true,sixAtom3_3_2_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x28
  exact E

private theorem sixNode42x83 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x82 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x29 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x84 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x82 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x30 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x85 : Both (rowsShape [7,6,5,2]) (six 5 5 4 3 2 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_2_1_1 (by decide) sixMotion42x12
  exact E

private theorem sixNode42x86 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 6 5 3 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x85 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x87 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 6 4 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x31 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x88 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 6 5 4 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x85 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x89 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 6 5 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x32 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x29 : ([3,3,2]++[3,3,2]).Perm [3,3,3,3,2,2] ∨ ConjugateTable ([3,3,2]++[3,3,2]) [3,3,3,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x90 : Both (rowsShape [3,3,3,3,2,2]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion42x29
  exact E

private theorem sixMotion42x30 : ([3,3,3,3,2,2]++[4,4,1,1]).Perm [10,8,6,2] ∨ ConjugateTable ([3,3,3,3,2,2]++[4,4,1,1]) [10,8,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x91 : Both (rowsShape [10,8,6,2]) (six 6 6 5 4 4 1) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x90 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion42x30
  exact E

private theorem sixNode42x92 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x91 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x33 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x93 : Both (rowsShape [7,6,5,2]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_2_2 (by decide) sixMotion42x12
  exact E

private theorem sixNode42x94 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 6 6 2 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x93 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x95 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 7 3 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x34 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 8 4 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x96 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 6 6 3 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x93 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x97 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 7 4 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x35 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 8 5 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x97 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x98 : Both (rowsShape [3,3,3,3,2,2]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion42x29
  exact E

private theorem sixNode42x99 : Both (rowsShape [10,8,6,2]) (six 6 6 5 5 3 1) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x98 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion42x30
  exact E

private theorem sixNode42x100 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 7 7 5 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x99 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x36 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 8 6 2) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x31 : ([4,3,1]++[4,4,1]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[4,4,1]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x101 : Both (rowsShape [4,4,4,3,1,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion42x31
  exact E

private theorem sixMotion42x32 : ([4,4,4,3,1,1]++[4,2,2,2]).Perm [10,8,5,4] ∨ ConjugateTable ([4,4,4,3,1,1]++[4,2,2,2]) [10,8,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x102 : Both (rowsShape [10,8,5,4]) (six 6 6 5 5 4 1) := by
  have E := six_join (w:=[10,8,5,4]) sixNode42x101 sixAtom4_2_2_2x2_2_2_2_2 (by decide) sixMotion42x32
  exact E

private theorem sixMotion42x33 : ([10,8,5,4]++[6,2,2]).Perm [10,8,6,5,4,2,2] ∨ ConjugateTable ([10,8,5,4]++[6,2,2]) [10,8,6,5,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x103 : Both (rowsShape [10,8,6,5,4,2,2]) (six 8 8 7 7 6 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,2]) sixNode42x102 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion42x33
  exact E

private theorem sixPath42x37 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 8 8 7 1) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x103 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion42x26
  exact E

private theorem sixMotion42x34 : ([7,6,5]++[4,3,2]).Perm [7,6,5,4,3,2] ∨ ConjugateTable ([7,6,5]++[4,3,2]) [7,6,5,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x104 : Both (rowsShape [7,6,5,4,3,2]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[7,6,5,4,3,2]) sixNode42x11 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x34
  exact E

private theorem sixMotion42x35 : ([7,6,5,4,3,2]++[5,2,1,1]).Perm [10,8,6,5,4,2,1] ∨ ConjugateTable ([7,6,5,4,3,2]++[5,2,1,1]) [10,8,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x105 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x104 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x35
  exact E

private theorem sixPath42x38 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x105 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x36 : ([4,3,2]++[4,3,1]).Perm [4,4,3,3,2,1] ∨ ConjugateTable ([4,3,2]++[4,3,1]) [4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x106 : Both (rowsShape [4,4,3,3,2,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[4,4,3,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion42x36
  exact E

private theorem sixNode42x107 : Both (rowsShape [10,8,6,2]) (six 6 6 6 3 3 2) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x106 ⟨true,sixAtom3_3_2_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x28
  exact E

private theorem sixNode42x108 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x107 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x39 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x109 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 5 5 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x107 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x40 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x110 : Both (rowsShape [7,6,5,2]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x3_3_3_1 (by decide) sixMotion42x12
  exact E

private theorem sixNode42x111 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 7 5 2 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x110 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x112 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 6 3 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x41 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x113 : Both (rowsShape [7,6,5,5,4,2,1]) (six 7 7 7 5 3 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x110 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x114 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 6 4 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x42 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x114 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x37 : ([3,3,2,1]++[3,3,1]).Perm [3,3,3,3,2,1,1] ∨ ConjugateTable ([3,3,2,1]++[3,3,1]) [3,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x115 : Both (rowsShape [3,3,3,3,2,1,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion42x37
  exact E

private theorem sixMotion42x38 : ([3,3,3,3,2,1,1]++[4,4,2]).Perm [10,8,6,2] ∨ ConjugateTable ([3,3,3,3,2,1,1]++[4,4,2]) [10,8,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x116 : Both (rowsShape [10,8,6,2]) (six 6 6 6 4 3 1) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x115 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion42x38
  exact E

private theorem sixNode42x117 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 6 5 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x116 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x43 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x117 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x39 : ([4,3,2]++[4,2,2]).Perm [4,4,3,2,2,2] ∨ ConjugateTable ([4,3,2]++[4,2,2]) [4,4,3,2,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x118 : Both (rowsShape [4,4,3,2,2,2]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[4,4,3,2,2,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion42x39
  exact E

private theorem sixMotion42x40 : ([4,4,3,2,2,2]++[4,4,1,1]).Perm [10,8,5,4] ∨ ConjugateTable ([4,4,3,2,2,2]++[4,4,1,1]) [10,8,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x119 : Both (rowsShape [10,8,5,4]) (six 6 6 6 4 4 1) := by
  have E := six_join (w:=[10,8,5,4]) sixNode42x118 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion42x40
  exact E

private theorem sixNode42x120 : Both (rowsShape [10,8,6,5,4,2,2]) (six 8 8 8 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,2]) sixNode42x119 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion42x33
  exact E

private theorem sixPath42x44 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x120 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion42x26
  exact E

private theorem sixNode42x121 : Both (rowsShape [4,4,3,3,2,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion42x36
  exact E

private theorem sixNode42x122 : Both (rowsShape [10,8,6,2]) (six 6 6 6 5 2 1) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x121 sixAtom3_3_2_1x2_2_2_2_1 (by decide) sixMotion42x28
  exact E

private theorem sixNode42x123 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 7 3 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x122 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x45 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 8 4 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x124 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 7 4 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x122 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x46 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 8 5 2) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x124 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x41 : ([4,3,1,1]++[4,4]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1,1]++[4,4]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x125 : Both (rowsShape [4,4,4,3,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion42x41
  exact E

private theorem sixNode42x126 : Both (rowsShape [10,8,5,4]) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=[10,8,5,4]) sixNode42x125 sixAtom4_2_2_2x2_2_2_2_2 (by decide) sixMotion42x32
  exact E

private theorem sixNode42x127 : Both (rowsShape [10,8,6,5,4,2,2]) (six 8 8 8 7 5 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,2]) sixNode42x126 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion42x33
  exact E

private theorem sixPath42x47 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 8 6 1) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x127 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion42x26
  exact E

private theorem sixMotion42x42 : ([4,3,2,1]++[4,3,1]).Perm [4,4,3,3,2,1,1] ∨ ConjugateTable ([4,3,2,1]++[4,3,1]) [4,4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x128 : Both (rowsShape [4,4,3,3,2,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,3,3,2,1,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion42x42
  exact E

private theorem sixMotion42x43 : ([4,4,3,3,2,1,1]++[3,3,2]).Perm [10,8,6,2] ∨ ConjugateTable ([4,4,3,3,2,1,1]++[3,3,2]) [10,8,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x129 : Both (rowsShape [10,8,6,2]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[10,8,6,2]) sixNode42x128 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion42x43
  exact E

private theorem sixNode42x130 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 8 2 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x129 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x48 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 9 3 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x131 : Both (rowsShape [10,8,6,5,4,2,1]) (six 8 8 8 8 3 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x129 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x23
  exact E

private theorem sixPath42x49 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 9 4 2) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x44 : ([4,3,2,1]++[4,4]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x132 : Both (rowsShape [4,4,4,3,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion42x44
  exact E

private theorem sixMotion42x45 : ([4,4,4,3,2,1]++[4,2,2,1]).Perm [10,8,5,4] ∨ ConjugateTable ([4,4,4,3,2,1]++[4,2,2,1]) [10,8,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x133 : Both (rowsShape [10,8,5,4]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[10,8,5,4]) sixNode42x132 sixAtom4_2_2_1x2_2_2_2_1 (by decide) sixMotion42x45
  exact E

private theorem sixNode42x134 : Both (rowsShape [10,8,6,5,4,2,2]) (six 8 8 8 8 4 1) := by
  have E := six_join (w:=[10,8,6,5,4,2,2]) sixNode42x133 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion42x33
  exact E

private theorem sixPath42x50 : Both (rowsShape (finiteSourceRows 32)) (six 9 9 9 9 5 1) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x134 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion42x26
  exact E

private theorem sixNode42x135 : Both (rowsShape [7,6,5]) (six 6 3 3 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion42x10
  exact E

private theorem sixNode42x136 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 5 5 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x135 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion42x7
  exact E

private theorem sixNode42x137 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 6 6 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x51 : Both (rowsShape (finiteSourceRows 32)) (six 10 7 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x137 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x138 : Both (rowsShape [7,6,5,1]) (six 6 3 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion42x11
  exact E

private theorem sixNode42x139 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 5 5 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x138 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x140 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 6 6 6 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x52 : Both (rowsShape (finiteSourceRows 32)) (six 10 7 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x140 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x141 : Both (rowsShape [7,6,5,1]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion42x11
  exact E

private theorem sixNode42x142 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 5 5 5 5 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x141 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x143 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 6 6 6 6 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x142 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x53 : Both (rowsShape (finiteSourceRows 32)) (six 10 7 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x46 : ([3,3,3,1]++[3,3,2]).Perm [7,6,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,2]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x144 : Both (rowsShape [7,6,5]) (six 6 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_1x4_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion42x46
  exact E

private theorem sixNode42x145 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 6 4 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x144 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion42x7
  exact E

private theorem sixNode42x146 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 7 5 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x54 : Both (rowsShape (finiteSourceRows 32)) (six 10 8 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x147 : Both (rowsShape [7,6,5,1]) (six 6 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x4_2_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x19
  exact E

private theorem sixNode42x148 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 6 5 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x147 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x149 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 7 6 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x55 : Both (rowsShape (finiteSourceRows 32)) (six 10 8 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x149 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x150 : Both (rowsShape [7,6,5,2]) (six 6 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x4_2_1_1_1_1 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion42x20
  exact E

private theorem sixNode42x151 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 6 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x150 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x152 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 7 6 6 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x56 : Both (rowsShape (finiteSourceRows 32)) (six 10 8 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x153 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 6 5 5 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x150 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x154 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 7 6 6 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x153 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x57 : Both (rowsShape (finiteSourceRows 32)) (six 10 8 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x154 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x155 : Both (rowsShape [7,6,5,2]) (six 6 4 3 3 3 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion42x20
  exact E

private theorem sixNode42x156 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 6 5 5 5 1) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x155 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x157 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 7 6 6 6 2) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x58 : Both (rowsShape (finiteSourceRows 32)) (six 10 8 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x157 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x47 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x158 : Both (rowsShape [4,3,3,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion42x47
  exact E

private theorem sixMotion42x48 : ([4,3,3,1]++[4,3,2]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,3,1]++[4,3,2]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x159 : Both (rowsShape [7,6,5,2]) (six 6 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixNode42x158 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x48
  exact E

private theorem sixNode42x160 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 6 6 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x159 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x161 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 7 7 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x160 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x59 : Both (rowsShape (finiteSourceRows 32)) (six 10 8 8 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x162 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 6 6 4 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x159 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x163 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 7 7 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x60 : Both (rowsShape (finiteSourceRows 32)) (six 10 8 8 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x163 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x164 : Both (rowsShape [7,6,5,1]) (six 6 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom4_3_3_1x4_3_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion42x18
  exact E

private theorem sixNode42x165 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 7 4 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x164 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x166 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 8 5 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x61 : Both (rowsShape (finiteSourceRows 32)) (six 10 9 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x166 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x167 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion42x47
  exact E

private theorem sixNode42x168 : Both (rowsShape [7,6,5,2]) (six 6 5 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixNode42x167 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x48
  exact E

private theorem sixNode42x169 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 7 5 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x168 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x170 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 8 6 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x169 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x62 : Both (rowsShape (finiteSourceRows 32)) (six 10 9 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x171 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 7 5 4 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x168 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x172 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 8 6 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x63 : Both (rowsShape (finiteSourceRows 32)) (six 10 9 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x172 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x173 : Both (rowsShape [7,6,5,4,3,2]) (six 7 6 5 3 3 3) := by
  have E := six_join (w:=[7,6,5,4,3,2]) sixNode42x37 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x34
  exact E

private theorem sixNode42x174 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 8 7 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x173 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x35
  exact E

private theorem sixPath42x64 : Both (rowsShape (finiteSourceRows 32)) (six 10 9 8 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x175 : Both (rowsShape [7,6,5,2]) (six 6 6 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_3x3_3_1_1_1_1 ⟨true,sixAtom4_3_2_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion42x20
  exact E

private theorem sixNode42x176 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 8 4 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x175 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x177 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 9 5 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x176 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x65 : Both (rowsShape (finiteSourceRows 32)) (six 10 10 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x177 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x178 : Both (rowsShape [7,6,5,5,4,2,1]) (six 8 8 4 4 4 2) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x175 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x179 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 9 5 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x178 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x66 : Both (rowsShape (finiteSourceRows 32)) (six 10 10 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x179 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x180 : Both (rowsShape [7,6,5,4,3,2]) (six 7 7 4 3 3 3) := by
  have E := six_join (w:=[7,6,5,4,3,2]) sixNode42x67 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x34
  exact E

private theorem sixNode42x181 : Both (rowsShape [10,8,6,5,4,2,1]) (six 9 9 6 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x180 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x35
  exact E

private theorem sixPath42x67 : Both (rowsShape (finiteSourceRows 32)) (six 10 10 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x49 : ([4,3,3]++[3]).Perm [4,3,3,3] ∨ ConjugateTable ([4,3,3]++[3]) [4,3,3,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x182 : Both (rowsShape [4,3,3,3]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion42x49
  exact E

private theorem sixMotion42x50 : ([4,3,3,3]++[3,2,1]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,3,3]++[3,2,1]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x183 : Both (rowsShape [7,6,5,1]) (six 7 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixNode42x182 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x50
  exact E

private theorem sixNode42x184 : Both (rowsShape [7,6,5,5,4,2,1]) (six 9 6 4 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x183 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion42x9
  exact E

private theorem sixNode42x185 : Both (rowsShape [10,8,6,5,4,2,1]) (six 10 7 5 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x184 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x68 : Both (rowsShape (finiteSourceRows 32)) (six 11 8 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x185 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x51 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x186 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion42x51
  exact E

private theorem sixMotion42x52 : ([3,3,3,2]++[4,4,1]).Perm [7,6,5,2] ∨ ConjugateTable ([3,3,3,2]++[4,4,1]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x187 : Both (rowsShape [7,6,5,2]) (six 7 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixNode42x186 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion42x52
  exact E

private theorem sixNode42x188 : Both (rowsShape [7,6,5,5,4,2,1]) (six 9 6 5 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x187 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x189 : Both (rowsShape [10,8,6,5,4,2,1]) (six 10 7 6 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x188 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x69 : Both (rowsShape (finiteSourceRows 32)) (six 11 8 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x189 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x53 : ([4,3,3]++[4,3,2]).Perm [6,6,5,2] ∨ ConjugateTable ([4,3,3]++[4,3,2]) [6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x190 : Both (rowsShape [6,6,5,2]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_3x3_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion42x53
  exact E

private theorem sixMotion42x54 : ([6,6,5,2]++[5,4,1]).Perm [7,6,5,5,4,2] ∨ ConjugateTable ([6,6,5,2]++[5,4,1]) [7,6,5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x191 : Both (rowsShape [7,6,5,5,4,2]) (six 8 6 6 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2]) sixNode42x190 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion42x54
  exact E

private theorem sixMotion42x55 : ([7,6,5,5,4,2]++[1]).Perm [7,6,5,5,4,2,1] ∨ ConjugateTable ([7,6,5,5,4,2]++[1]) [7,6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode42x192 : Both (rowsShape [7,6,5,5,4,2,1]) (six 9 6 6 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x191 sixAtom1x1 (by decide) sixMotion42x55
  exact E

private theorem sixNode42x193 : Both (rowsShape [10,8,6,5,4,2,1]) (six 10 7 7 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x192 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x70 : Both (rowsShape (finiteSourceRows 32)) (six 11 8 8 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x193 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixMotion42x56 : ([4,3,3]++[2]).Perm [4,4,3,1] ∨ ConjugateTable ([4,3,3]++[2]) [4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x194 : Both (rowsShape [4,4,3,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion42x56
  exact E

private theorem sixMotion42x57 : ([4,4,3,1]++[3,3,2]).Perm [7,6,5,2] ∨ ConjugateTable ([4,4,3,1]++[3,3,2]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode42x195 : Both (rowsShape [7,6,5,2]) (six 7 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixNode42x194 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion42x57
  exact E

private theorem sixNode42x196 : Both (rowsShape [7,6,5,5,4,2,1]) (six 9 7 4 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x195 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x197 : Both (rowsShape [10,8,6,5,4,2,1]) (six 10 8 5 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x71 : Both (rowsShape (finiteSourceRows 32)) (six 11 9 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x198 : Both (rowsShape [7,6,5,5,4,2,1]) (six 9 7 5 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x159 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x199 : Both (rowsShape [10,8,6,5,4,2,1]) (six 10 8 6 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x198 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x72 : Both (rowsShape (finiteSourceRows 32)) (six 11 9 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x199 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x200 : Both (rowsShape [7,6,5,5,4,2,1]) (six 9 8 4 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x168 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x201 : Both (rowsShape [10,8,6,5,4,2,1]) (six 10 9 5 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x73 : Both (rowsShape (finiteSourceRows 32)) (six 11 10 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x202 : Both (rowsShape [7,6,5,5,4,2,1]) (six 9 9 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x175 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x203 : Both (rowsShape [10,8,6,5,4,2,1]) (six 10 10 4 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x202 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x74 : Both (rowsShape (finiteSourceRows 32)) (six 11 11 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x203 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x204 : Both (rowsShape [7,6,5,5,4,2,1]) (six 10 7 4 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x187 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x205 : Both (rowsShape [10,8,6,5,4,2,1]) (six 11 8 5 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x204 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x75 : Both (rowsShape (finiteSourceRows 32)) (six 12 9 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

private theorem sixNode42x206 : Both (rowsShape [7,6,5,5,4,2,1]) (six 10 8 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,4,2,1]) sixNode42x195 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion42x13
  exact E

private theorem sixNode42x207 : Both (rowsShape [10,8,6,5,4,2,1]) (six 11 9 4 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,4,2,1]) sixNode42x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x5
  exact E

private theorem sixPath42x76 : Both (rowsShape (finiteSourceRows 32)) (six 12 10 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 32)) sixNode42x207 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion42x2
  exact E

theorem sixEx42_valid : ∀ x ∈ sixEx42, SixLabel.valid 32 x := by
  simp only [sixEx42,List.forall_mem_cons]
  exact ⟨sixPath42x0,
    sixPath42x1,
    sixPath42x2,
    sixPath42x3,
    sixPath42x4,
    sixPath42x5,
    sixPath42x6,
    sixPath42x7,
    sixPath42x8,
    sixPath42x9,
    sixPath42x10,
    sixPath42x11,
    sixPath42x12,
    sixPath42x13,
    sixPath42x14,
    sixPath42x15,
    sixPath42x16,
    sixPath42x17,
    sixPath42x18,
    sixPath42x19,
    sixPath42x20,
    sixPath42x21,
    sixPath42x22,
    sixPath42x23,
    sixPath42x24,
    sixPath42x25,
    sixPath42x26,
    sixPath42x27,
    sixPath42x28,
    sixPath42x29,
    sixPath42x30,
    sixPath42x31,
    sixPath42x32,
    sixPath42x33,
    sixPath42x34,
    sixPath42x35,
    sixPath42x36,
    sixPath42x37,
    sixPath42x38,
    sixPath42x39,
    sixPath42x40,
    sixPath42x41,
    sixPath42x42,
    sixPath42x43,
    sixPath42x44,
    sixPath42x45,
    sixPath42x46,
    sixPath42x47,
    sixPath42x48,
    sixPath42x49,
    sixPath42x50,
    sixPath42x51,
    sixPath42x52,
    sixPath42x53,
    sixPath42x54,
    sixPath42x55,
    sixPath42x56,
    sixPath42x57,
    sixPath42x58,
    sixPath42x59,
    sixPath42x60,
    sixPath42x61,
    sixPath42x62,
    sixPath42x63,
    sixPath42x64,
    sixPath42x65,
    sixPath42x66,
    sixPath42x67,
    sixPath42x68,
    sixPath42x69,
    sixPath42x70,
    sixPath42x71,
    sixPath42x72,
    sixPath42x73,
    sixPath42x74,
    sixPath42x75,
    sixPath42x76,by simp⟩

#print axioms sixEx42_valid
end
end KiwiLean.S0047.FiniteCore
