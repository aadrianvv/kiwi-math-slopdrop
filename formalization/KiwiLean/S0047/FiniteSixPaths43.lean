import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion40
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Low
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 43. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion43x0 : ([4,3,2,2,1]++[1]).Perm [4,3,2,2,1,1] ∨ ConjugateTable ([4,3,2,2,1]++[1]) [4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x0 : Both (rowsShape [4,3,2,2,1,1]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[4,3,2,2,1,1]) sixAtom4_3_2_2_1x2_2_2_2_2_2 sixAtom1x1 (by decide) sixMotion43x0
  exact E

private theorem sixMotion43x1 : ([4,3,2,2,1,1]++[3,3,3,3]).Perm [10,8,6,1] ∨ ConjugateTable ([4,3,2,2,1,1]++[3,3,3,3]) [10,8,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x1 : Both (rowsShape [10,8,6,1]) (six 5 4 4 4 4 4) := by
  have E := six_join (w:=[10,8,6,1]) sixNode43x0 sixAtom3_3_3_3x2_2_2_2_2_2 (by decide) sixMotion43x1
  exact E

private theorem sixMotion43x2 : ([10,8,6,1]++[5,5,2]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([10,8,6,1]++[5,5,2]) [10,8,6,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x2 : Both (rowsShape [10,8,6,5,5,2,1]) (six 7 6 6 6 6 6) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x1 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x2
  exact E

private theorem sixMotion43x3 : ([10,8,6,5,5,2,1]++[3,2,1]).Perm (finiteSourceRows 33) ∨ ConjugateTable ([10,8,6,5,5,2,1]++[3,2,1]) (finiteSourceRows 33) :=
  by decide +kernel

private theorem sixPath43x0 : Both (rowsShape (finiteSourceRows 33)) (six 8 7 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x4 : ([3,3,2]++[4,3,3,1]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,2]++[4,3,3,1]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x3 : Both (rowsShape [7,6,5,1]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom4_3_3_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion43x4
  exact E

private theorem sixMotion43x5 : ([7,6,5,1]++[5,5,2]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,1]++[5,5,2]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x4 : Both (rowsShape [7,6,5,5,5,2,1]) (six 6 6 5 5 5 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x3 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixMotion43x6 : ([7,6,5,5,5,2,1]++[3,2,1]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,5,2,1]++[3,2,1]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x5 : Both (rowsShape [10,8,6,5,5,2,1]) (six 7 7 6 6 6 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x1 : Both (rowsShape (finiteSourceRows 33)) (six 8 8 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x7 : ([3,3,2,1]++[4,3,3]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,2,1]++[4,3,3]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x6 : Both (rowsShape [7,6,5,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion43x7
  exact E

private theorem sixNode43x7 : Both (rowsShape [7,6,5,5,5,2,1]) (six 6 6 6 5 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x6 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x8 : Both (rowsShape [10,8,6,5,5,2,1]) (six 7 7 7 6 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x2 : Both (rowsShape (finiteSourceRows 33)) (six 8 8 8 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x8 : ([4,3,3,1]++[3,2,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,2,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x9 : Both (rowsShape [7,5,4,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x8
  exact E

private theorem sixMotion43x9 : ([7,5,4,1]++[4,4,1]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,1]) [7,5,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x10 : Both (rowsShape [7,5,5,5,2,1,1]) (six 5 5 5 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode43x9 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x9
  exact E

private theorem sixMotion43x10 : ([7,5,5,5,2,1,1]++[6,3,2]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,5,5,5,2,1,1]++[6,3,2]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x11 : Both (rowsShape [10,8,6,5,5,2,1]) (six 7 7 7 6 6 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x10 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion43x10
  exact E

private theorem sixPath43x3 : Both (rowsShape (finiteSourceRows 33)) (six 8 8 8 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x11 : ([7,5,4,1]++[4,4,2]).Perm [7,6,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,1]++[4,4,2]) [7,6,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x12 : Both (rowsShape [7,6,5,5,2,1,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode43x9 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion43x11
  exact E

private theorem sixMotion43x12 : ([7,6,5,5,2,1,1]++[5,3,2]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,2,1,1]++[5,3,2]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x13 : Both (rowsShape [10,8,6,5,5,2,1]) (six 7 7 7 7 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x12 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x12
  exact E

private theorem sixPath43x4 : Both (rowsShape (finiteSourceRows 33)) (six 8 8 8 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x13 : ([4,3,3,1]++[3,1,1]).Perm [7,4,4,1] ∨ ConjugateTable ([4,3,3,1]++[3,1,1]) [7,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x14 : Both (rowsShape [7,4,4,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[7,4,4,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x13
  exact E

private theorem sixMotion43x14 : ([7,4,4,1]++[5,4,1]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,4,4,1]++[5,4,1]) [7,5,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x15 : Both (rowsShape [7,5,5,5,2,1,1]) (six 5 5 5 5 4 2) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode43x14 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion43x14
  exact E

private theorem sixNode43x16 : Both (rowsShape [10,8,6,5,5,2,1]) (six 7 7 7 7 6 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x15 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion43x10
  exact E

private theorem sixPath43x5 : Both (rowsShape (finiteSourceRows 33)) (six 8 8 8 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x17 : Both (rowsShape [7,5,5,5,2,1,1]) (six 5 5 5 5 5 1) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode43x14 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion43x14
  exact E

private theorem sixNode43x18 : Both (rowsShape [10,8,6,5,5,2,1]) (six 7 7 7 7 7 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x17 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion43x10
  exact E

private theorem sixPath43x6 : Both (rowsShape (finiteSourceRows 33)) (six 8 8 8 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x15 : ([4,3,3,2]++[3,3,1]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,3,2]++[3,3,1]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x19 : Both (rowsShape [7,6,5,1]) (six 5 3 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom4_3_3_2x3_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion43x15
  exact E

private theorem sixNode43x20 : Both (rowsShape [7,6,5,5,5,2,1]) (six 7 5 5 5 5 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x19 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x21 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 6 6 6 6 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x7 : Both (rowsShape (finiteSourceRows 33)) (six 9 7 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x16 : ([4,4,4]++[1]).Perm [4,3,3,3] ∨ ConjugateTable ([4,4,4]++[1]) [4,3,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x22 : Both (rowsShape [4,3,3,3]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[4,3,3,3]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom1x1 (by decide) sixMotion43x16
  exact E

private theorem sixMotion43x17 : ([4,3,3,3]++[3,2,1]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,3,3]++[3,2,1]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x23 : Both (rowsShape [7,6,5,1]) (six 5 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x17
  exact E

private theorem sixNode43x24 : Both (rowsShape [7,6,5,5,5,2,1]) (six 7 6 5 5 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x23 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x25 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 6 6 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x8 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x18 : ([4,3,1]++[3,3,1]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,1]++[3,3,1]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x26 : Both (rowsShape [6,4,4,1]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion43x18
  exact E

private theorem sixMotion43x19 : ([6,4,4,1]++[5,4,2]).Perm [7,6,5,5,2,1] ∨ ConjugateTable ([6,4,4,1]++[5,4,2]) [7,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x27 : Both (rowsShape [7,6,5,5,2,1]) (six 6 5 4 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,2,1]) sixNode43x26 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion43x19
  exact E

private theorem sixMotion43x20 : ([7,6,5,5,2,1]++[5,3,2,1]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,2,1]++[5,3,2,1]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x28 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 6 6 6 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x27 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion43x20
  exact E

private theorem sixPath43x9 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x21 : ([3,3,3,1]++[4,3,2]).Perm [7,6,5,1] ∨ ConjugateTable ([3,3,3,1]++[4,3,2]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x29 : Both (rowsShape [7,6,5,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_2_2_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion43x21
  exact E

private theorem sixNode43x30 : Both (rowsShape [7,6,5,5,5,2,1]) (six 7 6 6 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x29 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x31 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 7 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x10 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 8 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x22 : ([3,3,2,1]++[4,4,3]).Perm [7,6,5,2] ∨ ConjugateTable ([3,3,2,1]++[4,4,3]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x32 : Both (rowsShape [7,6,5,2]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion43x22
  exact E

private theorem sixMotion43x23 : ([7,6,5,2]++[5,5,1]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,2]++[5,5,1]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x33 : Both (rowsShape [7,6,5,5,5,2,1]) (six 7 6 6 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x32 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion43x23
  exact E

private theorem sixNode43x34 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 7 6 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x11 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 8 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x35 : Both (rowsShape [7,6,5,5,5,2,1]) (six 7 6 6 5 5 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x32 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion43x23
  exact E

private theorem sixNode43x36 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 7 6 6 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x12 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 8 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x24 : ([4,3,2,1]++[3,3,1]).Perm [7,5,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3,1]) [7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x37 : Both (rowsShape [7,5,4,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion43x24
  exact E

private theorem sixNode43x38 : Both (rowsShape [7,6,5,5,2,1,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode43x37 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion43x11
  exact E

private theorem sixNode43x39 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 7 7 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x38 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x12
  exact E

private theorem sixPath43x13 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 8 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x25 : ([7,5,4,1]++[5,4,1]).Perm [7,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,4,1]++[5,4,1]) [7,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x40 : Both (rowsShape [7,5,5,5,3,1,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode43x37 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion43x25
  exact E

private theorem sixMotion43x26 : ([7,5,5,5,3,1,1]++[6,2,2]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,5,5,5,3,1,1]++[6,2,2]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x41 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 7 7 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x40 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x26
  exact E

private theorem sixPath43x14 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 8 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x42 : Both (rowsShape [7,5,5,5,3,1,1]) (six 6 5 5 5 4 2) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode43x37 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion43x25
  exact E

private theorem sixNode43x43 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 7 7 6 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x42 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x26
  exact E

private theorem sixPath43x15 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 8 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x27 : ([4,3,2,2]++[4,3,3]).Perm [7,7,5,2] ∨ ConjugateTable ([4,3,2,2]++[4,3,3]) [7,7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x44 : Both (rowsShape [7,7,5,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[7,7,5,2]) sixAtom4_3_2_2x2_2_2_2_2_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion43x27
  exact E

private theorem sixMotion43x28 : ([7,7,5,2]++[5,5,1]).Perm [7,6,5,5,5,2,2] ∨ ConjugateTable ([7,7,5,2]++[5,5,1]) [7,6,5,5,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x45 : Both (rowsShape [7,6,5,5,5,2,2]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x44 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion43x28
  exact E

private theorem sixMotion43x29 : ([7,6,5,5,5,2,2]++[3,1,1]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,5,2,2]++[3,1,1]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x46 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 7 7 7 7 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x45 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x16 : Both (rowsShape (finiteSourceRows 33)) (six 9 8 8 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x47 : Both (rowsShape [7,6,5,1]) (six 5 5 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom4_3_2x2_2_2_1_1_1 true⟩ (by decide) sixMotion43x21
  exact E

private theorem sixNode43x48 : Both (rowsShape [7,6,5,5,5,2,1]) (six 7 7 5 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x47 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x49 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 6 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x17 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x30 : ([3,3,2]++[3,3,2]).Perm [6,6,4] ∨ ConjugateTable ([3,3,2]++[3,3,2]) [6,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x50 : Both (rowsShape [6,6,4]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[6,6,4]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x30
  exact E

private theorem sixMotion43x31 : ([6,6,4]++[4,4,1,1]).Perm [7,5,5,5,2,2] ∨ ConjugateTable ([6,6,4]++[4,4,1,1]) [7,5,5,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x51 : Both (rowsShape [7,5,5,5,2,2]) (six 6 6 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,2,2]) sixNode43x50 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion43x31
  exact E

private theorem sixMotion43x32 : ([7,5,5,5,2,2]++[6,3,1,1]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,5,5,5,2,2]++[6,3,1,1]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x52 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 6 6 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x51 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion43x32
  exact E

private theorem sixPath43x18 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x53 : Both (rowsShape [7,5,5,5,2,2]) (six 6 6 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,2,2]) sixNode43x50 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion43x31
  exact E

private theorem sixNode43x54 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 6 6 6 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x53 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion43x32
  exact E

private theorem sixPath43x19 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x55 : Both (rowsShape [7,6,5,5,5,2,1]) (six 7 7 6 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x32 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion43x23
  exact E

private theorem sixNode43x56 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 7 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x20 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x33 : ([3,3,1,1]++[3,3,3]).Perm [7,5,5] ∨ ConjugateTable ([3,3,1,1]++[3,3,3]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x57 : Both (rowsShape [7,5,5]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x33
  exact E

private theorem sixMotion43x34 : ([7,5,5]++[5,3,2]).Perm [7,5,5,5,3,2] ∨ ConjugateTable ([7,5,5]++[5,3,2]) [7,5,5,5,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x58 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x57 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixMotion43x35 : ([7,5,5,5,3,2]++[6,2,1,1]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,5,5,5,3,2]++[6,2,1,1]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x59 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 7 6 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x58 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x21 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x60 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 7 6 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x58 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x22 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x61 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 5 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x57 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x62 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 7 6 6 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x61 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x23 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x36 : ([3,3,2]++[4,3,2]).Perm [6,6,4,1] ∨ ConjugateTable ([3,3,2]++[4,3,2]) [6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x63 : Both (rowsShape [6,6,4,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[6,6,4,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion43x36
  exact E

private theorem sixMotion43x37 : ([6,6,4,1]++[5,4,1]).Perm [7,5,5,5,3,2] ∨ ConjugateTable ([6,6,4,1]++[5,4,1]) [7,5,5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x64 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 5 5 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x63 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion43x37
  exact E

private theorem sixNode43x65 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 7 7 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x64 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x24 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 8 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x66 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 7 7 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x64 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x25 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 8 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x67 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 5 5 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x63 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion43x37
  exact E

private theorem sixNode43x68 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 7 7 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x67 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x26 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 8 7 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x38 : ([4,2,2]++[4,4,2]).Perm [4,4,4,2,2,2] ∨ ConjugateTable ([4,2,2]++[4,4,2]) [4,4,4,2,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x69 : Both (rowsShape [4,4,4,2,2,2]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,2,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x38
  exact E

private theorem sixMotion43x39 : ([4,4,4,2,2,2]++[4,4,1,1]).Perm [10,8,5,5] ∨ ConjugateTable ([4,4,4,2,2,2]++[4,4,1,1]) [10,8,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x70 : Both (rowsShape [10,8,5,5]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x69 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion43x39
  exact E

private theorem sixMotion43x40 : ([10,8,5,5]++[6,2,2]).Perm [10,8,6,5,5,2,2] ∨ ConjugateTable ([10,8,5,5]++[6,2,2]) [10,8,6,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x71 : Both (rowsShape [10,8,6,5,5,2,2]) (six 8 8 7 7 7 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x70 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixMotion43x41 : ([10,8,6,5,5,2,2]++[3,1,1]).Perm (finiteSourceRows 33) ∨ ConjugateTable ([10,8,6,5,5,2,2]++[3,1,1]) (finiteSourceRows 33) :=
  by decide +kernel

private theorem sixPath43x27 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 8 8 8 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x71 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x42 : ([4,3,2]++[3,3,3]).Perm [6,6,5,1] ∨ ConjugateTable ([4,3,2]++[3,3,3]) [6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x72 : Both (rowsShape [6,6,5,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x42
  exact E

private theorem sixMotion43x43 : ([6,6,5,1]++[4,4,1]).Perm [7,5,5,5,3,2] ∨ ConjugateTable ([6,6,5,1]++[4,4,1]) [7,5,5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x73 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x72 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x74 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x73 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x28 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x75 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x73 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x29 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x44 : ([4,3,2]++[3,3,2]).Perm [6,6,4,1] ∨ ConjugateTable ([4,3,2]++[3,3,2]) [6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x76 : Both (rowsShape [6,6,4,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[6,6,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x44
  exact E

private theorem sixNode43x77 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 6 4 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x76 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion43x37
  exact E

private theorem sixNode43x78 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 6 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x77 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x30 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x79 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 6 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x77 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x31 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x80 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 6 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x76 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion43x37
  exact E

private theorem sixNode43x81 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x80 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x32 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x82 : Both (rowsShape [6,6,4,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,6,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion43x44
  exact E

private theorem sixNode43x83 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 6 5 2 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x82 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion43x37
  exact E

private theorem sixNode43x84 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 7 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x83 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x33 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 8 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x85 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 7 4 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x83 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x34 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 8 5 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x86 : Both (rowsShape [7,5,5,5,3,2]) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x82 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion43x37
  exact E

private theorem sixNode43x87 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 7 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x86 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x35 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 8 6 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x45 : ([4,2,2,1]++[4,4,1]).Perm [4,4,4,2,2,1,1] ∨ ConjugateTable ([4,2,2,1]++[4,4,1]) [4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x88 : Both (rowsShape [4,4,4,2,2,1,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[4,4,4,2,2,1,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion43x45
  exact E

private theorem sixMotion43x46 : ([4,4,4,2,2,1,1]++[4,4,2]).Perm [10,8,5,5] ∨ ConjugateTable ([4,4,4,2,2,1,1]++[4,4,2]) [10,8,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x89 : Both (rowsShape [10,8,5,5]) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x88 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x46
  exact E

private theorem sixNode43x90 : Both (rowsShape [10,8,6,5,5,2,2]) (six 8 8 8 7 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x89 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x36 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 8 7 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x90 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x47 : ([4,3,2,1]++[4,3,1]).Perm [7,5,4,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,1]) [7,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x91 : Both (rowsShape [7,5,4,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[7,5,4,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion43x47
  exact E

private theorem sixMotion43x48 : ([7,5,4,2]++[4,4,1]).Perm [7,6,5,5,2,1,1] ∨ ConjugateTable ([7,5,4,2]++[4,4,1]) [7,6,5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x92 : Both (rowsShape [7,6,5,5,2,1,1]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode43x91 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion43x48
  exact E

private theorem sixNode43x93 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 8 3 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x92 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x12
  exact E

private theorem sixPath43x37 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 9 4 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x94 : Both (rowsShape [10,8,6,5,5,2,1]) (six 8 8 8 8 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x92 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x12
  exact E

private theorem sixPath43x38 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 9 5 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x49 : ([4,2,2,1,1]++[4,4]).Perm [4,4,4,2,2,1,1] ∨ ConjugateTable ([4,2,2,1,1]++[4,4]) [4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x95 : Both (rowsShape [4,4,4,2,2,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,2,2,1,1]) sixAtom4_2_2_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x49
  exact E

private theorem sixNode43x96 : Both (rowsShape [10,8,5,5]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x95 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x46
  exact E

private theorem sixNode43x97 : Both (rowsShape [10,8,6,5,5,2,2]) (six 8 8 8 8 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x96 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x39 : Both (rowsShape (finiteSourceRows 33)) (six 9 9 9 9 6 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x97 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x98 : Both (rowsShape [7,6,5,1]) (six 6 3 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion43x7
  exact E

private theorem sixNode43x99 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 5 5 5 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x98 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x100 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 6 6 6 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x40 : Both (rowsShape (finiteSourceRows 33)) (six 10 7 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x50 : ([4,3,3,1]++[3,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x101 : Both (rowsShape [7,5,5,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion43x50
  exact E

private theorem sixMotion43x51 : ([7,5,5,1]++[5,2,1]).Perm [7,5,5,5,2,1,1] ∨ ConjugateTable ([7,5,5,1]++[5,2,1]) [7,5,5,5,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x102 : Both (rowsShape [7,5,5,5,2,1,1]) (six 7 4 4 4 4 3) := by
  have E := six_join (w:=[7,5,5,5,2,1,1]) sixNode43x101 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion43x51
  exact E

private theorem sixNode43x103 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 6 6 6 6 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x102 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion43x10
  exact E

private theorem sixPath43x41 : Both (rowsShape (finiteSourceRows 33)) (six 10 7 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x104 : Both (rowsShape [4,3,3,3]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,3]) sixAtom4_4_4x4_3_2_1_1_1 sixAtom1x1 (by decide) sixMotion43x16
  exact E

private theorem sixNode43x105 : Both (rowsShape [7,6,5,1]) (six 6 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x17
  exact E

private theorem sixNode43x106 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 6 5 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x105 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x107 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 6 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x42 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x52 : ([3,3,2]++[4,4,3]).Perm [6,6,5,2] ∨ ConjugateTable ([3,3,2]++[4,4,3]) [6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x108 : Both (rowsShape [6,6,5,2]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion43x52
  exact E

private theorem sixMotion43x53 : ([6,6,5,2]++[5,5,1]).Perm [7,6,5,5,5,2] ∨ ConjugateTable ([6,6,5,2]++[5,5,1]) [7,6,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x109 : Both (rowsShape [7,6,5,5,5,2]) (six 7 6 5 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2]) sixNode43x108 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion43x53
  exact E

private theorem sixMotion43x54 : ([7,6,5,5,5,2]++[1]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,5,2]++[1]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x110 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 6 5 5 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x109 sixAtom1x1 (by decide) sixMotion43x54
  exact E

private theorem sixNode43x111 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 6 6 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x43 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x112 : Both (rowsShape [7,6,5,5,5,2]) (six 7 6 5 5 5 2) := by
  have E := six_join (w:=[7,6,5,5,5,2]) sixNode43x108 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion43x53
  exact E

private theorem sixNode43x113 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 6 5 5 5 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x112 sixAtom1x1 (by decide) sixMotion43x54
  exact E

private theorem sixNode43x114 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 6 6 6 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x44 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x114 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x115 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 6 6 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x32 sixAtom5_5_1x4_2_2_1_1_1 (by decide) sixMotion43x23
  exact E

private theorem sixNode43x116 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 7 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x45 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x55 : ([3,3,3,1]++[3,3,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x117 : Both (rowsShape [7,5,5]) (six 5 3 3 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x118 : Both (rowsShape [7,5,5,5,3,2]) (six 7 5 5 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x117 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x119 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 7 6 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x118 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x46 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x120 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 7 6 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x118 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x47 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x121 : Both (rowsShape [7,5,5,5,3,2]) (six 7 5 5 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x117 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x122 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 7 6 6 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x121 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x48 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x123 : Both (rowsShape [7,5,4,1]) (six 5 3 3 3 2 1) := by
  have E := six_join (w:=[7,5,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion43x24
  exact E

private theorem sixNode43x124 : Both (rowsShape [7,6,5,5,2,1,1]) (six 7 5 5 5 3 2) := by
  have E := six_join (w:=[7,6,5,5,2,1,1]) sixNode43x123 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion43x11
  exact E

private theorem sixNode43x125 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 7 7 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x124 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x12
  exact E

private theorem sixPath43x49 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 8 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x125 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x126 : Both (rowsShape [7,5,5,5,3,1,1]) (six 7 5 5 5 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode43x123 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion43x25
  exact E

private theorem sixNode43x127 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 7 7 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x126 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x26
  exact E

private theorem sixPath43x50 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 8 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x128 : Both (rowsShape [7,5,5,5,3,1,1]) (six 7 5 5 5 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,1,1]) sixNode43x123 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion43x25
  exact E

private theorem sixNode43x129 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 7 7 7 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x128 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x26
  exact E

private theorem sixPath43x51 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 8 7 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x129 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x56 : ([4,2,1,1]++[4,4,2]).Perm [4,4,4,2,2,1,1] ∨ ConjugateTable ([4,2,1,1]++[4,4,2]) [4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x130 : Both (rowsShape [4,4,4,2,2,1,1]) (six 5 3 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,2,2,1,1]) sixAtom4_2_1_1x3_1_1_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x56
  exact E

private theorem sixNode43x131 : Both (rowsShape [10,8,5,5]) (six 7 5 5 5 5 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x130 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x46
  exact E

private theorem sixNode43x132 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 7 7 7 7 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x131 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x52 : Both (rowsShape (finiteSourceRows 33)) (six 10 8 8 8 8 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x132 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x133 : Both (rowsShape [4,3,3,3]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom1x1 (by decide) sixMotion43x16
  exact E

private theorem sixNode43x134 : Both (rowsShape [7,6,5,1]) (six 6 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x133 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x17
  exact E

private theorem sixNode43x135 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 7 4 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x134 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x136 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 5 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x53 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x137 : Both (rowsShape [7,6,5,2]) (six 5 4 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion43x22
  exact E

private theorem sixNode43x138 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 7 5 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x137 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion43x23
  exact E

private theorem sixNode43x139 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 6 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x138 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x54 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x140 : Both (rowsShape [7,5,5]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x141 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x140 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x142 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 6 6 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x141 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x55 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x142 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x143 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 6 6 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x141 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x56 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x144 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x140 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x145 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 6 6 6 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x144 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x57 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x146 : Both (rowsShape [6,6,5,1]) (six 5 4 3 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x42
  exact E

private theorem sixNode43x147 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 5 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x146 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x148 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 7 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x147 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x58 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 8 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x149 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 7 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x147 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x59 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 8 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x149 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x150 : Both (rowsShape [7,5,5]) (six 5 4 3 2 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x151 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 5 4 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x150 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x152 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 7 6 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x151 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x60 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 8 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x153 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 7 6 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x151 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x61 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 8 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x153 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x154 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 5 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x150 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x155 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 7 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x154 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x62 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 8 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x156 : Both (rowsShape [7,5,5]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion43x33
  exact E

private theorem sixNode43x157 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 5 5 2 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x156 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x158 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 7 7 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x157 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x63 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 8 8 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x57 : ([7,6,5,1]++[5,3,1]).Perm [7,6,5,5,3,1,1] ∨ ConjugateTable ([7,6,5,1]++[5,3,1]) [7,6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x159 : Both (rowsShape [7,6,5,5,3,1,1]) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x29 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixMotion43x58 : ([7,6,5,5,3,1,1]++[5,2,2]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,3,1,1]++[5,2,2]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x160 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x159 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x64 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x160 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x59 : ([4,3,3]++[3,3,2]).Perm [6,6,5,1] ∨ ConjugateTable ([4,3,3]++[3,3,2]) [6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x161 : Both (rowsShape [6,6,5,1]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x59
  exact E

private theorem sixNode43x162 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 6 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x161 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x163 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x162 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x65 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x163 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x164 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 5 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x162 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x66 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x164 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x60 : ([5,3,2]++[1]).Perm [5,3,2,1] ∨ ConjugateTable ([5,3,2]++[1]) [5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x165 : Both (rowsShape [5,3,2,1]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[5,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion43x60
  exact E

private theorem sixMotion43x61 : ([5,3,2,1]++[4,3,3]).Perm [7,6,5,2,1] ∨ ConjugateTable ([5,3,2,1]++[4,3,3]) [7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x166 : Both (rowsShape [7,6,5,2,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[7,6,5,2,1]) sixNode43x165 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion43x61
  exact E

private theorem sixMotion43x62 : ([7,6,5,2,1]++[5,5]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,2,1]++[5,5]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x167 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 7 7 5 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x166 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x62
  exact E

private theorem sixNode43x168 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 6 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x167 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x67 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x168 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x169 : Both (rowsShape [7,6,5,2,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,2,1]) sixNode43x165 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion43x61
  exact E

private theorem sixNode43x170 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 7 7 5 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x169 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x62
  exact E

private theorem sixNode43x171 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 6 4 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x68 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x172 : Both (rowsShape [7,5,5]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x173 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 6 4 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x172 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x174 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 6 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x173 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x69 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x63 : ([4,4,2]++[4,2,2]).Perm [4,4,4,2,2,2] ∨ ConjugateTable ([4,4,2]++[4,2,2]) [4,4,4,2,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x175 : Both (rowsShape [4,4,4,2,2,2]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[4,4,4,2,2,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion43x63
  exact E

private theorem sixNode43x176 : Both (rowsShape [10,8,5,5]) (six 7 6 6 4 4 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x175 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion43x39
  exact E

private theorem sixNode43x177 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 8 8 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x176 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x70 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x177 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x178 : Both (rowsShape [6,6,5,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion43x59
  exact E

private theorem sixNode43x179 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 6 5 2 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x178 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x180 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 7 3 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x179 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x71 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 8 4 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x180 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x181 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 7 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x179 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x72 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 8 5 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x64 : ([4,4,1,1]++[4,4]).Perm [4,4,4,4,1,1] ∨ ConjugateTable ([4,4,1,1]++[4,4]) [4,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x182 : Both (rowsShape [4,4,4,4,1,1]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,4,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x64
  exact E

private theorem sixMotion43x65 : ([4,4,4,4,1,1]++[4,2,2,2]).Perm [10,8,5,5] ∨ ConjugateTable ([4,4,4,4,1,1]++[4,2,2,2]) [10,8,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x183 : Both (rowsShape [10,8,5,5]) (six 7 6 6 5 3 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x182 sixAtom4_2_2_2x2_2_2_2_2 (by decide) sixMotion43x65
  exact E

private theorem sixNode43x184 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 8 8 7 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x183 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x73 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 8 6 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x184 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x66 : ([5,3,2]++[3,3,3]).Perm [6,6,5,1,1] ∨ ConjugateTable ([5,3,2]++[3,3,3]) [6,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x185 : Both (rowsShape [6,6,5,1,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[6,6,5,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion43x66
  exact E

private theorem sixMotion43x67 : ([6,6,5,1,1]++[4,4]).Perm [7,5,5,5,3,2] ∨ ConjugateTable ([6,6,5,1,1]++[4,4]) [7,5,5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x186 : Both (rowsShape [7,5,5,5,3,2]) (six 7 6 6 6 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x185 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x67
  exact E

private theorem sixNode43x187 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 8 2 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x186 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x74 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 9 3 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x187 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x188 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 8 8 8 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x186 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x75 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 9 4 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x188 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x68 : ([4,2,2,1,1]++[4,4,2]).Perm [4,4,4,2,2,2,1,1] ∨ ConjugateTable ([4,2,2,1,1]++[4,4,2]) [4,4,4,2,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x189 : Both (rowsShape [4,4,4,2,2,2,1,1]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[4,4,4,2,2,2,1,1]) sixAtom4_2_2_1_1x2_2_2_2_1_1 sixAtom4_4_2x3_2_2_2_1 (by decide) sixMotion43x68
  exact E

private theorem sixMotion43x69 : ([4,4,4,2,2,2,1,1]++[4,4]).Perm [10,8,5,5] ∨ ConjugateTable ([4,4,4,2,2,2,1,1]++[4,4]) [10,8,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x190 : Both (rowsShape [10,8,5,5]) (six 7 6 6 6 2 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x189 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x69
  exact E

private theorem sixNode43x191 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 8 8 8 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x190 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x76 : Both (rowsShape (finiteSourceRows 33)) (six 10 9 9 9 5 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x191 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x192 : Both (rowsShape [7,5,5,5,2,2]) (six 7 7 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,2,2]) sixNode43x50 ⟨true,sixAtom4_4_1_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x31
  exact E

private theorem sixNode43x193 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 5 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x192 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion43x32
  exact E

private theorem sixPath43x77 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x193 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x194 : Both (rowsShape [6,6,5,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_3x3_3_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x59
  exact E

private theorem sixNode43x195 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x194 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x196 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 6 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x195 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x78 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x197 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 6 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x195 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x79 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x198 : Both (rowsShape [7,5,5]) (six 5 5 2 2 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x199 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 4 4 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x198 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x200 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 6 6 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x199 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x80 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 7 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x201 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 6 6 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x199 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x81 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 7 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x202 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 4 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x198 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x203 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 6 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x202 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x82 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 7 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x203 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x204 : Both (rowsShape [7,6,5,5,3,1,1]) (six 7 7 5 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x47 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x205 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 7 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x204 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x83 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 8 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x206 : Both (rowsShape [6,6,5,1]) (six 5 5 3 2 2 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x59
  exact E

private theorem sixNode43x207 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 5 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x206 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x208 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 7 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x207 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x84 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 8 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x208 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x209 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 7 5 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x207 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x85 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 8 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x210 : Both (rowsShape [7,5,5]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x211 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 5 4 2 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x210 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x212 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 7 6 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x211 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x86 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 8 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x213 : Both (rowsShape [4,4,4,2,2,2]) (six 5 5 3 2 2 1) := by
  have E := six_join (w:=[4,4,4,2,2,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion43x38
  exact E

private theorem sixNode43x214 : Both (rowsShape [10,8,5,5]) (six 7 7 5 4 4 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x213 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion43x39
  exact E

private theorem sixNode43x215 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 9 7 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x214 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x87 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 8 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x215 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x216 : Both (rowsShape [7,6,5,1]) (six 5 5 4 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3_3x3_3_2_1_1 (by decide) sixMotion43x7
  exact E

private theorem sixNode43x217 : Both (rowsShape [7,6,5,5,3,1,1]) (six 7 7 6 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x216 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x218 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 8 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x217 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x88 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 9 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x218 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x70 : ([3,3,2]++[3,3,3,1]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2]++[3,3,3,1]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x219 : Both (rowsShape [7,6,5]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion43x70
  exact E

private theorem sixMotion43x71 : ([7,6,5]++[5,5]).Perm [7,6,5,5,5] ∨ ConjugateTable ([7,6,5]++[5,5]) [7,6,5,5,5] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x220 : Both (rowsShape [7,6,5,5,5]) (six 7 7 6 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x219 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixMotion43x72 : ([7,6,5,5,5]++[2,1]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,5]++[2,1]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x221 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 8 7 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x220 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x222 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 8 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x221 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x89 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 9 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x222 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x223 : Both (rowsShape [7,5,5]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion43x33
  exact E

private theorem sixNode43x224 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 6 3 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x223 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x225 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 8 5 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x224 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x90 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 9 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x225 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x73 : ([3,3,2,1]++[3,3,3]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x226 : Both (rowsShape [7,6,5]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x73
  exact E

private theorem sixNode43x227 : Both (rowsShape [7,6,5,5,5]) (six 7 7 7 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x226 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x228 : Both (rowsShape [7,6,5,5,5,2,1]) (six 8 8 8 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x227 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x229 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x228 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x91 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x229 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x230 : Both (rowsShape [6,6,5,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion43x42
  exact E

private theorem sixNode43x231 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 7 2 2 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x230 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x232 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 4 4 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x231 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x92 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x232 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x74 : ([7,6,5,5,5]++[2,2]).Perm [7,6,5,5,5,2,2] ∨ ConjugateTable ([7,6,5,5,5]++[2,2]) [7,6,5,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x233 : Both (rowsShape [7,6,5,5,5,2,2]) (six 8 8 8 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x227 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x74
  exact E

private theorem sixNode43x234 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 5 3 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x233 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x93 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x234 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x235 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 7 3 2 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x230 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x236 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 5 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x235 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x94 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x236 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x237 : Both (rowsShape [4,4,4,2,2,1,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,2,1,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion43x45
  exact E

private theorem sixNode43x238 : Both (rowsShape [10,8,5,5]) (six 7 7 7 3 3 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x237 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x46
  exact E

private theorem sixNode43x239 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 9 9 5 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x238 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x95 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x239 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x75 : ([4,3,1,1]++[4,4]).Perm [6,4,4,3] ∨ ConjugateTable ([4,3,1,1]++[4,4]) [6,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x240 : Both (rowsShape [6,4,4,3]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,4,4,3]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x75
  exact E

private theorem sixMotion43x76 : ([6,4,4,3]++[3,2,1]).Perm [7,6,5,3,1,1] ∨ ConjugateTable ([6,4,4,3]++[3,2,1]) [7,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x241 : Both (rowsShape [7,6,5,3,1,1]) (six 5 5 5 4 2 2) := by
  have E := six_join (w:=[7,6,5,3,1,1]) sixNode43x240 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x76
  exact E

private theorem sixMotion43x77 : ([7,6,5,3,1,1]++[5,5]).Perm [7,6,5,5,5,3,1,1] ∨ ConjugateTable ([7,6,5,3,1,1]++[5,5]) [7,6,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x242 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 8 8 8 5 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x241 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x77
  exact E

private theorem sixMotion43x78 : ([7,6,5,5,5,3,1,1]++[2,2]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,5,3,1,1]++[2,2]) [10,8,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x243 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 6 2 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x242 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x96 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x243 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x244 : Both (rowsShape [6,6,5,1,1]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[6,6,5,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion43x66
  exact E

private theorem sixNode43x245 : Both (rowsShape [7,5,5,5,3,2]) (six 7 7 7 4 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x244 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x67
  exact E

private theorem sixNode43x246 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 6 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x245 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x97 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x246 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x79 : ([4,2,2,1]++[4,4,2]).Perm [4,4,4,2,2,2,1] ∨ ConjugateTable ([4,2,2,1]++[4,4,2]) [4,4,4,2,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x247 : Both (rowsShape [4,4,4,2,2,2,1]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[4,4,4,2,2,2,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_4_2x3_3_3_1 (by decide) sixMotion43x79
  exact E

private theorem sixMotion43x80 : ([4,4,4,2,2,2,1]++[4,4,1]).Perm [10,8,5,5] ∨ ConjugateTable ([4,4,4,2,2,2,1]++[4,4,1]) [10,8,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x248 : Both (rowsShape [10,8,5,5]) (six 7 7 7 4 2 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x247 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion43x80
  exact E

private theorem sixNode43x249 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 9 9 6 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x248 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x98 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x249 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x81 : ([4,3,1,1]++[4,4]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1,1]++[4,4]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x250 : Both (rowsShape [4,4,4,3,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x81
  exact E

private theorem sixMotion43x82 : ([4,4,4,3,1,1]++[4,4]).Perm [8,6,6,5] ∨ ConjugateTable ([4,4,4,3,1,1]++[4,4]) [8,6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x251 : Both (rowsShape [8,6,6,5]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[8,6,6,5]) sixNode43x250 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x82
  exact E

private theorem sixMotion43x83 : ([8,6,6,5]++[5,2,1]).Perm [7,6,5,5,5,3,1,1] ∨ ConjugateTable ([8,6,6,5]++[5,2,1]) [7,6,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x252 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 8 8 8 6 2 1) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x251 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion43x83
  exact E

private theorem sixNode43x253 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 7 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x252 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x99 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 8 3 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x253 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x84 : ([4,2,2,1]++[2,1]).Perm [4,2,2,2,1,1] ∨ ConjugateTable ([4,2,2,1]++[2,1]) [4,2,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x254 : Both (rowsShape [4,2,2,2,1,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[4,2,2,2,1,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion43x84
  exact E

private theorem sixMotion43x85 : ([4,2,2,2,1,1]++[4,4]).Perm [4,4,4,2,2,2,1,1] ∨ ConjugateTable ([4,2,2,2,1,1]++[4,4]) [4,4,4,2,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x255 : Both (rowsShape [4,4,4,2,2,2,1,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[4,4,4,2,2,2,1,1]) sixNode43x254 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x85
  exact E

private theorem sixNode43x256 : Both (rowsShape [10,8,5,5]) (six 7 7 7 5 1 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x255 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x69
  exact E

private theorem sixNode43x257 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 9 9 7 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x256 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x100 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 8 4 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x257 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x258 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 8 8 8 7 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x251 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x83
  exact E

private theorem sixNode43x259 : Both (rowsShape [10,8,6,5,5,2,1]) (six 9 9 9 8 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x258 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x101 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 9 2 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x259 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x86 : ([3,3,2,1]++[3,3,2]).Perm [7,6,4] ∨ ConjugateTable ([3,3,2,1]++[3,3,2]) [7,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x260 : Both (rowsShape [7,6,4]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion43x86
  exact E

private theorem sixMotion43x87 : ([7,6,4]++[4,4]).Perm [5,5,5,5,2,2,1] ∨ ConjugateTable ([7,6,4]++[4,4]) [5,5,5,5,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x261 : Both (rowsShape [5,5,5,5,2,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[5,5,5,5,2,2,1]) sixNode43x260 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x87
  exact E

private theorem sixMotion43x88 : ([5,5,5,5,2,2,1]++[5,3,1]).Perm [10,8,6,5,5] ∨ ConjugateTable ([5,5,5,5,2,2,1]++[5,3,1]) [10,8,6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x262 : Both (rowsShape [10,8,6,5,5]) (six 8 8 8 7 2 1) := by
  have E := six_join (w:=[10,8,6,5,5]) sixNode43x261 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion43x88
  exact E

private theorem sixMotion43x89 : ([10,8,6,5,5]++[2,2]).Perm [10,8,6,5,5,2,2] ∨ ConjugateTable ([10,8,6,5,5]++[2,2]) [10,8,6,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x263 : Both (rowsShape [10,8,6,5,5,2,2]) (six 9 9 9 8 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x262 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x89
  exact E

private theorem sixPath43x102 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 9 3 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x263 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x90 : ([5,3,1,1]++[4,4]).Perm [5,4,4,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [5,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x264 : Both (rowsShape [5,4,4,3,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x90
  exact E

private theorem sixMotion43x91 : ([5,4,4,3,1,1]++[4,4]).Perm [8,6,6,5,1] ∨ ConjugateTable ([5,4,4,3,1,1]++[4,4]) [8,6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x265 : Both (rowsShape [8,6,6,5,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[8,6,6,5,1]) sixNode43x264 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x91
  exact E

private theorem sixMotion43x92 : ([8,6,6,5,1]++[5,3,1]).Perm [8,6,6,5,5,3,1,1] ∨ ConjugateTable ([8,6,6,5,1]++[5,3,1]) [8,6,6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x266 : Both (rowsShape [8,6,6,5,5,3,1,1]) (six 8 8 8 8 2 1) := by
  have E := six_join (w:=[8,6,6,5,5,3,1,1]) sixNode43x265 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion43x92
  exact E

private theorem sixMotion43x93 : ([8,6,6,5,5,3,1,1]++[2,2]).Perm [10,8,6,5,5,3,1,1] ∨ ConjugateTable ([8,6,6,5,5,3,1,1]++[2,2]) [10,8,6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x267 : Both (rowsShape [10,8,6,5,5,3,1,1]) (six 9 9 9 9 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,3,1,1]) sixNode43x266 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x93
  exact E

private theorem sixMotion43x94 : ([10,8,6,5,5,3,1,1]++[2,2]).Perm (finiteSourceRows 33) ∨ ConjugateTable ([10,8,6,5,5,3,1,1]++[2,2]) (finiteSourceRows 33) :=
  by decide +kernel

private theorem sixPath43x103 : Both (rowsShape (finiteSourceRows 33)) (six 10 10 10 10 2 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x267 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x94
  exact E

private theorem sixMotion43x95 : ([4,3,3]++[3]).Perm [4,3,3,3] ∨ ConjugateTable ([4,3,3]++[3]) [4,3,3,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x268 : Both (rowsShape [4,3,3,3]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion43x95
  exact E

private theorem sixNode43x269 : Both (rowsShape [7,6,5,1]) (six 7 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x268 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x17
  exact E

private theorem sixNode43x270 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 6 4 4 4 4) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x269 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion43x5
  exact E

private theorem sixNode43x271 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 5 5 5 5) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x270 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x104 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x271 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x272 : Both (rowsShape [7,6,5,2]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion43x22
  exact E

private theorem sixNode43x273 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 6 5 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x272 sixAtom5_5_1x3_3_2_1_1_1 (by decide) sixMotion43x23
  exact E

private theorem sixNode43x274 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 6 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x273 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x105 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x274 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x275 : Both (rowsShape [7,5,5]) (six 6 3 2 2 2 2) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x276 : Both (rowsShape [7,5,5,5,3,2]) (six 8 5 4 4 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x275 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x277 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 6 6 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x276 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x106 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x277 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x278 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 6 6 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x276 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x107 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x278 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x279 : Both (rowsShape [7,5,5,5,3,2]) (six 8 5 4 4 4 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x275 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x280 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 6 6 6 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x279 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x108 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x280 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x281 : Both (rowsShape [6,6,5,1]) (six 6 3 3 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x42
  exact E

private theorem sixNode43x282 : Both (rowsShape [7,5,5,5,3,2]) (six 8 5 5 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x281 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x283 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x282 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x109 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x283 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x284 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x282 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x110 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x284 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x285 : Both (rowsShape [7,5,5]) (six 6 3 3 2 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x286 : Both (rowsShape [7,5,5,5,3,2]) (six 8 5 5 4 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x285 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x287 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 6 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x286 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x111 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x287 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x288 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 6 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x286 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x112 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x288 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x289 : Both (rowsShape [7,5,5,5,3,2]) (six 8 5 5 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x285 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x290 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x289 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x113 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x290 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x96 : ([4,3,2,1]++[4,3,3]).Perm [7,6,5,2] ∨ ConjugateTable ([4,3,2,1]++[4,3,3]) [7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x291 : Both (rowsShape [7,6,5,2]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion43x96
  exact E

private theorem sixMotion43x97 : ([7,6,5,2]++[5,5]).Perm [7,6,5,5,5,2] ∨ ConjugateTable ([7,6,5,2]++[5,5]) [7,6,5,5,5,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x292 : Both (rowsShape [7,6,5,5,5,2]) (six 8 6 6 6 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2]) sixNode43x291 sixAtom5_5x4_2_2_2 (by decide) sixMotion43x97
  exact E

private theorem sixNode43x293 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 6 6 6 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x292 sixAtom1x1 (by decide) sixMotion43x54
  exact E

private theorem sixNode43x294 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 7 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x293 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x114 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 8 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x294 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x295 : Both (rowsShape [7,6,5,2]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion43x96
  exact E

private theorem sixNode43x296 : Both (rowsShape [7,6,5,5,5,2]) (six 8 6 6 6 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2]) sixNode43x295 sixAtom5_5x4_2_2_2 (by decide) sixMotion43x97
  exact E

private theorem sixNode43x297 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 6 6 6 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x296 sixAtom1x1 (by decide) sixMotion43x54
  exact E

private theorem sixNode43x298 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 7 4 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x297 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x115 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 8 5 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x298 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x299 : Both (rowsShape [6,6,4,1]) (six 6 3 3 3 1 1) := by
  have E := six_join (w:=[6,6,4,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion43x44
  exact E

private theorem sixNode43x300 : Both (rowsShape [7,5,5,5,3,2]) (six 8 5 5 5 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x299 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion43x37
  exact E

private theorem sixNode43x301 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 7 7 7 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x300 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x116 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 8 6 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x301 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x302 : Both (rowsShape [4,4,4,2,2,1,1]) (six 6 3 3 3 2 1) := by
  have E := six_join (w:=[4,4,4,2,2,1,1]) sixAtom4_2_2_1x4_1_1_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion43x45
  exact E

private theorem sixNode43x303 : Both (rowsShape [10,8,5,5]) (six 8 5 5 5 4 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x302 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x46
  exact E

private theorem sixNode43x304 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 7 7 7 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x303 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x117 : Both (rowsShape (finiteSourceRows 33)) (six 11 8 8 8 7 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x304 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x305 : Both (rowsShape [7,6,5,5,5,2]) (six 8 7 4 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2]) sixNode43x108 sixAtom5_5_1x4_3_1_1_1_1 (by decide) sixMotion43x53
  exact E

private theorem sixNode43x306 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 7 4 4 4 3) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x305 sixAtom1x1 (by decide) sixMotion43x54
  exact E

private theorem sixNode43x307 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 5 5 5 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x306 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x118 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x307 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x308 : Both (rowsShape [6,6,5,1]) (six 6 4 2 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_3x4_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x59
  exact E

private theorem sixNode43x309 : Both (rowsShape [7,5,5,5,3,2]) (six 8 6 4 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x308 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x310 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 6 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x309 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x119 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x310 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x311 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 6 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x309 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x120 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x311 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x312 : Both (rowsShape [7,5,5]) (six 6 4 2 2 2 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion43x55
  exact E

private theorem sixNode43x313 : Both (rowsShape [7,5,5,5,3,2]) (six 8 6 4 4 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x312 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x314 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 6 6 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x313 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x121 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 7 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x314 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x315 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 6 6 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x313 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x122 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 7 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x315 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x316 : Both (rowsShape [7,5,5,5,3,2]) (six 8 6 4 4 4 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x312 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x317 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 6 6 6 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x316 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x123 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 7 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x317 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x318 : Both (rowsShape [7,6,5,5,3,1,1]) (six 8 6 5 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x105 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x319 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 7 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x318 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x124 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 8 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x319 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x320 : Both (rowsShape [6,6,5,1]) (six 6 4 3 2 2 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x59
  exact E

private theorem sixNode43x321 : Both (rowsShape [7,5,5,5,3,2]) (six 8 6 5 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x320 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x322 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 7 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x321 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x125 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 8 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x322 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x323 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 7 5 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x321 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x126 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 8 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x323 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x324 : Both (rowsShape [7,6,5,5,5]) (six 8 6 5 5 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x219 sixAtom5_5x4_2_2_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x325 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 7 6 5 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x324 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x326 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 7 6 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x325 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x127 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 8 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x326 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x98 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x327 : Both (rowsShape [4,3,3,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion43x98
  exact E

private theorem sixMotion43x99 : ([4,3,3,1]++[3,3,2]).Perm [7,6,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3,2]) [7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x328 : Both (rowsShape [7,6,5,1]) (six 6 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x327 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x99
  exact E

private theorem sixNode43x329 : Both (rowsShape [7,6,5,5,3,1,1]) (six 8 6 6 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x328 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x330 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x329 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x128 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x330 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x331 : Both (rowsShape [7,6,5,5,5]) (six 8 6 6 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x226 sixAtom5_5x4_2_2_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x332 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 7 7 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x331 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x333 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x332 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x129 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x333 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x100 : ([3,3,3,1]++[1]).Perm [5,3,3] ∨ ConjugateTable ([3,3,3,1]++[1]) [5,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x334 : Both (rowsShape [5,3,3]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion43x100
  exact E

private theorem sixMotion43x101 : ([5,3,3]++[4,3,2,1]).Perm [7,6,5,2,1] ∨ ConjugateTable ([5,3,3]++[4,3,2,1]) [7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x335 : Both (rowsShape [7,6,5,2,1]) (six 6 4 4 3 3 1) := by
  have E := six_join (w:=[7,6,5,2,1]) sixNode43x334 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion43x101
  exact E

private theorem sixNode43x336 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 7 7 4 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x335 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x62
  exact E

private theorem sixNode43x337 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 5 4 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x336 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x130 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x337 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x102 : ([3,3,3,1]++[1]).Perm [3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[1]) [3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x338 : Both (rowsShape [3,3,3,1,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion43x102
  exact E

private theorem sixMotion43x103 : ([3,3,3,1,1]++[3,3]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,1,1]++[3,3]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x339 : Both (rowsShape [7,5,5]) (six 6 4 4 1 1 1) := by
  have E := six_join (w:=[7,5,5]) sixNode43x338 sixAtom3_3x2_2_2 (by decide) sixMotion43x103
  exact E

private theorem sixNode43x340 : Both (rowsShape [7,5,5,5,3,2]) (six 8 6 6 3 3 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x339 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion43x34
  exact E

private theorem sixNode43x341 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 5 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x340 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x131 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x341 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x342 : Both (rowsShape [7,6,5,2]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[7,6,5,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_3_3x3_2_2_2_1 (by decide) sixMotion43x96
  exact E

private theorem sixMotion43x104 : ([7,6,5,2]++[1]).Perm [7,6,5,2,1] ∨ ConjugateTable ([7,6,5,2]++[1]) [7,6,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x343 : Both (rowsShape [7,6,5,2,1]) (six 6 4 4 4 2 1) := by
  have E := six_join (w:=[7,6,5,2,1]) sixNode43x342 sixAtom1x1 (by decide) sixMotion43x104
  exact E

private theorem sixNode43x344 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 7 7 5 2 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x343 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x62
  exact E

private theorem sixNode43x345 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 6 3 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x344 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x132 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x345 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x105 : ([7,6,5,2]++[2]).Perm [7,6,5,2,2] ∨ ConjugateTable ([7,6,5,2]++[2]) [7,6,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x346 : Both (rowsShape [7,6,5,2,2]) (six 6 4 4 4 3 1) := by
  have E := six_join (w:=[7,6,5,2,2]) sixNode43x295 sixAtom2x2 (by decide) sixMotion43x105
  exact E

private theorem sixMotion43x106 : ([7,6,5,2,2]++[5,5]).Perm [7,6,5,5,5,2,2] ∨ ConjugateTable ([7,6,5,2,2]++[5,5]) [7,6,5,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x347 : Both (rowsShape [7,6,5,5,5,2,2]) (six 9 7 7 5 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x346 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x106
  exact E

private theorem sixNode43x348 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 6 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x347 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x133 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x348 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x349 : Both (rowsShape [4,4,4,2,2,2]) (six 6 4 4 2 1 1) := by
  have E := six_join (w:=[4,4,4,2,2,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_2_2x3_2_2_1 (by decide) sixMotion43x63
  exact E

private theorem sixNode43x350 : Both (rowsShape [10,8,5,5]) (six 8 6 6 4 3 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x349 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion43x39
  exact E

private theorem sixNode43x351 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 8 8 6 5 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x350 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x134 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x351 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x352 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 9 7 7 6 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x251 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion43x83
  exact E

private theorem sixNode43x353 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 7 2 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x352 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x135 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 8 3 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x353 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x107 : ([5,3,3]++[3,3,2]).Perm [6,6,5,1,1] ∨ ConjugateTable ([5,3,3]++[3,3,2]) [6,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x354 : Both (rowsShape [6,6,5,1,1]) (six 6 4 4 3 1 1) := by
  have E := six_join (w:=[6,6,5,1,1]) sixNode43x334 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion43x107
  exact E

private theorem sixNode43x355 : Both (rowsShape [7,5,5,5,3,2]) (six 8 6 6 5 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x354 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x67
  exact E

private theorem sixNode43x356 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 7 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x355 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x136 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 8 4 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x356 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x108 : ([4,4,2]++[4,1,1]).Perm [4,4,4,2,1,1] ∨ ConjugateTable ([4,4,2]++[4,1,1]) [4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x357 : Both (rowsShape [4,4,4,2,1,1]) (six 5 3 3 2 2 1) := by
  have E := six_join (w:=[4,4,4,2,1,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion43x108
  exact E

private theorem sixMotion43x109 : ([4,4,4,2,1,1]++[4,4]).Perm [4,4,4,4,4,2,1,1] ∨ ConjugateTable ([4,4,4,2,1,1]++[4,4]) [4,4,4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x358 : Both (rowsShape [4,4,4,4,4,2,1,1]) (six 7 5 5 4 2 1) := by
  have E := six_join (w:=[4,4,4,4,4,2,1,1]) sixNode43x357 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x109
  exact E

private theorem sixMotion43x110 : ([4,4,4,4,4,2,1,1]++[2,2]).Perm [10,8,5,5] ∨ ConjugateTable ([4,4,4,4,4,2,1,1]++[2,2]) [10,8,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x359 : Both (rowsShape [10,8,5,5]) (six 8 6 6 5 2 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x358 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x110
  exact E

private theorem sixNode43x360 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 8 8 7 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x359 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x137 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 8 5 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x360 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x111 : ([5,3,2]++[2]).Perm [4,4,2,1,1] ∨ ConjugateTable ([5,3,2]++[2]) [4,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x361 : Both (rowsShape [4,4,2,1,1]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2x2 (by decide) sixMotion43x111
  exact E

private theorem sixMotion43x112 : ([4,4,2,1,1]++[4,4]).Perm [7,5,4,4] ∨ ConjugateTable ([4,4,2,1,1]++[4,4]) [7,5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x362 : Both (rowsShape [7,5,4,4]) (six 6 4 4 4 1 1) := by
  have E := six_join (w:=[7,5,4,4]) sixNode43x361 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x112
  exact E

private theorem sixMotion43x113 : ([7,5,4,4]++[5,2,1]).Perm [7,6,5,5,3,1,1] ∨ ConjugateTable ([7,5,4,4]++[5,2,1]) [7,6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x363 : Both (rowsShape [7,6,5,5,3,1,1]) (six 8 6 6 6 1 1) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x362 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x113
  exact E

private theorem sixNode43x364 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 8 8 8 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x363 sixAtom5_2_2x2_2_2_2_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x138 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 9 3 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x364 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x114 : ([4,2,1,1]++[4,4]).Perm [4,4,4,2,1,1] ∨ ConjugateTable ([4,2,1,1]++[4,4]) [4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x365 : Both (rowsShape [4,4,4,2,1,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,2,1,1]) sixAtom4_2_1_1x3_1_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x114
  exact E

private theorem sixNode43x366 : Both (rowsShape [4,4,4,4,4,2,1,1]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[4,4,4,4,4,2,1,1]) sixNode43x365 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x109
  exact E

private theorem sixNode43x367 : Both (rowsShape [10,8,5,5]) (six 8 6 6 6 1 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x366 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x110
  exact E

private theorem sixNode43x368 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 8 8 8 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x367 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x139 : Both (rowsShape (finiteSourceRows 33)) (six 11 9 9 9 4 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x368 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x369 : Both (rowsShape [7,5,5,5,3,2]) (six 8 7 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x140 ⟨true,sixAtom5_3_2x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x370 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 5 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x369 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x140 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x370 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x371 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 5 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x369 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x141 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x371 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x372 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion43x98
  exact E

private theorem sixNode43x373 : Both (rowsShape [7,6,5,5,3,1,1]) (six 8 7 4 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x134 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x374 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 6 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x373 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x142 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x374 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x375 : Both (rowsShape [6,6,5,1]) (six 6 5 2 2 2 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_3_3x3_3_1_1_1 (by decide) sixMotion43x42
  exact E

private theorem sixNode43x376 : Both (rowsShape [7,5,5,5,3,2]) (six 8 7 4 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x375 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x377 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 6 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x376 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x143 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 7 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x377 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x378 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 6 5 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x376 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x144 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x378 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x115 : ([6,4,4,1]++[4,4,2]).Perm [7,6,5,5,1,1] ∨ ConjugateTable ([6,4,4,1]++[4,4,2]) [7,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x379 : Both (rowsShape [7,6,5,5,1,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,1,1]) sixNode43x26 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion43x115
  exact E

private theorem sixMotion43x116 : ([7,6,5,5,1,1]++[5,3]).Perm [7,6,5,5,5,3,1,1] ∨ ConjugateTable ([7,6,5,5,1,1]++[5,3]) [7,6,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x380 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 9 8 5 5 3 3) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x379 sixAtom5_3x3_3_1_1 (by decide) sixMotion43x116
  exact E

private theorem sixNode43x381 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 6 6 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x380 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x145 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 7 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x381 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x382 : Both (rowsShape [7,6,5,1]) (six 6 5 3 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x372 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x99
  exact E

private theorem sixNode43x383 : Both (rowsShape [7,6,5,5,3,1,1]) (six 8 7 5 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x382 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x384 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 7 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x383 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x146 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 8 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x384 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x385 : Both (rowsShape [5,3,3]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[5,3,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion43x100
  exact E

private theorem sixNode43x386 : Both (rowsShape [7,6,5,2,1]) (six 6 5 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,2,1]) sixNode43x385 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion43x101
  exact E

private theorem sixNode43x387 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 8 6 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x386 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x62
  exact E

private theorem sixNode43x388 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 7 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x387 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x147 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 8 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x388 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x389 : Both (rowsShape [7,6,5]) (six 5 4 3 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x73
  exact E

private theorem sixNode43x390 : Both (rowsShape [7,6,5,5,5]) (six 8 7 6 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x389 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x391 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 8 7 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x390 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x392 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 8 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x391 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x148 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 9 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x392 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x117 : ([4,3,3]++[3,3]).Perm [5,5,5,1] ∨ ConjugateTable ([4,3,3]++[3,3]) [5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x393 : Both (rowsShape [5,5,5,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion43x117
  exact E

private theorem sixMotion43x118 : ([5,5,5,1]++[5,3,1]).Perm [5,5,5,5,3,1,1] ∨ ConjugateTable ([5,5,5,1]++[5,3,1]) [5,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x394 : Both (rowsShape [5,5,5,5,3,1,1]) (six 7 6 6 2 2 2) := by
  have E := six_join (w:=[5,5,5,5,3,1,1]) sixNode43x393 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x118
  exact E

private theorem sixMotion43x119 : ([5,5,5,5,3,1,1]++[5,2,2]).Perm [10,8,6,5,5] ∨ ConjugateTable ([5,5,5,5,3,1,1]++[5,2,2]) [10,8,6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x395 : Both (rowsShape [10,8,6,5,5]) (six 9 8 8 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5]) sixNode43x394 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x119
  exact E

private theorem sixMotion43x120 : ([10,8,6,5,5]++[2,1]).Perm [10,8,6,5,5,2,1] ∨ ConjugateTable ([10,8,6,5,5]++[2,1]) [10,8,6,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x396 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 9 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x395 sixAtom2_1x1_1_1 (by decide) sixMotion43x120
  exact E

private theorem sixPath43x149 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x396 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x121 : ([3,3,3,1]++[3,3,2]).Perm [7,6,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,2]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x397 : Both (rowsShape [7,6,5]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x121
  exact E

private theorem sixNode43x398 : Both (rowsShape [7,6,5,5,5]) (six 8 7 7 3 2 1) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x397 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x399 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 8 8 3 2 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x398 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x400 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 9 4 3 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x399 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x150 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x400 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x122 : ([4,3,2]++[3,3]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x401 : Both (rowsShape [5,5,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion43x122
  exact E

private theorem sixMotion43x123 : ([5,5,4,1]++[4,4,2]).Perm [7,6,5,5,2] ∨ ConjugateTable ([5,5,4,1]++[4,4,2]) [7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x402 : Both (rowsShape [7,6,5,5,2]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[7,6,5,5,2]) sixNode43x401 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x123
  exact E

private theorem sixMotion43x124 : ([7,6,5,5,2]++[5,2]).Perm [7,6,5,5,5,2,2] ∨ ConjugateTable ([7,6,5,5,2]++[5,2]) [7,6,5,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x403 : Both (rowsShape [7,6,5,5,5,2,2]) (six 9 8 8 3 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x402 sixAtom5_2x3_2_2 (by decide) sixMotion43x124
  exact E

private theorem sixNode43x404 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 9 4 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x403 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x151 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x404 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x405 : Both (rowsShape [7,6,5]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion43x121
  exact E

private theorem sixNode43x406 : Both (rowsShape [7,6,5,5,5]) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x405 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x407 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 8 8 4 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x406 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x408 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 9 5 2 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x407 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x152 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x408 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x409 : Both (rowsShape [7,6,5,5,5,2,2]) (six 9 8 8 4 2 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x398 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x74
  exact E

private theorem sixNode43x410 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 9 5 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x409 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x153 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x410 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x125 : ([4,3,2]++[4,3]).Perm [5,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3]) [5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x411 : Both (rowsShape [5,5,4,2]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion43x125
  exact E

private theorem sixMotion43x126 : ([5,5,4,2]++[4,4,2]).Perm [7,7,5,5,2] ∨ ConjugateTable ([5,5,4,2]++[4,4,2]) [7,7,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x412 : Both (rowsShape [7,7,5,5,2]) (six 6 6 6 4 3 1) := by
  have E := six_join (w:=[7,7,5,5,2]) sixNode43x411 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion43x126
  exact E

private theorem sixMotion43x127 : ([7,7,5,5,2]++[5,2]).Perm [7,7,5,5,5,2,2] ∨ ConjugateTable ([7,7,5,5,2]++[5,2]) [7,7,5,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x413 : Both (rowsShape [7,7,5,5,5,2,2]) (six 9 8 8 4 3 1) := by
  have E := six_join (w:=[7,7,5,5,5,2,2]) sixNode43x412 sixAtom5_2x3_2_2 (by decide) sixMotion43x127
  exact E

private theorem sixMotion43x128 : ([7,7,5,5,5,2,2]++[3,1,1]).Perm [10,8,6,5,5,2,2] ∨ ConjugateTable ([7,7,5,5,5,2,2]++[3,1,1]) [10,8,6,5,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x414 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 9 9 5 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x413 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x128
  exact E

private theorem sixPath43x154 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x414 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x415 : Both (rowsShape [7,6,5,5,5,2,2]) (six 9 8 8 5 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x406 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x74
  exact E

private theorem sixNode43x416 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 9 6 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x415 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x155 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x416 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x129 : ([4,4,2]++[4,2]).Perm [4,4,4,2,2] ∨ ConjugateTable ([4,4,2]++[4,2]) [4,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x417 : Both (rowsShape [4,4,4,2,2]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion43x129
  exact E

private theorem sixMotion43x130 : ([4,4,4,2,2]++[4,4]).Perm [7,7,5,5] ∨ ConjugateTable ([4,4,4,2,2]++[4,4]) [7,7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x418 : Both (rowsShape [7,7,5,5]) (six 7 6 6 3 1 1) := by
  have E := six_join (w:=[7,7,5,5]) sixNode43x417 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x130
  exact E

private theorem sixMotion43x131 : ([7,7,5,5]++[5,2,2]).Perm [7,7,5,5,5,2,2] ∨ ConjugateTable ([7,7,5,5]++[5,2,2]) [7,7,5,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x419 : Both (rowsShape [7,7,5,5,5,2,2]) (six 9 8 8 5 2 1) := by
  have E := six_join (w:=[7,7,5,5,5,2,2]) sixNode43x418 sixAtom5_2_2x2_2_2_2_1 (by decide) sixMotion43x131
  exact E

private theorem sixNode43x420 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 9 9 6 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x419 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x128
  exact E

private theorem sixPath43x156 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 7 4 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x420 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x132 : ([4,4,1,1]++[4,3]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,4,1,1]++[4,3]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x421 : Both (rowsShape [4,4,4,3,1,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion43x132
  exact E

private theorem sixNode43x422 : Both (rowsShape [8,6,6,5]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[8,6,6,5]) sixNode43x421 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x82
  exact E

private theorem sixNode43x423 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 9 8 8 6 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x422 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x83
  exact E

private theorem sixNode43x424 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 9 9 7 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x423 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x157 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 8 2 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x424 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x133 : ([7,5,5]++[4,4]).Perm [5,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,5]++[4,4]) [5,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x425 : Both (rowsShape [5,5,5,5,3,1,1]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[5,5,5,5,3,1,1]) sixNode43x172 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x133
  exact E

private theorem sixNode43x426 : Both (rowsShape [10,8,6,5,5]) (six 9 8 8 6 2 1) := by
  have E := six_join (w:=[10,8,6,5,5]) sixNode43x425 sixAtom5_2_2x2_2_2_2_1 (by decide) sixMotion43x119
  exact E

private theorem sixNode43x427 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 9 9 7 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x426 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x89
  exact E

private theorem sixPath43x158 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 8 3 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x427 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x134 : ([4,3,3]++[4,4]).Perm [5,5,5,3] ∨ ConjugateTable ([4,3,3]++[4,4]) [5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x428 : Both (rowsShape [5,5,5,3]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[5,5,5,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x134
  exact E

private theorem sixMotion43x135 : ([5,5,5,3]++[5,2,1]).Perm [5,5,5,5,3,2,1] ∨ ConjugateTable ([5,5,5,3]++[5,2,1]) [5,5,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x429 : Both (rowsShape [5,5,5,5,3,2,1]) (six 7 6 6 5 1 1) := by
  have E := six_join (w:=[5,5,5,5,3,2,1]) sixNode43x428 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x135
  exact E

private theorem sixMotion43x136 : ([5,5,5,5,3,2,1]++[5,2,1]).Perm [10,8,6,5,5] ∨ ConjugateTable ([5,5,5,5,3,2,1]++[5,2,1]) [10,8,6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x430 : Both (rowsShape [10,8,6,5,5]) (six 9 8 8 7 1 1) := by
  have E := six_join (w:=[10,8,6,5,5]) sixNode43x429 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x136
  exact E

private theorem sixNode43x431 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 9 9 8 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x430 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x89
  exact E

private theorem sixPath43x159 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 9 2 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x431 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x432 : Both (rowsShape [8,6,6,5,5,3,1,1]) (six 9 8 8 8 1 1) := by
  have E := six_join (w:=[8,6,6,5,5,3,1,1]) sixNode43x265 sixAtom5_3_1x3_2_2_2 (by decide) sixMotion43x92
  exact E

private theorem sixNode43x433 : Both (rowsShape [10,8,6,5,5,3,1,1]) (six 10 9 9 9 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,3,1,1]) sixNode43x432 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x93
  exact E

private theorem sixPath43x160 : Both (rowsShape (finiteSourceRows 33)) (six 11 10 10 10 1 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x433 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x94
  exact E

private theorem sixMotion43x137 : ([3,3,3,1]++[4,3,1]).Perm [7,5,5,1] ∨ ConjugateTable ([3,3,3,1]++[4,3,1]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x434 : Both (rowsShape [7,5,5,1]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x137
  exact E

private theorem sixMotion43x138 : ([7,5,5,1]++[6,3,1]).Perm [7,6,5,5,3,1,1] ∨ ConjugateTable ([7,5,5,1]++[6,3,1]) [7,6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x435 : Both (rowsShape [7,6,5,5,3,1,1]) (six 8 8 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x434 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion43x138
  exact E

private theorem sixNode43x436 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 5 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x435 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x161 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x436 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x437 : Both (rowsShape [7,5,5,5,3,2]) (six 8 8 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x198 ⟨true,sixAtom5_3_2x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x438 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 5 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x437 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x162 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x438 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x439 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 5 5 5 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x437 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x163 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x439 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x440 : Both (rowsShape [7,6,5,1]) (six 6 6 2 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom4_3_2x3_3_1_1_1 (by decide) sixMotion43x21
  exact E

private theorem sixNode43x441 : Both (rowsShape [7,6,5,5,3,1,1]) (six 8 8 4 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x440 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x442 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 6 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x441 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x164 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x442 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x139 : ([4,3,3]++[3,1]).Perm [5,4,4,1] ∨ ConjugateTable ([4,3,3]++[3,1]) [5,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x443 : Both (rowsShape [5,4,4,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion43x139
  exact E

private theorem sixMotion43x140 : ([5,4,4,1]++[4,4,2]).Perm [7,6,5,5,1] ∨ ConjugateTable ([5,4,4,1]++[4,4,2]) [7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x444 : Both (rowsShape [7,6,5,5,1]) (six 7 7 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,1]) sixNode43x443 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion43x140
  exact E

private theorem sixMotion43x141 : ([7,6,5,5,1]++[5,3,1]).Perm [7,6,5,5,5,3,1,1] ∨ ConjugateTable ([7,6,5,5,1]++[5,3,1]) [7,6,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x445 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 9 9 5 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x444 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x141
  exact E

private theorem sixNode43x446 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 6 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x445 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x165 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x446 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x447 : Both (rowsShape [7,6,5]) (six 5 5 2 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x121
  exact E

private theorem sixNode43x448 : Both (rowsShape [7,6,5,5,5]) (six 8 8 5 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x447 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x449 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 9 6 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x448 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x450 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 7 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x449 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x166 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 8 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x450 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x451 : Both (rowsShape [7,6,5,5,5]) (six 8 8 6 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x226 sixAtom5_5x4_4_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x452 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 9 7 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x451 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x453 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 8 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x452 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x167 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 9 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x453 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x454 : Both (rowsShape [7,6,5,5,5,2,2]) (six 9 9 7 3 3 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x402 sixAtom5_2x3_3_1 (by decide) sixMotion43x124
  exact E

private theorem sixNode43x455 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 8 4 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x454 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x168 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 9 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x455 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x142 : ([3,3,1,1]++[3,3,2]).Perm [7,5,4] ∨ ConjugateTable ([3,3,1,1]++[3,3,2]) [7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x456 : Both (rowsShape [7,5,4]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[7,5,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x142
  exact E

private theorem sixMotion43x143 : ([7,5,4]++[5,4]).Perm [5,5,5,5,3,1,1] ∨ ConjugateTable ([7,5,4]++[5,4]) [5,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x457 : Both (rowsShape [5,5,5,5,3,1,1]) (six 7 7 6 2 2 1) := by
  have E := six_join (w:=[5,5,5,5,3,1,1]) sixNode43x456 sixAtom5_4x3_3_3 (by decide) sixMotion43x143
  exact E

private theorem sixNode43x458 : Both (rowsShape [10,8,6,5,5]) (six 9 9 8 3 3 2) := by
  have E := six_join (w:=[10,8,6,5,5]) sixNode43x457 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x119
  exact E

private theorem sixNode43x459 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 9 3 3 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x458 sixAtom2_1x1_1_1 (by decide) sixMotion43x120
  exact E

private theorem sixPath43x169 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 10 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x459 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x460 : Both (rowsShape [4,4,4,2,2,2,1]) (six 5 5 4 2 2 1) := by
  have E := six_join (w:=[4,4,4,2,2,2,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion43x79
  exact E

private theorem sixNode43x461 : Both (rowsShape [10,8,5,5]) (six 8 8 7 2 2 1) := by
  have E := six_join (w:=[10,8,5,5]) sixNode43x460 sixAtom4_4_1x3_3_3 (by decide) sixMotion43x80
  exact E

private theorem sixNode43x462 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 10 9 4 4 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x461 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion43x40
  exact E

private theorem sixPath43x170 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 10 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x462 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixNode43x463 : Both (rowsShape [7,6,5]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion43x73
  exact E

private theorem sixNode43x464 : Both (rowsShape [7,6,5,5,5]) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x463 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x465 : Both (rowsShape [7,6,5,5,5,2,1]) (six 9 9 9 2 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x464 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x466 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 10 3 2 2) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x465 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x171 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x466 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x467 : Both (rowsShape [7,5,5,5,3,2]) (six 8 8 8 1 1 1) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x230 sixAtom4_4_1x3_3_3 (by decide) sixMotion43x43
  exact E

private theorem sixNode43x468 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 10 3 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x467 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x172 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x468 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x469 : Both (rowsShape [7,6,5,5,5,2,2]) (six 9 9 9 3 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,2,2]) sixNode43x464 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x74
  exact E

private theorem sixNode43x470 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 10 4 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x469 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x29
  exact E

private theorem sixPath43x173 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x470 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x144 : ([4,3,2]++[4,2]).Perm [5,5,3,2] ∨ ConjugateTable ([4,3,2]++[4,2]) [5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x471 : Both (rowsShape [5,5,3,2]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion43x144
  exact E

private theorem sixMotion43x145 : ([5,5,3,2]++[3,3,2]).Perm [7,7,5,2,2] ∨ ConjugateTable ([5,5,3,2]++[3,3,2]) [7,7,5,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x472 : Both (rowsShape [7,7,5,2,2]) (six 6 6 6 2 2 1) := by
  have E := six_join (w:=[7,7,5,2,2]) sixNode43x471 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x145
  exact E

private theorem sixMotion43x146 : ([7,7,5,2,2]++[5,5]).Perm [7,7,5,5,5,2,2] ∨ ConjugateTable ([7,7,5,2,2]++[5,5]) [7,7,5,5,5,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x473 : Both (rowsShape [7,7,5,5,5,2,2]) (six 9 9 9 3 2 1) := by
  have E := six_join (w:=[7,7,5,5,5,2,2]) sixNode43x472 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x146
  exact E

private theorem sixNode43x474 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 10 10 4 3 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x473 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x128
  exact E

private theorem sixPath43x174 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x474 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x147 : ([5,3,1,1]++[5,5]).Perm [5,5,5,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[5,5]) [5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x475 : Both (rowsShape [5,5,5,3,1,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[5,5,5,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x147
  exact E

private theorem sixMotion43x148 : ([5,5,5,3,1,1]++[5,5]).Perm [8,6,6,5,5] ∨ ConjugateTable ([5,5,5,3,1,1]++[5,5]) [8,6,6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x476 : Both (rowsShape [8,6,6,5,5]) (six 8 8 8 4 1 1) := by
  have E := six_join (w:=[8,6,6,5,5]) sixNode43x475 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x148
  exact E

private theorem sixMotion43x149 : ([8,6,6,5,5]++[2,1]).Perm [7,6,5,5,5,3,1,1] ∨ ConjugateTable ([8,6,6,5,5]++[2,1]) [7,6,5,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x477 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 9 9 9 4 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x476 sixAtom2_1x1_1_1 (by decide) sixMotion43x149
  exact E

private theorem sixNode43x478 : Both (rowsShape [10,8,6,5,5,2,1]) (six 10 10 10 5 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x477 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x175 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x478 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x479 : Both (rowsShape [7,7,5,2,2]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[7,7,5,2,2]) sixNode43x471 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion43x145
  exact E

private theorem sixNode43x480 : Both (rowsShape [7,7,5,5,5,2,2]) (six 9 9 9 4 1 1) := by
  have E := six_join (w:=[7,7,5,5,5,2,2]) sixNode43x479 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x146
  exact E

private theorem sixNode43x481 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 10 10 5 2 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x480 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x128
  exact E

private theorem sixPath43x176 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x481 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x150 : ([5,5,5,3,1,1]++[5,5]).Perm [5,5,5,5,5,3,1,1] ∨ ConjugateTable ([5,5,5,3,1,1]++[5,5]) [5,5,5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x482 : Both (rowsShape [5,5,5,5,5,3,1,1]) (six 8 8 8 4 1 1) := by
  have E := six_join (w:=[5,5,5,5,5,3,1,1]) sixNode43x475 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x150
  exact E

private theorem sixMotion43x151 : ([5,5,5,5,5,3,1,1]++[2,2]).Perm [10,8,6,5,5] ∨ ConjugateTable ([5,5,5,5,5,3,1,1]++[2,2]) [10,8,6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x483 : Both (rowsShape [10,8,6,5,5]) (six 9 9 9 5 1 1) := by
  have E := six_join (w:=[10,8,6,5,5]) sixNode43x482 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x151
  exact E

private theorem sixNode43x484 : Both (rowsShape [10,8,6,5,5,2,2]) (six 10 10 10 6 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,2]) sixNode43x483 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x89
  exact E

private theorem sixPath43x177 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 7 2 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x484 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion43x41
  exact E

private theorem sixMotion43x152 : ([5,2,1,1]++[4,4]).Perm [6,4,3,3,1] ∨ ConjugateTable ([5,2,1,1]++[4,4]) [6,4,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x485 : Both (rowsShape [6,4,3,3,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,4,3,3,1]) sixAtom5_2_1_1x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x152
  exact E

private theorem sixMotion43x153 : ([6,4,3,3,1]++[4,3,1]).Perm [8,6,6,3,1,1] ∨ ConjugateTable ([6,4,3,3,1]++[4,3,1]) [8,6,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x486 : Both (rowsShape [8,6,6,3,1,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[8,6,6,3,1,1]) sixNode43x485 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion43x153
  exact E

private theorem sixMotion43x154 : ([8,6,6,3,1,1]++[5,5]).Perm [8,6,6,5,5,3,1,1] ∨ ConjugateTable ([8,6,6,3,1,1]++[5,5]) [8,6,6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x487 : Both (rowsShape [8,6,6,5,5,3,1,1]) (six 9 9 9 6 1 1) := by
  have E := six_join (w:=[8,6,6,5,5,3,1,1]) sixNode43x486 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x154
  exact E

private theorem sixNode43x488 : Both (rowsShape [10,8,6,5,5,3,1,1]) (six 10 10 10 7 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,3,1,1]) sixNode43x487 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x93
  exact E

private theorem sixPath43x178 : Both (rowsShape (finiteSourceRows 33)) (six 11 11 11 8 1 1) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x488 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x94
  exact E

private theorem sixNode43x489 : Both (rowsShape [7,5,5,5,3,2]) (six 9 6 3 3 3 3) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x275 ⟨true,sixAtom5_3_2x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x490 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 5 5 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x489 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x179 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x490 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x491 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 5 5 5 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x489 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x180 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x491 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x492 : Both (rowsShape [7,6,5,5,3,1,1]) (six 9 6 4 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x269 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x493 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 6 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x492 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x181 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x493 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x155 : ([4,3,3]++[3]).Perm [4,4,4,1] ∨ ConjugateTable ([4,3,3]++[3]) [4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x494 : Both (rowsShape [4,4,4,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion43x155
  exact E

private theorem sixMotion43x156 : ([4,4,4,1]++[4,4,2]).Perm [7,6,5,5] ∨ ConjugateTable ([4,4,4,1]++[4,4,2]) [7,6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x495 : Both (rowsShape [7,6,5,5]) (six 8 5 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,5]) sixNode43x494 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion43x156
  exact E

private theorem sixMotion43x157 : ([7,6,5,5]++[5,2,1]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,5]++[5,2,1]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x496 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 7 5 4 3 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x495 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion43x157
  exact E

private theorem sixNode43x497 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 6 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x496 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x182 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 7 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x497 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x498 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 7 5 5 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x495 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x157
  exact E

private theorem sixNode43x499 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 6 6 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x498 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x183 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 7 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x499 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x500 : Both (rowsShape [4,3,3,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion43x98
  exact E

private theorem sixNode43x501 : Both (rowsShape [7,6,5,1]) (six 7 4 3 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x500 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion43x99
  exact E

private theorem sixNode43x502 : Both (rowsShape [7,6,5,5,3,1,1]) (six 9 6 5 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x501 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x503 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 7 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x502 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x184 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 8 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x503 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x158 : ([3,3,2]++[3,3,3]).Perm [6,6,5] ∨ ConjugateTable ([3,3,2]++[3,3,3]) [6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x504 : Both (rowsShape [6,6,5]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x158
  exact E

private theorem sixMotion43x159 : ([6,6,5]++[5,5]).Perm [5,5,5,5,5,2] ∨ ConjugateTable ([6,6,5]++[5,5]) [5,5,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x505 : Both (rowsShape [5,5,5,5,5,2]) (six 8 6 5 4 2 2) := by
  have E := six_join (w:=[5,5,5,5,5,2]) sixNode43x504 sixAtom5_5x4_2_2_2 (by decide) sixMotion43x159
  exact E

private theorem sixMotion43x160 : ([5,5,5,5,5,2]++[1]).Perm [7,6,5,5,5] ∨ ConjugateTable ([5,5,5,5,5,2]++[1]) [7,6,5,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x506 : Both (rowsShape [7,6,5,5,5]) (six 9 6 5 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x505 sixAtom1x1 (by decide) sixMotion43x160
  exact E

private theorem sixNode43x507 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 7 6 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x506 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x508 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 7 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x507 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x185 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 8 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x508 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x509 : Both (rowsShape [7,6,5]) (six 6 3 3 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion43x73
  exact E

private theorem sixNode43x510 : Both (rowsShape [7,6,5,5,5]) (six 9 6 6 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x509 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x511 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 7 7 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x510 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x512 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 8 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x511 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x186 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 9 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x512 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x513 : Both (rowsShape [4,4,4,3,1,1]) (six 6 3 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1_1x4_1_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x81
  exact E

private theorem sixNode43x514 : Both (rowsShape [8,6,6,5]) (six 8 5 5 5 1 1) := by
  have E := six_join (w:=[8,6,6,5]) sixNode43x513 sixAtom4_4x2_2_2_2 (by decide) sixMotion43x82
  exact E

private theorem sixNode43x515 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 10 7 7 7 1 1) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x514 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x83
  exact E

private theorem sixNode43x516 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 8 8 8 1 1) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x515 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x187 : Both (rowsShape (finiteSourceRows 33)) (six 12 9 9 9 2 2) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x516 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x517 : Both (rowsShape [7,5,5,1]) (six 6 4 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom3_3_3_1x4_2_1_1_1_1 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x137
  exact E

private theorem sixNode43x518 : Both (rowsShape [7,6,5,5,3,1,1]) (six 9 7 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x517 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion43x138
  exact E

private theorem sixNode43x519 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 9 5 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x518 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x188 : Both (rowsShape (finiteSourceRows 33)) (six 12 10 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x519 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x520 : Both (rowsShape [7,5,5,5,3,2]) (six 9 7 3 3 3 2) := by
  have E := six_join (w:=[7,5,5,5,3,2]) sixNode43x312 ⟨true,sixAtom5_3_2x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x34
  exact E

private theorem sixNode43x521 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 9 5 5 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x520 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion43x35
  exact E

private theorem sixPath43x189 : Both (rowsShape (finiteSourceRows 33)) (six 12 10 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x521 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x161 : ([4,3,3]++[2]).Perm [4,3,3,2] ∨ ConjugateTable ([4,3,3]++[2]) [4,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x522 : Both (rowsShape [4,3,3,2]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion43x161
  exact E

private theorem sixNode43x523 : Both (rowsShape [7,6,5,1]) (six 7 5 2 2 2 1) := by
  have E := six_join (w:=[7,6,5,1]) sixNode43x522 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion43x15
  exact E

private theorem sixNode43x524 : Both (rowsShape [7,6,5,5,3,1,1]) (six 9 7 4 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x523 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion43x57
  exact E

private theorem sixNode43x525 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 9 6 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x524 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x190 : Both (rowsShape (finiteSourceRows 33)) (six 12 10 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x525 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x526 : Both (rowsShape [7,6,5,5,5]) (six 9 7 4 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x447 sixAtom5_5x4_2_2_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x527 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 8 5 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x526 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x528 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 9 6 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x527 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x191 : Both (rowsShape (finiteSourceRows 33)) (six 12 10 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x528 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x529 : Both (rowsShape [7,6,5]) (six 6 4 2 2 2 2) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_3_1x4_2_1_1_1_1 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x121
  exact E

private theorem sixNode43x530 : Both (rowsShape [7,6,5,5,5]) (six 9 7 5 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x529 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x531 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 8 6 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x530 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x532 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 9 7 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x531 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x192 : Both (rowsShape (finiteSourceRows 33)) (six 12 10 8 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x532 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x162 : ([4,3,1]++[4,3]).Perm [5,4,4,2] ∨ ConjugateTable ([4,3,1]++[4,3]) [5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x533 : Both (rowsShape [5,4,4,2]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,4,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_3x3_2_2 (by decide) sixMotion43x162
  exact E

private theorem sixMotion43x163 : ([5,4,4,2]++[4,4,1]).Perm [7,6,5,5,1] ∨ ConjugateTable ([5,4,4,2]++[4,4,1]) [7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x534 : Both (rowsShape [7,6,5,5,1]) (six 7 6 5 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,1]) sixNode43x533 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x163
  exact E

private theorem sixMotion43x164 : ([7,6,5,5,1]++[5,2]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,6,5,5,1]++[5,2]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x535 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 8 7 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x534 sixAtom5_2x3_2_2 (by decide) sixMotion43x164
  exact E

private theorem sixNode43x536 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 9 8 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x535 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x193 : Both (rowsShape (finiteSourceRows 33)) (six 12 10 9 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x536 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x537 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 10 4 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x369 ⟨true,sixAtom6_2_1_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x35
  exact E

private theorem sixPath43x194 : Both (rowsShape (finiteSourceRows 33)) (six 12 11 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x537 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x538 : Both (rowsShape [7,5,5,1]) (six 6 5 2 2 2 1) := by
  have E := six_join (w:=[7,5,5,1]) sixNode43x372 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion43x50
  exact E

private theorem sixNode43x539 : Both (rowsShape [7,6,5,5,3,1,1]) (six 9 8 3 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,3,1,1]) sixNode43x538 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion43x138
  exact E

private theorem sixNode43x540 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 10 5 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x539 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion43x58
  exact E

private theorem sixPath43x195 : Both (rowsShape (finiteSourceRows 33)) (six 12 11 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x540 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x541 : Both (rowsShape [7,6,5,5,1,1]) (six 7 6 3 3 3 3) := by
  have E := six_join (w:=[7,6,5,5,1,1]) sixNode43x26 sixAtom4_4_2x3_3_1_1_1_1 (by decide) sixMotion43x115
  exact E

private theorem sixNode43x542 : Both (rowsShape [7,6,5,5,5,3,1,1]) (six 10 9 4 4 3 3) := by
  have E := six_join (w:=[7,6,5,5,5,3,1,1]) sixNode43x541 sixAtom5_3x3_3_1_1 (by decide) sixMotion43x116
  exact E

private theorem sixNode43x543 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 10 5 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x542 sixAtom2_2x1_1_1_1 (by decide) sixMotion43x78
  exact E

private theorem sixPath43x196 : Both (rowsShape (finiteSourceRows 33)) (six 12 11 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x543 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x165 : ([4,3,2]++[3,1]).Perm [5,4,3,1] ∨ ConjugateTable ([4,3,2]++[3,1]) [5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x544 : Both (rowsShape [5,4,3,1]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,3,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion43x165
  exact E

private theorem sixMotion43x166 : ([5,4,3,1]++[3,3,2]).Perm [7,6,5,2,1] ∨ ConjugateTable ([5,4,3,1]++[3,3,2]) [7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x545 : Both (rowsShape [7,6,5,2,1]) (six 7 6 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,2,1]) sixNode43x544 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion43x166
  exact E

private theorem sixNode43x546 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 9 5 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x545 sixAtom5_5x3_3_3_1 (by decide) sixMotion43x62
  exact E

private theorem sixNode43x547 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 10 6 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x546 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x197 : Both (rowsShape (finiteSourceRows 33)) (six 12 11 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x547 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x548 : Both (rowsShape [7,6,5,5,5]) (six 9 8 5 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x389 sixAtom5_5x4_4_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x549 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 9 6 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x548 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x550 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 10 7 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x549 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x198 : Both (rowsShape (finiteSourceRows 33)) (six 12 11 8 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x550 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x551 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 11 4 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x437 ⟨true,sixAtom6_2_1_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x35
  exact E

private theorem sixPath43x199 : Both (rowsShape (finiteSourceRows 33)) (six 12 12 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x551 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x552 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 10 4 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x444 sixAtom5_2x3_3_1 (by decide) sixMotion43x164
  exact E

private theorem sixNode43x553 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 11 5 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x552 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x200 : Both (rowsShape (finiteSourceRows 33)) (six 12 12 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x553 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x554 : Both (rowsShape [7,6,5,5,5]) (six 9 9 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x447 sixAtom5_5x4_4_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x555 : Both (rowsShape [7,6,5,5,5,2,1]) (six 10 10 5 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x554 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x556 : Both (rowsShape [10,8,6,5,5,2,1]) (six 11 11 6 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x555 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x201 : Both (rowsShape (finiteSourceRows 33)) (six 12 12 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x556 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x557 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 9 4 4 4 4) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x489 ⟨true,sixAtom6_2_1_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x35
  exact E

private theorem sixPath43x202 : Both (rowsShape (finiteSourceRows 33)) (six 13 10 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x557 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x558 : Both (rowsShape [7,6,5,5]) (six 9 6 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,5]) sixNode43x494 sixAtom4_4_2x3_3_1_1_1_1 (by decide) sixMotion43x156
  exact E

private theorem sixNode43x559 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 8 4 3 3 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x558 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion43x157
  exact E

private theorem sixNode43x560 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 9 5 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x559 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x203 : Both (rowsShape (finiteSourceRows 33)) (six 13 10 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x560 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x561 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 8 4 4 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x558 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion43x157
  exact E

private theorem sixNode43x562 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 9 5 5 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x561 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x204 : Both (rowsShape (finiteSourceRows 33)) (six 13 10 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x562 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x563 : Both (rowsShape [5,5,5,5,5,2]) (six 9 7 4 3 2 2) := by
  have E := six_join (w:=[5,5,5,5,5,2]) sixNode43x504 sixAtom5_5x5_3_1_1 (by decide) sixMotion43x159
  exact E

private theorem sixNode43x564 : Both (rowsShape [7,6,5,5,5]) (six 10 7 4 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x563 sixAtom1x1 (by decide) sixMotion43x160
  exact E

private theorem sixNode43x565 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 8 5 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x564 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x566 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 9 6 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x565 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x205 : Both (rowsShape (finiteSourceRows 33)) (six 13 10 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x566 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x567 : Both (rowsShape [7,6,5,5,5]) (six 10 7 5 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x509 sixAtom5_5x4_4_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x568 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 8 6 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x567 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x569 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 9 7 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x568 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x206 : Both (rowsShape (finiteSourceRows 33)) (six 13 10 8 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x569 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x570 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 10 4 4 4 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x520 ⟨true,sixAtom6_2_1_1x3_3_1_1_1_1 true⟩ (by decide) sixMotion43x35
  exact E

private theorem sixPath43x207 : Both (rowsShape (finiteSourceRows 33)) (six 13 11 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x570 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x571 : Both (rowsShape [7,6,5,5,5]) (six 10 8 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x447 sixAtom5_5x5_3_1_1 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x572 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 9 4 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x571 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x573 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 10 5 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x572 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x208 : Both (rowsShape (finiteSourceRows 33)) (six 13 11 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x573 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x574 : Both (rowsShape [7,6,5,5,5]) (six 10 8 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x529 sixAtom5_5x4_4_2 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x575 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 9 5 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x574 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x576 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 10 6 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x575 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x209 : Both (rowsShape (finiteSourceRows 33)) (six 13 11 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x576 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x577 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 10 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x444 sixAtom5_2x4_3 (by decide) sixMotion43x164
  exact E

private theorem sixNode43x578 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 11 4 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x577 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x210 : Both (rowsShape (finiteSourceRows 33)) (six 13 12 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x578 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x167 : ([4,3,3]++[4,1]).Perm [5,4,4,2] ∨ ConjugateTable ([4,3,3]++[4,1]) [5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x579 : Both (rowsShape [5,4,4,2]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[5,4,4,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_1x3_2 (by decide) sixMotion43x167
  exact E

private theorem sixNode43x580 : Both (rowsShape [7,6,5,5,1]) (six 8 7 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,1]) sixNode43x579 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion43x163
  exact E

private theorem sixNode43x581 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 10 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x580 sixAtom5_2x3_3_1 (by decide) sixMotion43x164
  exact E

private theorem sixNode43x582 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 11 5 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x581 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x211 : Both (rowsShape (finiteSourceRows 33)) (six 13 12 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x582 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x583 : Both (rowsShape [7,6,5,5,1]) (six 8 8 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,1]) sixNode43x443 sixAtom4_4_2x3_3_1_1_1_1 (by decide) sixMotion43x140
  exact E

private theorem sixNode43x584 : Both (rowsShape [7,6,5,5,5,2,1]) (six 11 11 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x583 sixAtom5_2x3_3_1 (by decide) sixMotion43x164
  exact E

private theorem sixNode43x585 : Both (rowsShape [10,8,6,5,5,2,1]) (six 12 12 4 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x584 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x212 : Both (rowsShape (finiteSourceRows 33)) (six 13 13 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x585 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x586 : Both (rowsShape [7,6,5,5,5,2,1]) (six 12 9 3 3 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x558 sixAtom5_2_1x3_3_1_1 (by decide) sixMotion43x157
  exact E

private theorem sixNode43x587 : Both (rowsShape [10,8,6,5,5,2,1]) (six 13 10 4 4 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x586 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x213 : Both (rowsShape (finiteSourceRows 33)) (six 14 11 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x587 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x588 : Both (rowsShape [5,5,5,5,5,2]) (six 10 8 3 2 2 2) := by
  have E := six_join (w:=[5,5,5,5,5,2]) sixNode43x504 sixAtom5_5x6_4 (by decide) sixMotion43x159
  exact E

private theorem sixNode43x589 : Both (rowsShape [7,6,5,5,5]) (six 11 8 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x588 sixAtom1x1 (by decide) sixMotion43x160
  exact E

private theorem sixNode43x590 : Both (rowsShape [7,6,5,5,5,2,1]) (six 12 9 4 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x589 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x591 : Both (rowsShape [10,8,6,5,5,2,1]) (six 13 10 5 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x590 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x214 : Both (rowsShape (finiteSourceRows 33)) (six 14 11 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x591 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x592 : Both (rowsShape [7,6,5,5,5]) (six 11 9 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5]) sixNode43x447 sixAtom5_5x6_4 (by decide) sixMotion43x71
  exact E

private theorem sixNode43x593 : Both (rowsShape [7,6,5,5,5,2,1]) (six 12 10 3 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x592 sixAtom2_1x1_1_1 (by decide) sixMotion43x72
  exact E

private theorem sixNode43x594 : Both (rowsShape [10,8,6,5,5,2,1]) (six 13 11 4 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x593 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x215 : Both (rowsShape (finiteSourceRows 33)) (six 14 12 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x594 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixMotion43x168 : ([5,4,4,1]++[4,4,1]).Perm [7,5,5,5,1] ∨ ConjugateTable ([5,4,4,1]++[4,4,1]) [7,5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode43x595 : Both (rowsShape [7,5,5,5,1]) (six 8 7 2 2 2 2) := by
  have E := six_join (w:=[7,5,5,5,1]) sixNode43x443 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion43x168
  exact E

private theorem sixMotion43x169 : ([7,5,5,5,1]++[6,2]).Perm [7,6,5,5,5,2,1] ∨ ConjugateTable ([7,5,5,5,1]++[6,2]) [7,6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode43x596 : Both (rowsShape [7,6,5,5,5,2,1]) (six 12 11 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x595 sixAtom6_2x4_4 (by decide) sixMotion43x169
  exact E

private theorem sixNode43x597 : Both (rowsShape [10,8,6,5,5,2,1]) (six 13 12 3 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x596 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x216 : Both (rowsShape (finiteSourceRows 33)) (six 14 13 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x597 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

private theorem sixNode43x598 : Both (rowsShape [7,6,5,5,5,2,1]) (six 13 10 2 2 2 2) := by
  have E := six_join (w:=[7,6,5,5,5,2,1]) sixNode43x558 sixAtom5_2_1x4_4 (by decide) sixMotion43x157
  exact E

private theorem sixNode43x599 : Both (rowsShape [10,8,6,5,5,2,1]) (six 14 11 3 3 3 3) := by
  have E := six_join (w:=[10,8,6,5,5,2,1]) sixNode43x598 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x6
  exact E

private theorem sixPath43x217 : Both (rowsShape (finiteSourceRows 33)) (six 15 12 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 33)) sixNode43x599 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion43x3
  exact E

theorem sixEx43_valid : ∀ x ∈ sixEx43, SixLabel.valid 33 x := by
  simp only [sixEx43,List.forall_mem_cons]
  exact ⟨sixPath43x0,
    sixPath43x1,
    sixPath43x2,
    sixPath43x3,
    sixPath43x4,
    sixPath43x5,
    sixPath43x6,
    sixPath43x7,
    sixPath43x8,
    sixPath43x9,
    sixPath43x10,
    sixPath43x11,
    sixPath43x12,
    sixPath43x13,
    sixPath43x14,
    sixPath43x15,
    sixPath43x16,
    sixPath43x17,
    sixPath43x18,
    sixPath43x19,
    sixPath43x20,
    sixPath43x21,
    sixPath43x22,
    sixPath43x23,
    sixPath43x24,
    sixPath43x25,
    sixPath43x26,
    sixPath43x27,
    sixPath43x28,
    sixPath43x29,
    sixPath43x30,
    sixPath43x31,
    sixPath43x32,
    sixPath43x33,
    sixPath43x34,
    sixPath43x35,
    sixPath43x36,
    sixPath43x37,
    sixPath43x38,
    sixPath43x39,
    sixPath43x40,
    sixPath43x41,
    sixPath43x42,
    sixPath43x43,
    sixPath43x44,
    sixPath43x45,
    sixPath43x46,
    sixPath43x47,
    sixPath43x48,
    sixPath43x49,
    sixPath43x50,
    sixPath43x51,
    sixPath43x52,
    sixPath43x53,
    sixPath43x54,
    sixPath43x55,
    sixPath43x56,
    sixPath43x57,
    sixPath43x58,
    sixPath43x59,
    sixPath43x60,
    sixPath43x61,
    sixPath43x62,
    sixPath43x63,
    sixPath43x64,
    sixPath43x65,
    sixPath43x66,
    sixPath43x67,
    sixPath43x68,
    sixPath43x69,
    sixPath43x70,
    sixPath43x71,
    sixPath43x72,
    sixPath43x73,
    sixPath43x74,
    sixPath43x75,
    sixPath43x76,
    sixPath43x77,
    sixPath43x78,
    sixPath43x79,
    sixPath43x80,
    sixPath43x81,
    sixPath43x82,
    sixPath43x83,
    sixPath43x84,
    sixPath43x85,
    sixPath43x86,
    sixPath43x87,
    sixPath43x88,
    sixPath43x89,
    sixPath43x90,
    sixPath43x91,
    sixPath43x92,
    sixPath43x93,
    sixPath43x94,
    sixPath43x95,
    sixPath43x96,
    sixPath43x97,
    sixPath43x98,
    sixPath43x99,
    sixPath43x100,
    sixPath43x101,
    sixPath43x102,
    sixPath43x103,
    sixPath43x104,
    sixPath43x105,
    sixPath43x106,
    sixPath43x107,
    sixPath43x108,
    sixPath43x109,
    sixPath43x110,
    sixPath43x111,
    sixPath43x112,
    sixPath43x113,
    sixPath43x114,
    sixPath43x115,
    sixPath43x116,
    sixPath43x117,
    sixPath43x118,
    sixPath43x119,
    sixPath43x120,
    sixPath43x121,
    sixPath43x122,
    sixPath43x123,
    sixPath43x124,
    sixPath43x125,
    sixPath43x126,
    sixPath43x127,
    sixPath43x128,
    sixPath43x129,
    sixPath43x130,
    sixPath43x131,
    sixPath43x132,
    sixPath43x133,
    sixPath43x134,
    sixPath43x135,
    sixPath43x136,
    sixPath43x137,
    sixPath43x138,
    sixPath43x139,
    sixPath43x140,
    sixPath43x141,
    sixPath43x142,
    sixPath43x143,
    sixPath43x144,
    sixPath43x145,
    sixPath43x146,
    sixPath43x147,
    sixPath43x148,
    sixPath43x149,
    sixPath43x150,
    sixPath43x151,
    sixPath43x152,
    sixPath43x153,
    sixPath43x154,
    sixPath43x155,
    sixPath43x156,
    sixPath43x157,
    sixPath43x158,
    sixPath43x159,
    sixPath43x160,
    sixPath43x161,
    sixPath43x162,
    sixPath43x163,
    sixPath43x164,
    sixPath43x165,
    sixPath43x166,
    sixPath43x167,
    sixPath43x168,
    sixPath43x169,
    sixPath43x170,
    sixPath43x171,
    sixPath43x172,
    sixPath43x173,
    sixPath43x174,
    sixPath43x175,
    sixPath43x176,
    sixPath43x177,
    sixPath43x178,
    sixPath43x179,
    sixPath43x180,
    sixPath43x181,
    sixPath43x182,
    sixPath43x183,
    sixPath43x184,
    sixPath43x185,
    sixPath43x186,
    sixPath43x187,
    sixPath43x188,
    sixPath43x189,
    sixPath43x190,
    sixPath43x191,
    sixPath43x192,
    sixPath43x193,
    sixPath43x194,
    sixPath43x195,
    sixPath43x196,
    sixPath43x197,
    sixPath43x198,
    sixPath43x199,
    sixPath43x200,
    sixPath43x201,
    sixPath43x202,
    sixPath43x203,
    sixPath43x204,
    sixPath43x205,
    sixPath43x206,
    sixPath43x207,
    sixPath43x208,
    sixPath43x209,
    sixPath43x210,
    sixPath43x211,
    sixPath43x212,
    sixPath43x213,
    sixPath43x214,
    sixPath43x215,
    sixPath43x216,
    sixPath43x217,by simp⟩

#print axioms sixEx43_valid
end
end KiwiLean.S0047.FiniteCore
