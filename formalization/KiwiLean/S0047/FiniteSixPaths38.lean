import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion37
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 38. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion38x0 : ([4,3,1]++[5,4,3]).Perm [6,5,5,3,1] ∨ ConjugateTable ([4,3,1]++[5,4,3]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x0 : Both (rowsShape [6,5,5,3,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion38x0
  exact E

private theorem sixMotion38x1 : ([6,5,5,3,1]++[5,4,2,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,3,1]++[5,4,2,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x1 : Both (rowsShape [9,7,6,5,4,1]) (six 6 6 5 5 5 5) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x0 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x1
  exact E

private theorem sixMotion38x2 : ([9,7,6,5,4,1]++[3,2,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,5,4,1]++[3,2,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x0 : Both (rowsShape (finiteSourceRows 28)) (six 7 7 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x3 : ([5,4,2]++[5,3,1]).Perm [6,5,4,3,2] ∨ ConjugateTable ([5,4,2]++[5,3,1]) [6,5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x2 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x3
  exact E

private theorem sixMotion38x4 : ([6,5,4,3,2]++[5,5,1,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,4,3,2]++[5,5,1,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x3 : Both (rowsShape [9,7,6,5,4,1]) (six 6 6 6 5 5 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x2 sixAtom5_5_1_1x2_2_2_2_2_2 (by decide) sixMotion38x4
  exact E

private theorem sixPath38x1 : Both (rowsShape (finiteSourceRows 28)) (six 7 7 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x5 : ([5,3,3,1]++[4,4]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,3,3,1]++[4,4]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x4 : Both (rowsShape [6,5,5,3,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom4_4x2_2_2_2 (by decide) sixMotion38x5
  exact E

private theorem sixNode38x5 : Both (rowsShape [9,7,6,5,4,1]) (six 6 6 6 6 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x4 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x1
  exact E

private theorem sixPath38x2 : Both (rowsShape (finiteSourceRows 28)) (six 7 7 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x6 : ([5,4,2]++[5,4,1]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x6 : Both (rowsShape [5,5,4,4,2,1]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x6
  exact E

private theorem sixMotion38x7 : ([5,5,4,4,2,1]++[3,2,1]).Perm [9,7,5,4,2] ∨ ConjugateTable ([5,5,4,4,2,1]++[3,2,1]) [9,7,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x7 : Both (rowsShape [9,7,5,4,2]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,5,4,2]) sixNode38x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x7
  exact E

private theorem sixMotion38x8 : ([9,7,5,4,2]++[6,3,1,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,5,4,2]++[6,3,1,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x3 : Both (rowsShape (finiteSourceRows 28)) (six 7 7 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x7 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x8
  exact E

private theorem sixMotion38x9 : ([5,4,2]++[4,4,3]).Perm [6,6,5,4,1] ∨ ConjugateTable ([5,4,2]++[4,4,3]) [6,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x8 : Both (rowsShape [6,6,5,4,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion38x9
  exact E

private theorem sixMotion38x10 : ([6,6,5,4,1]++[5,3,2,1]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,6,5,4,1]++[5,3,2,1]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x9 : Both (rowsShape [9,7,6,5,4,2]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x8 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x10
  exact E

private theorem sixMotion38x11 : ([9,7,6,5,4,2]++[3,1,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,5,4,2]++[3,1,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x4 : Both (rowsShape (finiteSourceRows 28)) (six 7 7 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x9 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x12 : ([4,3,3,1,1]++[2]).Perm [4,3,3,2,1,1] ∨ ConjugateTable ([4,3,3,1,1]++[2]) [4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x10 : Both (rowsShape [4,3,3,2,1,1]) (six 4 2 2 2 2 2) := by
  have E := six_join (w:=[4,3,3,2,1,1]) sixAtom4_3_3_1_1x2_2_2_2_2_2 sixAtom2x2 (by decide) sixMotion38x12
  exact E

private theorem sixMotion38x13 : ([4,3,3,2,1,1]++[5,4,3]).Perm [9,7,6,3,1] ∨ ConjugateTable ([4,3,3,2,1,1]++[5,4,3]) [9,7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x11 : Both (rowsShape [9,7,6,3,1]) (six 6 4 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,3,1]) sixNode38x10 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion38x13
  exact E

private theorem sixMotion38x14 : ([9,7,6,3,1]++[5,4,2,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,3,1]++[5,4,2,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x5 : Both (rowsShape (finiteSourceRows 28)) (six 8 6 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x11 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x14
  exact E

private theorem sixMotion38x15 : ([5,3,1]++[4,4,3]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,3,1]++[4,4,3]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x12 : Both (rowsShape [6,5,5,3,1]) (six 5 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_1x3_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion38x15
  exact E

private theorem sixNode38x13 : Both (rowsShape [9,7,6,5,4,1]) (six 7 6 5 5 5 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x12 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x1
  exact E

private theorem sixPath38x6 : Both (rowsShape (finiteSourceRows 28)) (six 8 7 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x16 : ([4,3,3]++[5,4,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([4,3,3]++[5,4,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x14 : Both (rowsShape [6,5,5,3,1]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x16
  exact E

private theorem sixNode38x15 : Both (rowsShape [9,7,6,5,4,1]) (six 7 6 6 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x14 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x1
  exact E

private theorem sixPath38x7 : Both (rowsShape (finiteSourceRows 28)) (six 8 7 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x17 : ([5,4,1]++[4,4,3]).Perm [6,5,5,4,1] ∨ ConjugateTable ([5,4,1]++[4,4,3]) [6,5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x16 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion38x17
  exact E

private theorem sixMotion38x18 : ([6,5,5,4,1]++[5,3,2,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,4,1]++[5,3,2,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x17 : Both (rowsShape [9,7,6,5,4,1]) (six 7 6 6 5 5 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x16 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x18
  exact E

private theorem sixPath38x8 : Both (rowsShape (finiteSourceRows 28)) (six 8 7 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x19 : ([4,4,3]++[5,4,1]).Perm [6,5,5,4,1] ∨ ConjugateTable ([4,4,3]++[5,4,1]) [6,5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x18 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x19
  exact E

private theorem sixNode38x19 : Both (rowsShape [9,7,6,5,4,1]) (six 7 6 6 6 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x18 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x18
  exact E

private theorem sixPath38x9 : Both (rowsShape (finiteSourceRows 28)) (six 8 7 7 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x20 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x19
  exact E

private theorem sixNode38x21 : Both (rowsShape [9,7,6,5,4,1]) (six 7 6 6 6 5 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x20 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x18
  exact E

private theorem sixPath38x10 : Both (rowsShape (finiteSourceRows 28)) (six 8 7 7 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x20 : ([3,3,2,2,1]++[3,3,3,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,2,2,1]++[3,3,3,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x22 : Both (rowsShape [9,7,5]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[9,7,5]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion38x20
  exact E

private theorem sixMotion38x21 : ([9,7,5]++[6,4,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([9,7,5]++[6,4,1]) [9,7,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x23 : Both (rowsShape [9,7,6,5,4,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x22 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion38x21
  exact E

private theorem sixPath38x11 : Both (rowsShape (finiteSourceRows 28)) (six 8 7 7 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x22 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x24 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x22
  exact E

private theorem sixMotion38x23 : ([6,5,3]++[4,3,1]).Perm [6,5,5,3,2,1] ∨ ConjugateTable ([6,5,3]++[4,3,1]) [6,5,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x25 : Both (rowsShape [6,5,5,3,2,1]) (six 5 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,3,2,1]) sixNode38x24 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion38x23
  exact E

private theorem sixMotion38x24 : ([6,5,5,3,2,1]++[5,4,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,3,2,1]++[5,4,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x26 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 5 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x25 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x24
  exact E

private theorem sixPath38x12 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x27 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 5 5 5 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x25 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x24
  exact E

private theorem sixPath38x13 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x25 : ([6,5,3]++[4,4,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,3]++[4,4,1]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x28 : Both (rowsShape [6,5,5,4,2,1]) (six 5 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode38x24 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion38x25
  exact E

private theorem sixMotion38x26 : ([6,5,5,4,2,1]++[5,3,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,4,2,1]++[5,3,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x29 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 6 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x28 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x26
  exact E

private theorem sixPath38x14 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x27 : ([3,3,2]++[3,3,3]).Perm [6,6,5] ∨ ConjugateTable ([3,3,2]++[3,3,3]) [6,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x30 : Both (rowsShape [6,6,5]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion38x27
  exact E

private theorem sixMotion38x28 : ([6,6,5]++[5,4,1]).Perm [6,5,5,5,4,2] ∨ ConjugateTable ([6,6,5]++[5,4,1]) [6,5,5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x31 : Both (rowsShape [6,5,5,5,4,2]) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x30 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixMotion38x29 : ([6,5,5,5,4,2]++[3,1,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,5,4,2]++[3,1,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x32 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 6 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x31 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x15 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 7 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x33 : Both (rowsShape [6,5,5,5,4,2]) (six 6 6 5 4 4 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x30 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x34 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 6 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x33 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x16 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x30 : ([3,2,2,1]++[2,2]).Perm [6,5,1] ∨ ConjugateTable ([3,2,2,1]++[2,2]) [6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x35 : Both (rowsShape [6,5,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[6,5,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion38x30
  exact E

private theorem sixMotion38x31 : ([6,5,1]++[5,4,1]).Perm [6,5,5,4,1,1] ∨ ConjugateTable ([6,5,1]++[5,4,1]) [6,5,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x36 : Both (rowsShape [6,5,5,4,1,1]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,4,1,1]) sixNode38x35 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x31
  exact E

private theorem sixMotion38x32 : ([6,5,5,4,1,1]++[5,3,2]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,4,1,1]++[5,3,2]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x37 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 6 6 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x36 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion38x32
  exact E

private theorem sixPath38x17 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 7 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x38 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 6 6 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x36 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x32
  exact E

private theorem sixPath38x18 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 7 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x39 : Both (rowsShape [6,5,5,4,1,1]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,4,1,1]) sixNode38x35 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x31
  exact E

private theorem sixNode38x40 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 6 6 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x39 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x32
  exact E

private theorem sixPath38x19 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 7 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x33 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x41 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x33
  exact E

private theorem sixMotion38x34 : ([6,4,3]++[4,4,2]).Perm [6,6,5,4,1,1] ∨ ConjugateTable ([6,4,3]++[4,4,2]) [6,6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x42 : Both (rowsShape [6,6,5,4,1,1]) (six 5 5 4 4 4 1) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode38x41 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion38x34
  exact E

private theorem sixMotion38x35 : ([6,6,5,4,1,1]++[5,3,2]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,6,5,4,1,1]++[5,3,2]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x43 : Both (rowsShape [9,7,6,5,4,2]) (six 7 7 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x42 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x35
  exact E

private theorem sixPath38x20 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 7 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x43 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x36 : ([4,3,2]++[5,3,1]).Perm [5,4,3,3,2,1] ∨ ConjugateTable ([4,3,2]++[5,3,1]) [5,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x44 : Both (rowsShape [5,4,3,3,2,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[5,4,3,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x36
  exact E

private theorem sixMotion38x37 : ([5,4,3,3,2,1]++[5,3,1]).Perm [9,7,6,3,2] ∨ ConjugateTable ([5,4,3,3,2,1]++[5,3,1]) [9,7,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x45 : Both (rowsShape [9,7,6,3,2]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,3,2]) sixNode38x44 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x37
  exact E

private theorem sixMotion38x38 : ([9,7,6,3,2]++[5,4,1,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,3,2]++[5,4,1,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x21 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x45 ⟨true,sixAtom5_4_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x38
  exact E

private theorem sixMotion38x39 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x46 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion38x39
  exact E

private theorem sixMotion38x40 : ([6,5,2]++[5,3,1]).Perm [6,5,5,3,2,1] ∨ ConjugateTable ([6,5,2]++[5,3,1]) [6,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x47 : Both (rowsShape [6,5,5,3,2,1]) (six 5 5 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,2,1]) sixNode38x46 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x40
  exact E

private theorem sixNode38x48 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 7 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x47 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x24
  exact E

private theorem sixPath38x22 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x49 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 7 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x47 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x24
  exact E

private theorem sixPath38x23 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x41 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x50 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion38x41
  exact E

private theorem sixMotion38x42 : ([6,4,2]++[3,2,1]).Perm [6,5,3,2,1,1] ∨ ConjugateTable ([6,4,2]++[3,2,1]) [6,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x51 : Both (rowsShape [6,5,3,2,1,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,3,2,1,1]) sixNode38x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x42
  exact E

private theorem sixMotion38x43 : ([6,5,3,2,1,1]++[4,3,3]).Perm [9,7,6,3,2,1] ∨ ConjugateTable ([6,5,3,2,1,1]++[4,3,3]) [9,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x52 : Both (rowsShape [9,7,6,3,2,1]) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=[9,7,6,3,2,1]) sixNode38x51 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion38x43
  exact E

private theorem sixMotion38x44 : ([9,7,6,3,2,1]++[5,4,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,3,2,1]++[5,4,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x24 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x52 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x44
  exact E

private theorem sixMotion38x45 : ([4,3,2]++[3,1,1]).Perm [6,4,3,1] ∨ ConjugateTable ([4,3,2]++[3,1,1]) [6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x53 : Both (rowsShape [6,4,3,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x45
  exact E

private theorem sixMotion38x46 : ([6,4,3,1]++[4,4]).Perm [6,5,5,4,1,1] ∨ ConjugateTable ([6,4,3,1]++[4,4]) [6,5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x54 : Both (rowsShape [6,5,5,4,1,1]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,5,4,1,1]) sixNode38x53 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x46
  exact E

private theorem sixNode38x55 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 7 6 3 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x54 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion38x32
  exact E

private theorem sixPath38x25 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x56 : Both (rowsShape [9,7,6,5,4,1]) (six 7 7 7 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x54 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x32
  exact E

private theorem sixPath38x26 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x47 : ([6,5,2]++[4,3,3]).Perm [6,6,5,3,2,1] ∨ ConjugateTable ([6,5,2]++[4,3,3]) [6,6,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x57 : Both (rowsShape [6,6,5,3,2,1]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[6,6,5,3,2,1]) sixNode38x46 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion38x47
  exact E

private theorem sixMotion38x48 : ([6,6,5,3,2,1]++[5,4,1]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,6,5,3,2,1]++[5,4,1]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x58 : Both (rowsShape [9,7,6,5,4,2]) (six 7 7 7 6 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x57 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x48
  exact E

private theorem sixPath38x27 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x58 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x49 : ([5,3,2]++[4,3,1]).Perm [6,5,4,2,1] ∨ ConjugateTable ([5,3,2]++[4,3,1]) [6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x59 : Both (rowsShape [6,5,4,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x49
  exact E

private theorem sixMotion38x50 : ([6,5,4,2,1]++[3,3,3,1]).Perm [9,7,6,3,2,1] ∨ ConjugateTable ([6,5,4,2,1]++[3,3,3,1]) [9,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x60 : Both (rowsShape [9,7,6,3,2,1]) (six 6 6 6 6 2 2) := by
  have E := six_join (w:=[9,7,6,3,2,1]) sixNode38x59 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion38x50
  exact E

private theorem sixPath38x28 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 8 3 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x60 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x44
  exact E

private theorem sixPath38x29 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 8 4 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x60 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x44
  exact E

private theorem sixNode38x61 : Both (rowsShape [9,7,6,3,2,1]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,6,3,2,1]) sixNode38x59 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion38x50
  exact E

private theorem sixPath38x30 : Both (rowsShape (finiteSourceRows 28)) (six 8 8 8 8 5 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x61 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x44
  exact E

private theorem sixMotion38x51 : ([5,4,3]++[4,3,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,4,3]++[4,3,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x62 : Both (rowsShape [6,5,5,3,1]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion38x51
  exact E

private theorem sixNode38x63 : Both (rowsShape [9,7,6,5,4,1]) (six 8 5 5 5 5 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x62 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x1
  exact E

private theorem sixPath38x31 : Both (rowsShape (finiteSourceRows 28)) (six 9 6 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x52 : ([3,3,2]++[3,3,1]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x64 : Both (rowsShape [3,3,3,3,2,1]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x52
  exact E

private theorem sixMotion38x53 : ([3,3,3,3,2,1]++[3,3,1]).Perm [9,7,6] ∨ ConjugateTable ([3,3,3,3,2,1]++[3,3,1]) [9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x65 : Both (rowsShape [9,7,6]) (six 6 4 3 3 3 3) := by
  have E := six_join (w:=[9,7,6]) sixNode38x64 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x53
  exact E

private theorem sixMotion38x54 : ([9,7,6]++[5,4,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([9,7,6]++[5,4,1]) [9,7,6,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x66 : Both (rowsShape [9,7,6,5,4,1]) (six 8 6 5 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x65 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x32 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x67 : Both (rowsShape [9,7,6,5,4,1]) (six 8 6 5 5 5 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x65 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x33 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x55 : ([5,3,3]++[4,4,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,3,3]++[4,4,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x68 : Both (rowsShape [6,5,5,3,1]) (six 6 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_3_3x4_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion38x55
  exact E

private theorem sixNode38x69 : Both (rowsShape [9,7,6,5,4,1]) (six 8 6 6 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x68 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x1
  exact E

private theorem sixPath38x34 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x69 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x56 : ([6,4,1]++[4,3,3]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,4,1]++[4,3,3]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x70 : Both (rowsShape [6,5,5,3,1,1]) (six 6 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_4_1x4_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion38x56
  exact E

private theorem sixMotion38x57 : ([6,5,5,3,1,1]++[5,4,2]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,3,1,1]++[5,4,2]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x71 : Both (rowsShape [9,7,6,5,4,1]) (six 8 6 6 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x70 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x57
  exact E

private theorem sixPath38x35 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 7 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x72 : Both (rowsShape [6,5,5,3,1,1]) (six 6 4 4 3 3 1) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_4_1x4_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion38x56
  exact E

private theorem sixNode38x73 : Both (rowsShape [9,7,6,5,4,1]) (six 8 6 6 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x72 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x57
  exact E

private theorem sixPath38x36 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x73 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x58 : ([5,3,2]++[3,3,1]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,2]++[3,3,1]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x74 : Both (rowsShape [6,5,4,1,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,4,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x58
  exact E

private theorem sixMotion38x59 : ([6,5,4,1,1]++[1]).Perm [6,3,3,3,2,1] ∨ ConjugateTable ([6,5,4,1,1]++[1]) [6,3,3,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x75 : Both (rowsShape [6,3,3,3,2,1]) (six 5 3 3 3 2 2) := by
  have E := six_join (w:=[6,3,3,3,2,1]) sixNode38x74 sixAtom1x1 (by decide) sixMotion38x59
  exact E

private theorem sixMotion38x60 : ([6,3,3,3,2,1]++[5,4,1]).Perm [9,7,6,3,2,1] ∨ ConjugateTable ([6,3,3,3,2,1]++[5,4,1]) [9,7,6,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x76 : Both (rowsShape [9,7,6,3,2,1]) (six 7 5 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,3,2,1]) sixNode38x75 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x60
  exact E

private theorem sixPath38x37 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 7 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x76 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x44
  exact E

private theorem sixPath38x38 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 7 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x76 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x44
  exact E

private theorem sixNode38x77 : Both (rowsShape [9,7,6,3,2,1]) (six 7 5 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,3,2,1]) sixNode38x75 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x60
  exact E

private theorem sixPath38x39 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 7 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x77 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x44
  exact E

private theorem sixNode38x78 : Both (rowsShape [6,6,5,4,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[6,6,5,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_3x3_2_2_2_2 (by decide) sixMotion38x9
  exact E

private theorem sixMotion38x61 : ([6,6,5,4,1]++[1]).Perm [6,6,5,4,1,1] ∨ ConjugateTable ([6,6,5,4,1]++[1]) [6,6,5,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x79 : Both (rowsShape [6,6,5,4,1,1]) (six 6 4 4 4 4 1) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode38x78 sixAtom1x1 (by decide) sixMotion38x61
  exact E

private theorem sixNode38x80 : Both (rowsShape [9,7,6,5,4,2]) (six 8 6 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x79 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x35
  exact E

private theorem sixPath38x40 : Both (rowsShape (finiteSourceRows 28)) (six 9 7 7 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x80 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x62 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x81 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x62
  exact E

private theorem sixMotion38x63 : ([6,5,4]++[4,3,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,4]++[4,3,1]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x82 : Both (rowsShape [6,5,5,4,2,1]) (six 6 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode38x81 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion38x63
  exact E

private theorem sixNode38x83 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 5 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x82 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x26
  exact E

private theorem sixPath38x41 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x84 : Both (rowsShape [9,7,6]) (six 6 5 3 3 3 2) := by
  have E := six_join (w:=[9,7,6]) sixNode38x64 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion38x53
  exact E

private theorem sixNode38x85 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x84 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x42 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x86 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x84 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x43 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x87 : Both (rowsShape [6,5,5,5,4,2]) (six 7 6 5 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x30 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion38x28
  exact E

private theorem sixNode38x88 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x87 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x44 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x64 : ([4,3,1]++[3,3,3]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,1]++[3,3,3]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x89 : Both (rowsShape [6,5,5,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion38x64
  exact E

private theorem sixMotion38x65 : ([6,5,5,1]++[5,4]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5,1]++[5,4]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x90 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x89 sixAtom5_4x3_2_2_2 (by decide) sixMotion38x65
  exact E

private theorem sixMotion38x66 : ([6,5,5,5,4,1]++[3,2,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,5,4,1]++[3,2,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x91 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x90 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x45 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x91 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x92 : Both (rowsShape [6,5,5,5,4,2]) (six 7 6 5 4 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x30 sixAtom5_4_1x3_2_2_2_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x93 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 6 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x92 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x46 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 7 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x67 : ([3,3,2]++[3,1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x94 : Both (rowsShape [3,3,3,2,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion38x67
  exact E

private theorem sixMotion38x68 : ([3,3,3,2,1]++[3,3,3,1]).Perm [9,7,6] ∨ ConjugateTable ([3,3,3,2,1]++[3,3,3,1]) [9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x95 : Both (rowsShape [9,7,6]) (six 6 5 4 3 3 1) := by
  have E := six_join (w:=[9,7,6]) sixNode38x94 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion38x68
  exact E

private theorem sixNode38x96 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x95 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x47 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x97 : Both (rowsShape [6,6,5]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion38x27
  exact E

private theorem sixNode38x98 : Both (rowsShape [6,5,5,5,4,2]) (six 7 6 5 5 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x97 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x99 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 6 6 3 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x98 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x48 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 7 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x100 : Both (rowsShape [6,5,5,5,4,2]) (six 7 6 5 5 3 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x97 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x101 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 6 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x100 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x49 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 7 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x101 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x69 : ([3,3,2]++[3,2]).Perm [5,5,3] ∨ ConjugateTable ([3,3,2]++[3,2]) [5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x102 : Both (rowsShape [5,5,3]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion38x69
  exact E

private theorem sixMotion38x70 : ([5,5,3]++[5,4,1]).Perm [6,5,5,4,3] ∨ ConjugateTable ([5,5,3]++[5,4,1]) [6,5,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x103 : Both (rowsShape [6,5,5,4,3]) (six 6 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,4,3]) sixNode38x102 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x70
  exact E

private theorem sixMotion38x71 : ([6,5,5,4,3]++[6,2,1,1]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,5,5,4,3]++[6,2,1,1]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x104 : Both (rowsShape [9,7,6,5,4,2]) (six 8 7 6 6 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x103 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion38x71
  exact E

private theorem sixPath38x50 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 7 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x104 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x72 : ([3,3,3,1]++[3,3]).Perm [6,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3]) [6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x105 : Both (rowsShape [6,5,5]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion38x72
  exact E

private theorem sixMotion38x73 : ([6,5,5]++[5,4,1]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5]++[5,4,1]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x106 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 6 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x105 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x107 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 7 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x51 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x108 : Both (rowsShape [6,5,5,5,4,1]) (six 7 6 6 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x105 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x109 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 7 4 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x52 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x74 : ([4,3,2]++[3,3,3]).Perm [6,6,5,1] ∨ ConjugateTable ([4,3,2]++[3,3,3]) [6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x110 : Both (rowsShape [6,6,5,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion38x74
  exact E

private theorem sixMotion38x75 : ([6,6,5,1]++[5,4]).Perm [6,5,5,5,4,2] ∨ ConjugateTable ([6,6,5,1]++[5,4]) [6,5,5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x111 : Both (rowsShape [6,5,5,5,4,2]) (six 7 6 6 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x110 sixAtom5_4x3_2_2_2 (by decide) sixMotion38x75
  exact E

private theorem sixNode38x112 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 7 5 3 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x111 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x53 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x76 : ([3,3,3,1]++[2,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,3,1]++[2,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x113 : Both (rowsShape [6,4,3]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion38x76
  exact E

private theorem sixMotion38x77 : ([6,4,3]++[4,4,1]).Perm [6,5,5,4,1,1] ∨ ConjugateTable ([6,4,3]++[4,4,1]) [6,5,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x114 : Both (rowsShape [6,5,5,4,1,1]) (six 6 5 5 3 2 1) := by
  have E := six_join (w:=[6,5,5,4,1,1]) sixNode38x113 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion38x77
  exact E

private theorem sixNode38x115 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 7 5 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x114 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x32
  exact E

private theorem sixPath38x54 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x116 : Both (rowsShape [6,6,5,4,1,1]) (six 6 5 5 3 3 1) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode38x113 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion38x34
  exact E

private theorem sixNode38x117 : Both (rowsShape [9,7,6,5,4,2]) (six 8 7 7 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x116 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x35
  exact E

private theorem sixPath38x55 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x117 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixNode38x118 : Both (rowsShape [6,4,3,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion38x45
  exact E

private theorem sixNode38x119 : Both (rowsShape [6,5,5,4,1,1]) (six 6 5 5 4 1 1) := by
  have E := six_join (w:=[6,5,5,4,1,1]) sixNode38x118 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x46
  exact E

private theorem sixNode38x120 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 7 6 2 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x119 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion38x32
  exact E

private theorem sixPath38x56 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x121 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 7 6 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x119 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x32
  exact E

private theorem sixPath38x57 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x121 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x78 : ([4,3,2]++[4,3,3]).Perm [6,6,5,2] ∨ ConjugateTable ([4,3,2]++[4,3,3]) [6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x122 : Both (rowsShape [6,6,5,2]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion38x78
  exact E

private theorem sixMotion38x79 : ([6,6,5,2]++[5,4]).Perm [6,6,5,5,4,2] ∨ ConjugateTable ([6,6,5,2]++[5,4]) [6,6,5,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x123 : Both (rowsShape [6,6,5,5,4,2]) (six 7 6 6 5 3 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x122 sixAtom5_4x3_2_2_2 (by decide) sixMotion38x79
  exact E

private theorem sixMotion38x80 : ([6,6,5,5,4,2]++[3,1,1]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,6,5,5,4,2]++[3,1,1]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x124 : Both (rowsShape [9,7,6,5,4,2]) (six 8 7 7 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x123 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x58 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x124 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x81 : ([4,3,2,1]++[3,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x125 : Both (rowsShape [6,5,3,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion38x81
  exact E

private theorem sixMotion38x82 : ([6,5,3,1]++[4,4]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,3,1]++[4,4]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x126 : Both (rowsShape [6,5,5,4,2,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode38x125 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x82
  exact E

private theorem sixNode38x127 : Both (rowsShape [9,7,6,5,4,1]) (six 8 7 7 7 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x126 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion38x26
  exact E

private theorem sixPath38x59 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 8 3 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x83 : ([4,3,2,1]++[4,4]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x128 : Both (rowsShape [6,5,4,3]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x83
  exact E

private theorem sixMotion38x84 : ([6,5,4,3]++[3,2]).Perm [6,6,5,3,2,1] ∨ ConjugateTable ([6,5,4,3]++[3,2]) [6,6,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x129 : Both (rowsShape [6,6,5,3,2,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[6,6,5,3,2,1]) sixNode38x128 sixAtom3_2x2_1_1_1 (by decide) sixMotion38x84
  exact E

private theorem sixNode38x130 : Both (rowsShape [9,7,6,5,4,2]) (six 8 7 7 7 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x129 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x48
  exact E

private theorem sixPath38x60 : Both (rowsShape (finiteSourceRows 28)) (six 9 8 8 8 4 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x130 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixNode38x131 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x25 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x24
  exact E

private theorem sixPath38x61 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x132 : Both (rowsShape [6,5,5,5,4,2]) (six 7 7 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x30 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x133 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x132 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x62 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x133 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x134 : Both (rowsShape [3,3,3,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion38x67
  exact E

private theorem sixNode38x135 : Both (rowsShape [9,7,6]) (six 6 6 3 3 2 2) := by
  have E := six_join (w:=[9,7,6]) sixNode38x134 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion38x68
  exact E

private theorem sixNode38x136 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x135 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x63 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x137 : Both (rowsShape [6,6,5]) (six 5 5 2 2 2 1) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x3_3_1_1_1 (by decide) sixMotion38x27
  exact E

private theorem sixNode38x138 : Both (rowsShape [6,5,5,5,4,2]) (six 7 7 4 4 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x137 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x139 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x138 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x64 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x140 : Both (rowsShape [6,5,5,5,4,2]) (six 7 7 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x137 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x141 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x140 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x65 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x142 : Both (rowsShape [6,5,5]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x143 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x142 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x144 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x66 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x144 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x145 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 6 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x89 sixAtom5_4x3_3_3 (by decide) sixMotion38x65
  exact E

private theorem sixNode38x146 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 7 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x67 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 8 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x147 : Both (rowsShape [6,5,5,5,4,2]) (six 7 7 7 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x110 sixAtom5_4x3_3_3 (by decide) sixMotion38x75
  exact E

private theorem sixNode38x148 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 8 3 3 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x147 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x68 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x85 : ([3,3,2,1]++[4,3]).Perm [6,5,4,1] ∨ ConjugateTable ([3,3,2,1]++[4,3]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x149 : Both (rowsShape [6,5,4,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion38x85
  exact E

private theorem sixMotion38x86 : ([6,5,4,1]++[5,5]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,4,1]++[5,5]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x150 : Both (rowsShape [6,5,5,5,4,1]) (six 7 7 7 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x149 sixAtom5_5x3_3_3_1 (by decide) sixMotion38x86
  exact E

private theorem sixNode38x151 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 8 4 2 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x150 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x69 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x87 : ([4,3,2]++[4,3,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x152 : Both (rowsShape [6,5,4,2]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion38x87
  exact E

private theorem sixMotion38x88 : ([6,5,4,2]++[5,5]).Perm [6,5,5,5,4,2] ∨ ConjugateTable ([6,5,4,2]++[5,5]) [6,5,5,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x153 : Both (rowsShape [6,5,5,5,4,2]) (six 7 7 7 3 2 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x152 sixAtom5_5x3_3_3_1 (by decide) sixMotion38x88
  exact E

private theorem sixNode38x154 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 8 4 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x153 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x70 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x154 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x155 : Both (rowsShape [6,6,5,5,4,2]) (six 7 7 7 3 3 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x122 sixAtom5_4x3_3_3 (by decide) sixMotion38x79
  exact E

private theorem sixNode38x156 : Both (rowsShape [9,7,6,5,4,2]) (six 8 8 8 4 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x155 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x71 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x156 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixNode38x157 : Both (rowsShape [6,5,4,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x87
  exact E

private theorem sixNode38x158 : Both (rowsShape [6,5,5,5,4,2]) (six 7 7 7 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x157 sixAtom5_5x3_3_3_1 (by decide) sixMotion38x88
  exact E

private theorem sixNode38x159 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 8 5 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x158 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x72 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x89 : ([4,3,2]++[4,3,2]).Perm [6,6,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,2]) [6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x160 : Both (rowsShape [6,6,4,2]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[6,6,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion38x89
  exact E

private theorem sixMotion38x90 : ([6,6,4,2]++[5,5]).Perm [6,6,5,5,4,2] ∨ ConjugateTable ([6,6,4,2]++[5,5]) [6,6,5,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x161 : Both (rowsShape [6,6,5,5,4,2]) (six 7 7 7 4 2 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x160 sixAtom5_5x3_3_3_1 (by decide) sixMotion38x90
  exact E

private theorem sixNode38x162 : Both (rowsShape [9,7,6,5,4,2]) (six 8 8 8 5 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x161 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x73 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x162 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x91 : ([6,5,4,1]++[4,4]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,4,1]++[4,4]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x163 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x149 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x91
  exact E

private theorem sixMotion38x92 : ([6,5,5,5,2,1]++[4,3,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,5,2,1]++[4,3,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x164 : Both (rowsShape [9,7,6,5,4,1]) (six 8 8 8 6 1 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x163 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x92
  exact E

private theorem sixPath38x74 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x164 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x93 : ([4,3,2]++[4,3]).Perm [5,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3]) [5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x165 : Both (rowsShape [5,5,4,2]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion38x93
  exact E

private theorem sixMotion38x94 : ([5,5,4,2]++[4,4]).Perm [6,6,5,5,2] ∨ ConjugateTable ([5,5,4,2]++[4,4]) [6,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x166 : Both (rowsShape [6,6,5,5,2]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[6,6,5,5,2]) sixNode38x165 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x94
  exact E

private theorem sixMotion38x95 : ([6,6,5,5,2]++[4,3,1,1]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,6,5,5,2]++[4,3,1,1]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x167 : Both (rowsShape [9,7,6,5,4,2]) (six 8 8 8 6 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x166 sixAtom4_3_1_1x2_2_2_2_1 (by decide) sixMotion38x95
  exact E

private theorem sixPath38x75 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 7 3 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x167 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x96 : ([6,5,4,2]++[4,4]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,4,2]++[4,4]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x168 : Both (rowsShape [6,6,5,5,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode38x157 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x96
  exact E

private theorem sixMotion38x97 : ([6,6,5,5,2,1]++[4,3,1]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,6,5,5,2,1]++[4,3,1]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x169 : Both (rowsShape [9,7,6,5,4,2]) (six 8 8 8 7 1 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x168 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x97
  exact E

private theorem sixPath38x76 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 8 2 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x169 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x98 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x170 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion38x98
  exact E

private theorem sixMotion38x99 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x171 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode38x170 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x99
  exact E

private theorem sixMotion38x100 : ([6,5,4,4,2,1]++[4,3,1]).Perm [9,7,6,5,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[4,3,1]) [9,7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x172 : Both (rowsShape [9,7,6,5,2,1]) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=[9,7,6,5,2,1]) sixNode38x171 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x100
  exact E

private theorem sixMotion38x101 : ([9,7,6,5,2,1]++[4,3,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,5,2,1]++[4,3,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x77 : Both (rowsShape (finiteSourceRows 28)) (six 9 9 9 9 1 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x172 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x101
  exact E

private theorem sixMotion38x102 : ([4,4,3]++[4,3,1]).Perm [6,5,5,3] ∨ ConjugateTable ([4,4,3]++[4,3,1]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x173 : Both (rowsShape [6,5,5,3]) (six 6 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion38x102
  exact E

private theorem sixMotion38x103 : ([6,5,5,3]++[1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([6,5,5,3]++[1]) [6,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x174 : Both (rowsShape [6,5,5,3,1]) (six 7 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixNode38x173 sixAtom1x1 (by decide) sixMotion38x103
  exact E

private theorem sixNode38x175 : Both (rowsShape [9,7,6,5,4,1]) (six 9 5 5 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x174 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion38x1
  exact E

private theorem sixPath38x78 : Both (rowsShape (finiteSourceRows 28)) (six 10 6 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x175 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x104 : ([5,4,2]++[4,3,1]).Perm [5,4,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[4,3,1]) [5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x176 : Both (rowsShape [5,4,4,3,2,1]) (six 5 3 3 3 3 2) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion38x104
  exact E

private theorem sixMotion38x105 : ([5,4,4,3,2,1]++[3,3,1]).Perm [9,7,6,3,1] ∨ ConjugateTable ([5,4,4,3,2,1]++[3,3,1]) [9,7,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x177 : Both (rowsShape [9,7,6,3,1]) (six 7 4 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,3,1]) sixNode38x176 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x105
  exact E

private theorem sixMotion38x106 : ([9,7,6,3,1]++[1]).Perm [9,7,6,3,1,1] ∨ ConjugateTable ([9,7,6,3,1]++[1]) [9,7,6,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x178 : Both (rowsShape [9,7,6,3,1,1]) (six 8 4 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,3,1,1]) sixNode38x177 sixAtom1x1 (by decide) sixMotion38x106
  exact E

private theorem sixMotion38x107 : ([9,7,6,3,1,1]++[5,4,2]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,3,1,1]++[5,4,2]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x79 : Both (rowsShape (finiteSourceRows 28)) (six 10 6 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x178 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x107
  exact E

private theorem sixMotion38x108 : ([6,5,4]++[5,2,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,4]++[5,2,1]) [6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x179 : Both (rowsShape [6,5,5,4,2,1]) (six 7 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode38x81 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion38x108
  exact E

private theorem sixNode38x180 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 5 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x179 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x26
  exact E

private theorem sixPath38x80 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x180 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x181 : Both (rowsShape [6,6,5]) (six 6 3 2 2 2 2) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x4_1_1_1_1_1 (by decide) sixMotion38x27
  exact E

private theorem sixNode38x182 : Both (rowsShape [6,5,5,5,4,2]) (six 8 5 4 4 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x181 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x183 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x182 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x81 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x183 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x184 : Both (rowsShape [6,5,5,5,4,2]) (six 8 5 4 4 4 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x181 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x185 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x184 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x82 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x185 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x109 : ([3,2,2,2,1]++[2]).Perm [6,5,1] ∨ ConjugateTable ([3,2,2,2,1]++[2]) [6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x186 : Both (rowsShape [6,5,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[6,5,1]) sixAtom3_2_2_2_1x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion38x109
  exact E

private theorem sixMotion38x110 : ([6,5,1]++[5,3,1]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,5,1]++[5,3,1]) [6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x187 : Both (rowsShape [6,5,5,3,1,1]) (six 7 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode38x186 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion38x110
  exact E

private theorem sixNode38x188 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x187 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x57
  exact E

private theorem sixPath38x83 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x188 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x189 : Both (rowsShape [6,5,5]) (six 6 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x190 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x189 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x191 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x190 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x84 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x191 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x192 : Both (rowsShape [6,5,5,5,4,1]) (six 8 5 5 4 3 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x189 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x193 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 6 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x192 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x85 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 7 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x193 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x111 : ([3,3,3,1]++[2]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,3,1]++[2]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x194 : Both (rowsShape [3,3,3,2,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion38x111
  exact E

private theorem sixNode38x195 : Both (rowsShape [9,7,6]) (six 7 4 4 3 3 1) := by
  have E := six_join (w:=[9,7,6]) sixNode38x194 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion38x68
  exact E

private theorem sixNode38x196 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x195 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x86 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x112 : ([3,3,2,1,1]++[3]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2,1,1]++[3]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x197 : Both (rowsShape [6,4,3]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion38x112
  exact E

private theorem sixNode38x198 : Both (rowsShape [6,5,5,4,1,1]) (six 7 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,5,4,1,1]) sixNode38x197 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion38x77
  exact E

private theorem sixNode38x199 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 6 6 3 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x198 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion38x32
  exact E

private theorem sixPath38x87 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 7 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x199 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x200 : Both (rowsShape [9,7,6,5,4,1]) (six 9 6 6 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x198 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x32
  exact E

private theorem sixPath38x88 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 7 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x201 : Both (rowsShape [6,6,5,4,1,1]) (six 7 4 4 4 3 1) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode38x197 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion38x34
  exact E

private theorem sixNode38x202 : Both (rowsShape [9,7,6,5,4,2]) (six 9 6 6 6 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x201 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x35
  exact E

private theorem sixPath38x89 : Both (rowsShape (finiteSourceRows 28)) (six 10 7 7 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x202 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x113 : ([6,5,4]++[4,4,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,4]++[4,4,1]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x203 : Both (rowsShape [6,5,5,5,2,1]) (six 7 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x81 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion38x113
  exact E

private theorem sixNode38x204 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x203 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion38x92
  exact E

private theorem sixPath38x90 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x204 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x205 : Both (rowsShape [6,5,5,5,4,2]) (six 8 6 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x30 ⟨true,sixAtom5_4_1x4_2_1_1_1_1 true⟩ (by decide) sixMotion38x28
  exact E

private theorem sixNode38x206 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x205 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x91 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x207 : Both (rowsShape [6,5,5]) (six 6 4 2 2 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x208 : Both (rowsShape [6,5,5,5,4,1]) (six 8 6 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x207 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x209 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x208 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x92 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x210 : Both (rowsShape [6,5,5,5,4,1]) (six 8 6 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x207 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x211 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x210 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x93 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x211 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x212 : Both (rowsShape [6,6,5]) (six 6 4 2 2 2 1) := by
  have E := six_join (w:=[6,6,5]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_3x4_2_1_1_1 (by decide) sixMotion38x27
  exact E

private theorem sixNode38x213 : Both (rowsShape [6,5,5,5,4,2]) (six 8 6 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x212 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x214 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x213 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x94 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x214 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x215 : Both (rowsShape [6,5,5]) (six 6 4 3 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x216 : Both (rowsShape [6,5,5,5,4,1]) (six 8 6 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x215 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x217 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x216 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x95 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x217 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x114 : ([4,3,3]++[3,3,1]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,3]++[3,3,1]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x218 : Both (rowsShape [6,5,5,1]) (six 5 3 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x114
  exact E

private theorem sixNode38x219 : Both (rowsShape [6,5,5,5,4,1]) (six 8 6 6 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x218 sixAtom5_4x3_3_3 (by decide) sixMotion38x65
  exact E

private theorem sixNode38x220 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 7 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x219 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x96 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 8 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x220 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x115 : ([4,3,2,1]++[3,3]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x221 : Both (rowsShape [6,5,4,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion38x115
  exact E

private theorem sixNode38x222 : Both (rowsShape [6,5,5,5,2,1]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x221 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x91
  exact E

private theorem sixNode38x223 : Both (rowsShape [9,7,6,5,4,1]) (six 9 7 7 7 1 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x222 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x92
  exact E

private theorem sixPath38x97 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 8 8 2 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x223 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x116 : ([4,3,2,1]++[4,2]).Perm [6,5,3,2] ∨ ConjugateTable ([4,3,2,1]++[4,2]) [6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x224 : Both (rowsShape [6,5,3,2]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,3,2]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_2x3_1_1_1 (by decide) sixMotion38x116
  exact E

private theorem sixMotion38x117 : ([6,5,3,2]++[4,4]).Perm [6,6,5,4,2,1] ∨ ConjugateTable ([6,5,3,2]++[4,4]) [6,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x225 : Both (rowsShape [6,6,5,4,2,1]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[6,6,5,4,2,1]) sixNode38x224 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x117
  exact E

private theorem sixMotion38x118 : ([6,6,5,4,2,1]++[5,3,1]).Perm [9,7,6,5,4,2] ∨ ConjugateTable ([6,6,5,4,2,1]++[5,3,1]) [9,7,6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x226 : Both (rowsShape [9,7,6,5,4,2]) (six 9 7 7 7 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x225 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion38x118
  exact E

private theorem sixPath38x98 : Both (rowsShape (finiteSourceRows 28)) (six 10 8 8 8 3 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x226 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixNode38x227 : Both (rowsShape [6,5,5,5,2,1]) (six 7 6 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x81 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion38x113
  exact E

private theorem sixNode38x228 : Both (rowsShape [9,7,6,5,4,1]) (six 9 8 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x227 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion38x92
  exact E

private theorem sixPath38x99 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x228 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x229 : Both (rowsShape [6,5,5,1]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x114
  exact E

private theorem sixNode38x230 : Both (rowsShape [6,5,5,5,4,1]) (six 8 7 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x229 sixAtom5_4x3_3_2_1 (by decide) sixMotion38x65
  exact E

private theorem sixNode38x231 : Both (rowsShape [9,7,6,5,4,1]) (six 9 8 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x230 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x100 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x231 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x232 : Both (rowsShape [6,5,5,5,4,1]) (six 8 7 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x229 sixAtom5_4x3_3_3 (by decide) sixMotion38x65
  exact E

private theorem sixNode38x233 : Both (rowsShape [9,7,6,5,4,1]) (six 9 8 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x232 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x101 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x233 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x234 : Both (rowsShape [6,5,5,5,4,1]) (six 8 7 7 2 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x105 sixAtom5_4_1x3_3_3_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x235 : Both (rowsShape [9,7,6,5,4,1]) (six 9 8 8 3 2 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x234 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x102 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x235 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x119 : ([4,3,3]++[4,3,1]).Perm [6,5,5,2] ∨ ConjugateTable ([4,3,3]++[4,3,1]) [6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x236 : Both (rowsShape [6,5,5,2]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[6,5,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion38x119
  exact E

private theorem sixMotion38x120 : ([6,5,5,2]++[5,4]).Perm [6,5,5,5,4,2] ∨ ConjugateTable ([6,5,5,2]++[5,4]) [6,5,5,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x237 : Both (rowsShape [6,5,5,5,4,2]) (six 8 7 7 2 2 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x236 sixAtom5_4x3_3_3 (by decide) sixMotion38x120
  exact E

private theorem sixNode38x238 : Both (rowsShape [9,7,6,5,4,1]) (six 9 8 8 3 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x237 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x103 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x238 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x121 : ([4,3,3]++[4,3]).Perm [5,5,5,2] ∨ ConjugateTable ([4,3,3]++[4,3]) [5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x239 : Both (rowsShape [5,5,5,2]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion38x121
  exact E

private theorem sixMotion38x122 : ([5,5,5,2]++[6,4]).Perm [6,5,5,5,4,2] ∨ ConjugateTable ([5,5,5,2]++[6,4]) [6,5,5,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x240 : Both (rowsShape [6,5,5,5,4,2]) (six 8 7 7 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x239 sixAtom6_4x3_3_3_1 (by decide) sixMotion38x122
  exact E

private theorem sixNode38x241 : Both (rowsShape [9,7,6,5,4,1]) (six 9 8 8 4 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x240 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x104 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x241 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x123 : ([6,5,5,2]++[6,4]).Perm [6,6,5,5,4,2] ∨ ConjugateTable ([6,5,5,2]++[6,4]) [6,6,5,5,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x242 : Both (rowsShape [6,6,5,5,4,2]) (six 8 7 7 3 2 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x236 sixAtom6_4x3_3_3_1 (by decide) sixMotion38x123
  exact E

private theorem sixNode38x243 : Both (rowsShape [9,7,6,5,4,2]) (six 9 8 8 4 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x242 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x105 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x243 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x124 : ([6,5,5]++[5,2,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,5]++[5,2,1]) [6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x244 : Both (rowsShape [6,5,5,5,2,1]) (six 7 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x105 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion38x124
  exact E

private theorem sixNode38x245 : Both (rowsShape [9,7,6,5,4,1]) (six 9 8 8 5 1 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x244 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x92
  exact E

private theorem sixPath38x106 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x245 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x246 : Both (rowsShape [6,5,5,2]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x119
  exact E

private theorem sixNode38x247 : Both (rowsShape [6,6,5,5,4,2]) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x246 sixAtom6_4x3_3_3_1 (by decide) sixMotion38x123
  exact E

private theorem sixNode38x248 : Both (rowsShape [9,7,6,5,4,2]) (six 9 8 8 5 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x247 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x107 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x248 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x125 : ([4,3,2,1]++[4,3]).Perm [6,5,4,2] ∨ ConjugateTable ([4,3,2,1]++[4,3]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x249 : Both (rowsShape [6,5,4,2]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2_1x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion38x125
  exact E

private theorem sixNode38x250 : Both (rowsShape [6,6,5,5,2,1]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode38x249 sixAtom4_4x2_2_2_2 (by decide) sixMotion38x96
  exact E

private theorem sixNode38x251 : Both (rowsShape [9,7,6,5,4,2]) (six 9 8 8 6 1 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x250 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x97
  exact E

private theorem sixPath38x108 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 7 2 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x251 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x126 : ([6,5,5,4,1,1]++[3,3,2]).Perm [9,7,6,4,3,1] ∨ ConjugateTable ([6,5,5,4,1,1]++[3,3,2]) [9,7,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x252 : Both (rowsShape [9,7,6,4,3,1]) (six 8 7 7 6 1 1) := by
  have E := six_join (w:=[9,7,6,4,3,1]) sixNode38x119 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion38x126
  exact E

private theorem sixMotion38x127 : ([9,7,6,4,3,1]++[5,2,1]).Perm (finiteSourceRows 28) ∨ ConjugateTable ([9,7,6,4,3,1]++[5,2,1]) (finiteSourceRows 28) :=
  by decide +kernel

private theorem sixPath38x109 : Both (rowsShape (finiteSourceRows 28)) (six 10 9 9 8 1 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x252 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion38x127
  exact E

private theorem sixMotion38x128 : ([3,3,3,1]++[3,1]).Perm [3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x253 : Both (rowsShape [3,3,3,3,1,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion38x128
  exact E

private theorem sixMotion38x129 : ([3,3,3,3,1,1]++[3,3,2]).Perm [9,7,6] ∨ ConjugateTable ([3,3,3,3,1,1]++[3,3,2]) [9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x254 : Both (rowsShape [9,7,6]) (six 7 7 2 2 2 2) := by
  have E := six_join (w:=[9,7,6]) sixNode38x253 ⟨true,sixAtom3_3_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion38x129
  exact E

private theorem sixNode38x255 : Both (rowsShape [9,7,6,5,4,1]) (six 9 9 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x254 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x110 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x255 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x256 : Both (rowsShape [6,5,5,5,4,2]) (six 8 8 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x137 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x257 : Both (rowsShape [9,7,6,5,4,1]) (six 9 9 4 4 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x256 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x111 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x257 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x258 : Both (rowsShape [6,5,5,5,4,1]) (six 8 8 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x142 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x259 : Both (rowsShape [9,7,6,5,4,1]) (six 9 9 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x258 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x112 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x259 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x260 : Both (rowsShape [6,6,5,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion38x74
  exact E

private theorem sixNode38x261 : Both (rowsShape [6,5,5,5,4,2]) (six 8 8 8 1 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x260 sixAtom5_4x3_3_3 (by decide) sixMotion38x75
  exact E

private theorem sixNode38x262 : Both (rowsShape [9,7,6,5,4,1]) (six 9 9 9 2 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x261 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x113 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 10 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x262 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x130 : ([4,3,1,1]++[3,3]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,1,1]++[3,3]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x263 : Both (rowsShape [6,4,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion38x130
  exact E

private theorem sixMotion38x131 : ([6,4,4,1]++[5,4]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,4,4,1]++[5,4]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x264 : Both (rowsShape [6,5,5,5,2,1]) (six 7 7 7 1 1 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x263 sixAtom5_4x3_3_3 (by decide) sixMotion38x131
  exact E

private theorem sixNode38x265 : Both (rowsShape [9,7,6,5,4,1]) (six 9 9 9 3 1 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x264 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x92
  exact E

private theorem sixPath38x114 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 10 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x265 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x266 : Both (rowsShape [6,6,4,2]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[6,6,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_2x3_3_3 (by decide) sixMotion38x89
  exact E

private theorem sixNode38x267 : Both (rowsShape [6,6,5,5,4,2]) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x266 sixAtom5_5x3_3_3_1 (by decide) sixMotion38x90
  exact E

private theorem sixNode38x268 : Both (rowsShape [9,7,6,5,4,2]) (six 9 9 9 3 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x267 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x115 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 10 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x268 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x132 : ([4,3,2]++[2,2,2]).Perm [6,6,2,1] ∨ ConjugateTable ([4,3,2]++[2,2,2]) [6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x269 : Both (rowsShape [6,6,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,6,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2_2x2_2_2 (by decide) sixMotion38x132
  exact E

private theorem sixMotion38x133 : ([6,6,2,1]++[5,5]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,6,2,1]++[5,5]) [6,6,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x270 : Both (rowsShape [6,6,5,5,2,1]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode38x269 sixAtom5_5x3_3_3_1 (by decide) sixMotion38x133
  exact E

private theorem sixNode38x271 : Both (rowsShape [9,7,6,5,4,2]) (six 9 9 9 4 1 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x270 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x97
  exact E

private theorem sixPath38x116 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 10 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x271 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixMotion38x134 : ([3,3,2,1]++[3,3]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x272 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion38x134
  exact E

private theorem sixNode38x273 : Both (rowsShape [9,7,6]) (six 6 6 6 2 1 1) := by
  have E := six_join (w:=[9,7,6]) sixNode38x272 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion38x53
  exact E

private theorem sixMotion38x135 : ([9,7,6]++[4,3,1]).Perm [9,7,6,4,3,1] ∨ ConjugateTable ([9,7,6]++[4,3,1]) [9,7,6,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x274 : Both (rowsShape [9,7,6,4,3,1]) (six 8 8 8 4 1 1) := by
  have E := six_join (w:=[9,7,6,4,3,1]) sixNode38x273 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion38x135
  exact E

private theorem sixPath38x117 : Both (rowsShape (finiteSourceRows 28)) (six 10 10 10 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x274 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion38x127
  exact E

private theorem sixMotion38x136 : ([5,4,1]++[4,4,4]).Perm [6,5,5,5,1] ∨ ConjugateTable ([5,4,1]++[4,4,4]) [6,5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x275 : Both (rowsShape [6,5,5,5,1]) (six 5 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion38x136
  exact E

private theorem sixMotion38x137 : ([6,5,5,5,1]++[4]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5,5,1]++[4]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x276 : Both (rowsShape [6,5,5,5,4,1]) (six 9 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x275 sixAtom4x4 (by decide) sixMotion38x137
  exact E

private theorem sixNode38x277 : Both (rowsShape [9,7,6,5,4,1]) (six 10 5 5 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x276 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x118 : Both (rowsShape (finiteSourceRows 28)) (six 11 6 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x277 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x138 : ([6,5,5,3,1]++[1]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,5,5,3,1]++[1]) [6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x278 : Both (rowsShape [6,5,5,3,1,1]) (six 8 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode38x174 sixAtom1x1 (by decide) sixMotion38x138
  exact E

private theorem sixNode38x279 : Both (rowsShape [9,7,6,5,4,1]) (six 10 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x278 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion38x57
  exact E

private theorem sixPath38x119 : Both (rowsShape (finiteSourceRows 28)) (six 11 6 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x279 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x139 : ([6,6,5,4,1]++[5]).Perm [6,5,5,5,4,2] ∨ ConjugateTable ([6,6,5,4,1]++[5]) [6,5,5,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x280 : Both (rowsShape [6,5,5,5,4,2]) (six 9 4 4 4 4 2) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x8 sixAtom5x5 (by decide) sixMotion38x139
  exact E

private theorem sixNode38x281 : Both (rowsShape [9,7,6,5,4,1]) (six 10 5 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x280 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x120 : Both (rowsShape (finiteSourceRows 28)) (six 11 6 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x281 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x282 : Both (rowsShape [6,5,5,5,2,1]) (six 8 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x81 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion38x113
  exact E

private theorem sixNode38x283 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x282 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion38x92
  exact E

private theorem sixPath38x121 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x283 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x284 : Both (rowsShape [6,5,5,5,4,2]) (six 9 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x181 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion38x28
  exact E

private theorem sixNode38x285 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x284 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x122 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x285 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x286 : Both (rowsShape [6,5,5]) (six 7 3 2 2 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x287 : Both (rowsShape [6,5,5,5,4,1]) (six 9 5 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x286 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x288 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x287 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x123 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x288 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x289 : Both (rowsShape [6,5,5,5,4,1]) (six 9 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x286 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x290 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x289 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x124 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x290 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x140 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x291 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion38x140
  exact E

private theorem sixMotion38x141 : ([3,3,3,2]++[1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,3,2]++[1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x292 : Both (rowsShape [3,3,3,2,1]) (six 6 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixNode38x291 sixAtom1x1 (by decide) sixMotion38x141
  exact E

private theorem sixNode38x293 : Both (rowsShape [9,7,6]) (six 8 4 3 3 3 1) := by
  have E := six_join (w:=[9,7,6]) sixNode38x292 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion38x68
  exact E

private theorem sixNode38x294 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x293 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x125 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x294 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x142 : ([4,3,2]++[3,3,1]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3,1]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x295 : Both (rowsShape [6,5,4,1]) (six 6 2 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x142
  exact E

private theorem sixNode38x296 : Both (rowsShape [6,5,5,5,4,1]) (six 9 5 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x295 sixAtom5_5x3_3_3_1 (by decide) sixMotion38x86
  exact E

private theorem sixNode38x297 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x296 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x126 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x297 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x298 : Both (rowsShape [6,5,5,5,4,1]) (six 9 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x221 sixAtom5_5x4_2_2_2 (by decide) sixMotion38x86
  exact E

private theorem sixNode38x299 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 6 6 2 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x298 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x127 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 7 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x299 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x143 : ([3,3,2,1,1]++[3]).Perm [3,3,3,2,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[3]) [3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x300 : Both (rowsShape [3,3,3,2,1,1]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,2,1,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion38x143
  exact E

private theorem sixMotion38x144 : ([3,3,3,2,1,1]++[3,3,3]).Perm [9,7,6] ∨ ConjugateTable ([3,3,3,2,1,1]++[3,3,3]) [9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x301 : Both (rowsShape [9,7,6]) (six 8 4 4 4 1 1) := by
  have E := six_join (w:=[9,7,6]) sixNode38x300 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion38x144
  exact E

private theorem sixNode38x302 : Both (rowsShape [9,7,6,5,4,1]) (six 10 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x301 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x128 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 7 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x303 : Both (rowsShape [6,6,5,2]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion38x78
  exact E

private theorem sixNode38x304 : Both (rowsShape [6,6,5,5,4,2]) (six 9 5 5 5 3 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x303 sixAtom5_4x3_2_2_2 (by decide) sixMotion38x79
  exact E

private theorem sixNode38x305 : Both (rowsShape [9,7,6,5,4,2]) (six 10 6 6 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x304 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x129 : Both (rowsShape (finiteSourceRows 28)) (six 11 7 7 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x305 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixNode38x306 : Both (rowsShape [6,5,5,5,4,2]) (six 9 6 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x181 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x307 : Both (rowsShape [9,7,6,5,4,1]) (six 10 7 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x306 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x130 : Both (rowsShape (finiteSourceRows 28)) (six 11 8 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x307 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x308 : Both (rowsShape [6,5,5]) (six 7 4 2 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x4_2 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x309 : Both (rowsShape [6,5,5,5,4,1]) (six 9 6 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x308 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x310 : Both (rowsShape [9,7,6,5,4,1]) (six 10 7 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x309 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x131 : Both (rowsShape (finiteSourceRows 28)) (six 11 8 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x310 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x311 : Both (rowsShape [6,5,5,1]) (six 6 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion38x114
  exact E

private theorem sixNode38x312 : Both (rowsShape [6,5,5,5,4,1]) (six 9 6 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x311 sixAtom5_4x3_3_3 (by decide) sixMotion38x65
  exact E

private theorem sixNode38x313 : Both (rowsShape [9,7,6,5,4,1]) (six 10 7 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x312 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x132 : Both (rowsShape (finiteSourceRows 28)) (six 11 8 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x313 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x314 : Both (rowsShape [6,5,5]) (six 7 5 1 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3x4_2 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x315 : Both (rowsShape [6,5,5,5,4,1]) (six 9 7 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x314 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x316 : Both (rowsShape [9,7,6,5,4,1]) (six 10 8 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x315 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x133 : Both (rowsShape (finiteSourceRows 28)) (six 11 9 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x316 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x317 : Both (rowsShape [6,5,5,5,4,1]) (six 9 7 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x215 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x318 : Both (rowsShape [9,7,6,5,4,1]) (six 10 8 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x317 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x134 : Both (rowsShape (finiteSourceRows 28)) (six 11 9 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x318 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x319 : Both (rowsShape [6,5,5,5,4,1]) (six 9 8 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x229 sixAtom5_4x4_4_1 (by decide) sixMotion38x65
  exact E

private theorem sixNode38x320 : Both (rowsShape [9,7,6,5,4,1]) (six 10 9 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x319 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x135 : Both (rowsShape (finiteSourceRows 28)) (six 11 10 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x320 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x145 : ([3,3,3,1]++[3,1]).Perm [6,4,4] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x321 : Both (rowsShape [6,4,4]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion38x145
  exact E

private theorem sixMotion38x146 : ([6,4,4]++[5,4,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,4,4]++[5,4,1]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x322 : Both (rowsShape [6,5,5,5,2,1]) (six 8 8 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode38x321 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x146
  exact E

private theorem sixNode38x323 : Both (rowsShape [9,7,6,5,4,1]) (six 10 10 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x322 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion38x92
  exact E

private theorem sixPath38x136 : Both (rowsShape (finiteSourceRows 28)) (six 11 11 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x323 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x147 : ([6,5,4]++[5,4,1]).Perm [6,5,5,5,3,1] ∨ ConjugateTable ([6,5,4]++[5,4,1]) [6,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x324 : Both (rowsShape [6,5,5,5,3,1]) (six 9 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode38x81 sixAtom5_4_1x5_1_1_1_1_1 (by decide) sixMotion38x147
  exact E

private theorem sixMotion38x148 : ([6,5,5,5,3,1]++[4,2,1]).Perm [9,7,6,5,4,1] ∨ ConjugateTable ([6,5,5,5,3,1]++[4,2,1]) [9,7,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x325 : Both (rowsShape [9,7,6,5,4,1]) (six 11 5 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x324 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion38x148
  exact E

private theorem sixPath38x137 : Both (rowsShape (finiteSourceRows 28)) (six 12 6 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x325 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x149 : ([6,5,5,4,1]++[5]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5,4,1]++[5]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x326 : Both (rowsShape [6,5,5,5,4,1]) (six 10 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x16 sixAtom5x5 (by decide) sixMotion38x149
  exact E

private theorem sixNode38x327 : Both (rowsShape [9,7,6,5,4,1]) (six 11 5 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x326 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x138 : Both (rowsShape (finiteSourceRows 28)) (six 12 6 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x327 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x328 : Both (rowsShape [6,5,5,5,4,1]) (six 10 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x295 sixAtom5_5x4_2_2_2 (by decide) sixMotion38x86
  exact E

private theorem sixNode38x329 : Both (rowsShape [9,7,6,5,4,1]) (six 11 5 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x328 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x139 : Both (rowsShape (finiteSourceRows 28)) (six 12 6 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x329 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x150 : ([3,3,2,1]++[3]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[3]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x330 : Both (rowsShape [3,3,3,2,1]) (six 7 1 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3x3 (by decide) sixMotion38x150
  exact E

private theorem sixNode38x331 : Both (rowsShape [9,7,6]) (six 9 3 3 3 2 2) := by
  have E := six_join (w:=[9,7,6]) sixNode38x330 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion38x68
  exact E

private theorem sixNode38x332 : Both (rowsShape [9,7,6,5,4,1]) (six 11 5 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x331 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x140 : Both (rowsShape (finiteSourceRows 28)) (six 12 6 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x332 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x333 : Both (rowsShape [9,7,6]) (six 9 3 3 3 3 1) := by
  have E := six_join (w:=[9,7,6]) sixNode38x330 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion38x68
  exact E

private theorem sixNode38x334 : Both (rowsShape [9,7,6,5,4,1]) (six 11 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x333 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x141 : Both (rowsShape (finiteSourceRows 28)) (six 12 6 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x334 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x335 : Both (rowsShape [6,5,5,5,4,2]) (six 10 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x181 ⟨true,sixAtom5_4_1x4_2_1_1_1_1 true⟩ (by decide) sixMotion38x28
  exact E

private theorem sixNode38x336 : Both (rowsShape [9,7,6,5,4,1]) (six 11 6 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x335 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x142 : Both (rowsShape (finiteSourceRows 28)) (six 12 7 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x336 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x337 : Both (rowsShape [6,5,5,5,4,1]) (six 10 5 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x286 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion38x73
  exact E

private theorem sixNode38x338 : Both (rowsShape [9,7,6,5,4,1]) (six 11 6 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x337 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x143 : Both (rowsShape (finiteSourceRows 28)) (six 12 7 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x339 : Both (rowsShape [6,5,5,5,4,1]) (six 10 5 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x218 sixAtom5_4x5_2_2 (by decide) sixMotion38x65
  exact E

private theorem sixNode38x340 : Both (rowsShape [9,7,6,5,4,1]) (six 11 6 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x339 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x144 : Both (rowsShape (finiteSourceRows 28)) (six 12 7 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x340 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x341 : Both (rowsShape [6,6,5,1]) (six 7 3 3 3 1 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion38x74
  exact E

private theorem sixNode38x342 : Both (rowsShape [6,5,5,5,4,2]) (six 10 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x341 sixAtom5_4x3_2_2_2 (by decide) sixMotion38x75
  exact E

private theorem sixNode38x343 : Both (rowsShape [9,7,6,5,4,1]) (six 11 6 6 6 2 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x342 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x145 : Both (rowsShape (finiteSourceRows 28)) (six 12 7 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x343 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x344 : Both (rowsShape [6,6,5,2]) (six 7 3 3 3 2 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom4_3_3x3_2_2_2_1 (by decide) sixMotion38x78
  exact E

private theorem sixNode38x345 : Both (rowsShape [6,6,5,5,4,2]) (six 10 5 5 5 2 1) := by
  have E := six_join (w:=[6,6,5,5,4,2]) sixNode38x344 sixAtom5_4x3_2_2_2 (by decide) sixMotion38x79
  exact E

private theorem sixNode38x346 : Both (rowsShape [9,7,6,5,4,2]) (six 11 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x345 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x80
  exact E

private theorem sixPath38x146 : Both (rowsShape (finiteSourceRows 28)) (six 12 7 7 7 4 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x346 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixNode38x347 : Both (rowsShape [6,5,5]) (six 8 4 1 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3x4_2 (by decide) sixMotion38x72
  exact E

private theorem sixNode38x348 : Both (rowsShape [6,5,5,5,4,1]) (six 10 6 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x347 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x349 : Both (rowsShape [9,7,6,5,4,1]) (six 11 7 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x348 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x147 : Both (rowsShape (finiteSourceRows 28)) (six 12 8 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x349 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x350 : Both (rowsShape [6,5,5,5,4,1]) (six 10 6 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x295 sixAtom5_5x4_4_2 (by decide) sixMotion38x86
  exact E

private theorem sixNode38x351 : Both (rowsShape [9,7,6,5,4,1]) (six 11 7 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x350 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x148 : Both (rowsShape (finiteSourceRows 28)) (six 12 8 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x351 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x352 : Both (rowsShape [6,5,5,5,4,1]) (six 10 7 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x308 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x353 : Both (rowsShape [9,7,6,5,4,1]) (six 11 8 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x352 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x149 : Both (rowsShape (finiteSourceRows 28)) (six 12 9 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x353 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x354 : Both (rowsShape [6,5,5,5,4,1]) (six 10 8 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x314 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x355 : Both (rowsShape [9,7,6,5,4,1]) (six 11 9 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x354 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x150 : Both (rowsShape (finiteSourceRows 28)) (six 12 10 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x355 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x356 : Both (rowsShape [6,5,5,5,4,2]) (six 11 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,4,2]) sixNode38x181 sixAtom5_4_1x5_1_1_1_1_1 (by decide) sixMotion38x28
  exact E

private theorem sixNode38x357 : Both (rowsShape [9,7,6,5,4,1]) (six 12 5 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x356 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x29
  exact E

private theorem sixPath38x151 : Both (rowsShape (finiteSourceRows 28)) (six 13 6 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x357 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x151 : ([3,3,3,1]++[3]).Perm [3,3,3,3,1] ∨ ConjugateTable ([3,3,3,1]++[3]) [3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x358 : Both (rowsShape [3,3,3,3,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion38x151
  exact E

private theorem sixMotion38x152 : ([3,3,3,3,1]++[3]).Perm [6,5,5] ∨ ConjugateTable ([3,3,3,3,1]++[3]) [6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x359 : Both (rowsShape [6,5,5]) (six 9 2 2 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixNode38x358 sixAtom3x3 (by decide) sixMotion38x152
  exact E

private theorem sixNode38x360 : Both (rowsShape [6,5,5,5,4,1]) (six 11 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x359 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x361 : Both (rowsShape [9,7,6,5,4,1]) (six 12 5 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x360 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x152 : Both (rowsShape (finiteSourceRows 28)) (six 13 6 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x361 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x362 : Both (rowsShape [6,5,4,1]) (six 7 2 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion38x142
  exact E

private theorem sixNode38x363 : Both (rowsShape [6,5,5,5,4,1]) (six 11 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x362 sixAtom5_5x4_2_2_2 (by decide) sixMotion38x86
  exact E

private theorem sixNode38x364 : Both (rowsShape [9,7,6,5,4,1]) (six 12 5 5 5 3 2) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x363 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x153 : Both (rowsShape (finiteSourceRows 28)) (six 13 6 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x364 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x365 : Both (rowsShape [9,7,6]) (six 10 3 3 3 2 1) := by
  have E := six_join (w:=[9,7,6]) sixNode38x330 sixAtom3_3_3_1x3_2_2_2_1 (by decide) sixMotion38x68
  exact E

private theorem sixNode38x366 : Both (rowsShape [9,7,6,5,4,1]) (six 12 5 5 5 4 1) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x365 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion38x54
  exact E

private theorem sixPath38x154 : Both (rowsShape (finiteSourceRows 28)) (six 13 6 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x366 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x153 : ([3,3,3,2,1]++[1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,3,2,1]++[1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode38x367 : Both (rowsShape [6,4,3]) (six 8 1 1 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixNode38x330 sixAtom1x1 (by decide) sixMotion38x153
  exact E

private theorem sixNode38x368 : Both (rowsShape [6,6,5,4,1,1]) (six 10 3 3 3 3 1) := by
  have E := six_join (w:=[6,6,5,4,1,1]) sixNode38x367 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion38x34
  exact E

private theorem sixNode38x369 : Both (rowsShape [9,7,6,5,4,2]) (six 12 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,4,2]) sixNode38x368 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion38x35
  exact E

private theorem sixPath38x155 : Both (rowsShape (finiteSourceRows 28)) (six 13 6 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x369 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion38x11
  exact E

private theorem sixNode38x370 : Both (rowsShape [3,3,3,3,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion38x151
  exact E

private theorem sixNode38x371 : Both (rowsShape [6,5,5]) (six 9 3 1 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixNode38x370 sixAtom3x3 (by decide) sixMotion38x152
  exact E

private theorem sixNode38x372 : Both (rowsShape [6,5,5,5,4,1]) (six 11 5 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x371 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x373 : Both (rowsShape [9,7,6,5,4,1]) (six 12 6 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x372 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x156 : Both (rowsShape (finiteSourceRows 28)) (six 13 7 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x373 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixMotion38x154 : ([6,5,4]++[5,5]).Perm [6,5,5,5,4] ∨ ConjugateTable ([6,5,4]++[5,5]) [6,5,5,5,4] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x374 : Both (rowsShape [6,5,5,5,4]) (six 10 5 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4]) sixNode38x81 sixAtom5_5x6_2_2 (by decide) sixMotion38x154
  exact E

private theorem sixMotion38x155 : ([6,5,5,5,4]++[1]).Perm [6,5,5,5,4,1] ∨ ConjugateTable ([6,5,5,5,4]++[1]) [6,5,5,5,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode38x375 : Both (rowsShape [6,5,5,5,4,1]) (six 11 5 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x374 sixAtom1x1 (by decide) sixMotion38x155
  exact E

private theorem sixNode38x376 : Both (rowsShape [9,7,6,5,4,1]) (six 12 6 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x375 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x157 : Both (rowsShape (finiteSourceRows 28)) (six 13 7 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x376 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x377 : Both (rowsShape [6,5,5,5,4,1]) (six 11 6 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x347 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion38x73
  exact E

private theorem sixNode38x378 : Both (rowsShape [9,7,6,5,4,1]) (six 12 7 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x377 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x158 : Both (rowsShape (finiteSourceRows 28)) (six 13 8 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x378 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x379 : Both (rowsShape [6,5,5,5,4,1]) (six 11 7 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x347 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x380 : Both (rowsShape [9,7,6,5,4,1]) (six 12 8 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x379 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x159 : Both (rowsShape (finiteSourceRows 28)) (six 13 9 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x380 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x381 : Both (rowsShape [6,5,5,5,4,1]) (six 12 5 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x359 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x382 : Both (rowsShape [9,7,6,5,4,1]) (six 13 6 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x381 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x160 : Both (rowsShape (finiteSourceRows 28)) (six 14 7 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x382 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

private theorem sixNode38x383 : Both (rowsShape [6,5,5,5,4,1]) (six 12 6 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,4,1]) sixNode38x371 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion38x73
  exact E

private theorem sixNode38x384 : Both (rowsShape [9,7,6,5,4,1]) (six 13 7 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,4,1]) sixNode38x383 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x66
  exact E

private theorem sixPath38x161 : Both (rowsShape (finiteSourceRows 28)) (six 14 8 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 28)) sixNode38x384 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion38x2
  exact E

theorem sixEx38_valid : ∀ x ∈ sixEx38, SixLabel.valid 28 x := by
  simp only [sixEx38,List.forall_mem_cons]
  exact ⟨sixPath38x0,
    sixPath38x1,
    sixPath38x2,
    sixPath38x3,
    sixPath38x4,
    sixPath38x5,
    sixPath38x6,
    sixPath38x7,
    sixPath38x8,
    sixPath38x9,
    sixPath38x10,
    sixPath38x11,
    sixPath38x12,
    sixPath38x13,
    sixPath38x14,
    sixPath38x15,
    sixPath38x16,
    sixPath38x17,
    sixPath38x18,
    sixPath38x19,
    sixPath38x20,
    sixPath38x21,
    sixPath38x22,
    sixPath38x23,
    sixPath38x24,
    sixPath38x25,
    sixPath38x26,
    sixPath38x27,
    sixPath38x28,
    sixPath38x29,
    sixPath38x30,
    sixPath38x31,
    sixPath38x32,
    sixPath38x33,
    sixPath38x34,
    sixPath38x35,
    sixPath38x36,
    sixPath38x37,
    sixPath38x38,
    sixPath38x39,
    sixPath38x40,
    sixPath38x41,
    sixPath38x42,
    sixPath38x43,
    sixPath38x44,
    sixPath38x45,
    sixPath38x46,
    sixPath38x47,
    sixPath38x48,
    sixPath38x49,
    sixPath38x50,
    sixPath38x51,
    sixPath38x52,
    sixPath38x53,
    sixPath38x54,
    sixPath38x55,
    sixPath38x56,
    sixPath38x57,
    sixPath38x58,
    sixPath38x59,
    sixPath38x60,
    sixPath38x61,
    sixPath38x62,
    sixPath38x63,
    sixPath38x64,
    sixPath38x65,
    sixPath38x66,
    sixPath38x67,
    sixPath38x68,
    sixPath38x69,
    sixPath38x70,
    sixPath38x71,
    sixPath38x72,
    sixPath38x73,
    sixPath38x74,
    sixPath38x75,
    sixPath38x76,
    sixPath38x77,
    sixPath38x78,
    sixPath38x79,
    sixPath38x80,
    sixPath38x81,
    sixPath38x82,
    sixPath38x83,
    sixPath38x84,
    sixPath38x85,
    sixPath38x86,
    sixPath38x87,
    sixPath38x88,
    sixPath38x89,
    sixPath38x90,
    sixPath38x91,
    sixPath38x92,
    sixPath38x93,
    sixPath38x94,
    sixPath38x95,
    sixPath38x96,
    sixPath38x97,
    sixPath38x98,
    sixPath38x99,
    sixPath38x100,
    sixPath38x101,
    sixPath38x102,
    sixPath38x103,
    sixPath38x104,
    sixPath38x105,
    sixPath38x106,
    sixPath38x107,
    sixPath38x108,
    sixPath38x109,
    sixPath38x110,
    sixPath38x111,
    sixPath38x112,
    sixPath38x113,
    sixPath38x114,
    sixPath38x115,
    sixPath38x116,
    sixPath38x117,
    sixPath38x118,
    sixPath38x119,
    sixPath38x120,
    sixPath38x121,
    sixPath38x122,
    sixPath38x123,
    sixPath38x124,
    sixPath38x125,
    sixPath38x126,
    sixPath38x127,
    sixPath38x128,
    sixPath38x129,
    sixPath38x130,
    sixPath38x131,
    sixPath38x132,
    sixPath38x133,
    sixPath38x134,
    sixPath38x135,
    sixPath38x136,
    sixPath38x137,
    sixPath38x138,
    sixPath38x139,
    sixPath38x140,
    sixPath38x141,
    sixPath38x142,
    sixPath38x143,
    sixPath38x144,
    sixPath38x145,
    sixPath38x146,
    sixPath38x147,
    sixPath38x148,
    sixPath38x149,
    sixPath38x150,
    sixPath38x151,
    sixPath38x152,
    sixPath38x153,
    sixPath38x154,
    sixPath38x155,
    sixPath38x156,
    sixPath38x157,
    sixPath38x158,
    sixPath38x159,
    sixPath38x160,
    sixPath38x161,by simp⟩

#print axioms sixEx38_valid
end
end KiwiLean.S0047.FiniteCore
