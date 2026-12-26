import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion50
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 52. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion52x0 : ([4,3,2,1]++[4,4,4]).Perm [4,4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2,1]++[4,4,4]) [4,4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x0 : Both (rowsShape [4,4,4,4,3,2,1]) (six 4 4 4 4 3 3) := by
  have E := six_join (w:=[4,4,4,4,3,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion52x0
  exact E

private theorem sixMotion52x1 : ([4,4,4,4,3,2,1]++[4,4,2,1,1]).Perm [12,9,7,6] ∨ ConjugateTable ([4,4,4,4,3,2,1]++[4,4,2,1,1]) [12,9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x1 : Both (rowsShape [12,9,7,6]) (six 6 6 6 6 5 5) := by
  have E := six_join (w:=[12,9,7,6]) sixNode52x0 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion52x1
  exact E

private theorem sixMotion52x2 : ([12,9,7,6]++[4,4,2,1,1]).Perm [12,9,7,6,4,4,2,1,1] ∨ ConjugateTable ([12,9,7,6]++[4,4,2,1,1]) [12,9,7,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x2 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 8 8 8 8 7 7) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x1 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion52x2
  exact E

private theorem sixMotion52x3 : ([12,9,7,6,4,4,2,1,1]++[3,2,1]).Perm (finiteSourceRows 42) ∨ ConjugateTable ([12,9,7,6,4,4,2,1,1]++[3,2,1]) (finiteSourceRows 42) :=
  by decide +kernel

private theorem sixPath52x0 : Both (rowsShape (finiteSourceRows 42)) (six 9 9 9 9 8 8) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x4 : ([5,4,2]++[3,1,1]).Perm [5,4,3,2,1,1] ∨ ConjugateTable ([5,4,2]++[3,1,1]) [5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x3 : Both (rowsShape [5,4,3,2,1,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[5,4,3,2,1,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x4
  exact E

private theorem sixMotion52x5 : ([5,4,3,2,1,1]++[5,4,3]).Perm [9,7,6,4,2] ∨ ConjugateTable ([5,4,3,2,1,1]++[5,4,3]) [9,7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x4 : Both (rowsShape [9,7,6,4,2]) (six 5 5 5 5 5 3) := by
  have E := six_join (w:=[9,7,6,4,2]) sixNode52x3 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion52x5
  exact E

private theorem sixMotion52x6 : ([9,7,6,4,2]++[6,4,1,1]).Perm [9,7,6,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,4,2]++[6,4,1,1]) [9,7,6,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x5 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 7 7 7 7 7 5) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x4 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion52x6
  exact E

private theorem sixMotion52x7 : ([9,7,6,6,4,4,2,1,1]++[3,2,1]).Perm [12,9,7,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,4,4,2,1,1]++[3,2,1]) [12,9,7,6,4,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x6 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 8 8 8 8 8 6) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x1 : Both (rowsShape (finiteSourceRows 42)) (six 9 9 9 9 9 7) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x8 : ([5,4,1]++[5,4,3]).Perm [5,5,4,4,3,1] ∨ ConjugateTable ([5,4,1]++[5,4,3]) [5,5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x7 : Both (rowsShape [5,5,4,4,3,1]) (six 5 4 4 3 3 3) := by
  have E := six_join (w:=[5,5,4,4,3,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion52x8
  exact E

private theorem sixMotion52x9 : ([5,5,4,4,3,1]++[3,2,1]).Perm [9,7,6,4,2] ∨ ConjugateTable ([5,5,4,4,3,1]++[3,2,1]) [9,7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x8 : Both (rowsShape [9,7,6,4,2]) (six 6 5 5 4 4 4) := by
  have E := six_join (w:=[9,7,6,4,2]) sixNode52x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x9
  exact E

private theorem sixNode52x9 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 8 7 7 6 6 6) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x8 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion52x6
  exact E

private theorem sixNode52x10 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 8 8 7 7 7) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x2 : Both (rowsShape (finiteSourceRows 42)) (six 10 9 9 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x10 : ([5,4,3]++[5,4,1]).Perm [5,5,4,4,3,1] ∨ ConjugateTable ([5,4,3]++[5,4,1]) [5,5,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x11 : Both (rowsShape [5,5,4,4,3,1]) (six 5 4 4 4 3 2) := by
  have E := six_join (w:=[5,5,4,4,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x10
  exact E

private theorem sixNode52x12 : Both (rowsShape [9,7,6,4,2]) (six 6 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,4,2]) sixNode52x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x9
  exact E

private theorem sixNode52x13 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 8 7 7 7 6 5) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x12 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion52x6
  exact E

private theorem sixNode52x14 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 8 8 8 7 6) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x3 : Both (rowsShape (finiteSourceRows 42)) (six 10 9 9 9 8 7) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x11 : ([5,4,2]++[3,3,1]).Perm [6,5,4,2,1] ∨ ConjugateTable ([5,4,2]++[3,3,1]) [6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x15 : Both (rowsShape [6,5,4,2,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion52x11
  exact E

private theorem sixMotion52x12 : ([6,5,4,2,1]++[5,4,2]).Perm [8,7,5,5,3,1] ∨ ConjugateTable ([6,5,4,2,1]++[5,4,2]) [8,7,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x16 : Both (rowsShape [8,7,5,5,3,1]) (six 6 5 5 5 5 3) := by
  have E := six_join (w:=[8,7,5,5,3,1]) sixNode52x15 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion52x12
  exact E

private theorem sixMotion52x13 : ([8,7,5,5,3,1]++[3,2,1]).Perm [9,7,6,4,4,2,2,1] ∨ ConjugateTable ([8,7,5,5,3,1]++[3,2,1]) [9,7,6,4,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x17 : Both (rowsShape [9,7,6,4,4,2,2,1]) (six 7 6 6 6 6 4) := by
  have E := six_join (w:=[9,7,6,4,4,2,2,1]) sixNode52x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x13
  exact E

private theorem sixMotion52x14 : ([9,7,6,4,4,2,2,1]++[6,3,1,1]).Perm [12,9,7,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,4,4,2,2,1]++[6,3,1,1]) [12,9,7,6,4,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x18 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 8 8 8 8 5) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x17 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion52x14
  exact E

private theorem sixPath52x4 : Both (rowsShape (finiteSourceRows 42)) (six 10 9 9 9 9 6) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x19 : Both (rowsShape [5,5,4,4,3,1]) (six 5 5 5 3 2 2) := by
  have E := six_join (w:=[5,5,4,4,3,1]) sixAtom5_4_3x3_3_3_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x10
  exact E

private theorem sixNode52x20 : Both (rowsShape [9,7,6,4,2]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,4,2]) sixNode52x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x9
  exact E

private theorem sixNode52x21 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 8 8 8 6 5 5) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x20 sixAtom6_4_1_1x2_2_2_2_2_2 (by decide) sixMotion52x6
  exact E

private theorem sixNode52x22 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 7 6 6) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x5 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x15 : ([5,4,2]++[4,4,1]).Perm [5,4,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[4,4,1]) [5,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x23 : Both (rowsShape [5,4,4,4,2,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion52x15
  exact E

private theorem sixMotion52x16 : ([5,4,4,4,2,1]++[4,4,1]).Perm [9,7,6,6,1] ∨ ConjugateTable ([5,4,4,4,2,1]++[4,4,1]) [9,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x24 : Both (rowsShape [9,7,6,6,1]) (six 6 6 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode52x23 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion52x16
  exact E

private theorem sixMotion52x17 : ([9,7,6,6,1]++[4,4,2,1]).Perm [9,7,6,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,1]++[4,4,2,1]) [9,7,6,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x25 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 8 8 8 6 6 4) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x24 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion52x17
  exact E

private theorem sixNode52x26 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 7 7 5) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x6 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x18 : ([5,4,4,4,2,1]++[5,4,1]).Perm [9,7,6,6,2] ∨ ConjugateTable ([5,4,4,4,2,1]++[5,4,1]) [9,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x27 : Both (rowsShape [9,7,6,6,2]) (six 6 6 6 5 4 3) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode52x23 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x18
  exact E

private theorem sixMotion52x19 : ([9,7,6,6,2]++[4,4,1,1]).Perm [9,7,6,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,2]++[4,4,1,1]) [9,7,6,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x28 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 8 8 8 7 5 4) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x27 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x29 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 8 6 5) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x7 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 9 7 6) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x30 : Both (rowsShape [9,7,6,6,1]) (six 6 6 6 5 4 2) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode52x23 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion52x16
  exact E

private theorem sixNode52x31 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 8 8 8 7 6 3) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x30 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion52x17
  exact E

private theorem sixNode52x32 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 8 7 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x31 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x8 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 9 8 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x33 : Both (rowsShape [9,7,6,6,2]) (six 6 6 6 5 5 2) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode52x23 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x18
  exact E

private theorem sixNode52x34 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 8 8 8 7 7 2) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x33 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x35 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 8 8 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x9 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 9 9 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x35 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x20 : ([5,3,2]++[5,4,1]).Perm [6,5,4,3,2] ∨ ConjugateTable ([5,3,2]++[5,4,1]) [6,5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x36 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x20
  exact E

private theorem sixMotion52x21 : ([6,5,4,3,2]++[5,4,1]).Perm [8,7,6,5,3,1] ∨ ConjugateTable ([6,5,4,3,2]++[5,4,1]) [8,7,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x37 : Both (rowsShape [8,7,6,5,3,1]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[8,7,6,5,3,1]) sixNode52x36 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x21
  exact E

private theorem sixMotion52x22 : ([8,7,6,5,3,1]++[3,2,1]).Perm [9,7,6,4,4,3,2,1] ∨ ConjugateTable ([8,7,6,5,3,1]++[3,2,1]) [9,7,6,4,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x38 : Both (rowsShape [9,7,6,4,4,3,2,1]) (six 7 7 7 7 4 4) := by
  have E := six_join (w:=[9,7,6,4,4,3,2,1]) sixNode52x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x22
  exact E

private theorem sixMotion52x23 : ([9,7,6,4,4,3,2,1]++[6,2,1,1]).Perm [12,9,7,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,4,4,3,2,1]++[6,2,1,1]) [12,9,7,6,4,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x39 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 9 5 5) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x38 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion52x23
  exact E

private theorem sixPath52x10 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 10 6 6) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x40 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 9 6 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x38 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion52x23
  exact E

private theorem sixPath52x11 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 10 7 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x41 : Both (rowsShape [8,7,6,5,3,1]) (six 6 6 6 6 4 2) := by
  have E := six_join (w:=[8,7,6,5,3,1]) sixNode52x36 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x21
  exact E

private theorem sixNode52x42 : Both (rowsShape [9,7,6,4,4,3,2,1]) (six 7 7 7 7 5 3) := by
  have E := six_join (w:=[9,7,6,4,4,3,2,1]) sixNode52x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x22
  exact E

private theorem sixNode52x43 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 9 7 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x42 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion52x23
  exact E

private theorem sixPath52x12 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 10 8 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x44 : Both (rowsShape [6,5,4,3,2]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x20
  exact E

private theorem sixNode52x45 : Both (rowsShape [8,7,6,5,3,1]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[8,7,6,5,3,1]) sixNode52x44 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x21
  exact E

private theorem sixNode52x46 : Both (rowsShape [9,7,6,4,4,3,2,1]) (six 7 7 7 7 6 2) := by
  have E := six_join (w:=[9,7,6,4,4,3,2,1]) sixNode52x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x22
  exact E

private theorem sixNode52x47 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 9 8 2) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x46 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion52x23
  exact E

private theorem sixPath52x13 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 10 9 3) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x24 : ([5,4,2]++[5,4,1]).Perm [6,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [6,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x48 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x24
  exact E

private theorem sixMotion52x25 : ([6,5,4,4,2]++[4,4,1,1]).Perm [9,7,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2]++[4,4,1,1]) [9,7,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x49 : Both (rowsShape [9,7,6,6,2,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[9,7,6,6,2,1]) sixNode52x48 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x25
  exact E

private theorem sixMotion52x26 : ([9,7,6,6,2,1]++[4,4,2]).Perm [9,7,6,6,4,4,2,2,1] ∨ ConjugateTable ([9,7,6,6,2,1]++[4,4,2]) [9,7,6,6,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x50 : Both (rowsShape [9,7,6,6,4,4,2,2,1]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,2,1]) sixNode52x49 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x26
  exact E

private theorem sixMotion52x27 : ([9,7,6,6,4,4,2,2,1]++[3,1,1]).Perm [12,9,7,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,4,4,2,2,1]++[3,1,1]) [12,9,7,6,4,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x51 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 9 9 9 9 9 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x50 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x27
  exact E

private theorem sixPath52x14 : Both (rowsShape (finiteSourceRows 42)) (six 10 10 10 10 10 2) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x28 : ([4,4,1,1]++[4,2]).Perm [4,4,4,2,1,1] ∨ ConjugateTable ([4,4,1,1]++[4,2]) [4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x52 : Both (rowsShape [4,4,4,2,1,1]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1,1]) sixAtom4_4_1_1x3_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion52x28
  exact E

private theorem sixMotion52x29 : ([4,4,4,2,1,1]++[4,4,4]).Perm [9,7,6,6] ∨ ConjugateTable ([4,4,4,2,1,1]++[4,4,4]) [9,7,6,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x53 : Both (rowsShape [9,7,6,6]) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,6]) sixNode52x52 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion52x29
  exact E

private theorem sixMotion52x30 : ([9,7,6,6]++[4,4,2,1,1]).Perm [9,7,6,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,6]++[4,4,2,1,1]) [9,7,6,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x54 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 8 8 5 5 5) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x53 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion52x30
  exact E

private theorem sixNode52x55 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 6 6 6) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x15 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x31 : ([4,4,2]++[4,4,1]).Perm [4,4,4,4,2,1] ∨ ConjugateTable ([4,4,2]++[4,4,1]) [4,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x56 : Both (rowsShape [4,4,4,4,2,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[4,4,4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion52x31
  exact E

private theorem sixMotion52x32 : ([4,4,4,4,2,1]++[5,4,1]).Perm [9,7,6,6,1] ∨ ConjugateTable ([4,4,4,4,2,1]++[5,4,1]) [9,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x57 : Both (rowsShape [9,7,6,6,1]) (six 7 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode52x56 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x32
  exact E

private theorem sixNode52x58 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 8 8 6 5 4) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x57 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion52x17
  exact E

private theorem sixNode52x59 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 7 6 5) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x16 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x60 : Both (rowsShape [9,7,6,6,1]) (six 7 6 6 4 4 2) := by
  have E := six_join (w:=[9,7,6,6,1]) sixNode52x56 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x32
  exact E

private theorem sixNode52x61 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 8 8 6 6 3) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x60 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion52x17
  exact E

private theorem sixNode52x62 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 7 7 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x17 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x33 : ([4,4,2]++[5,4,1]).Perm [5,4,4,4,2,1] ∨ ConjugateTable ([4,4,2]++[5,4,1]) [5,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x63 : Both (rowsShape [5,4,4,4,2,1]) (six 5 4 4 3 2 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x33
  exact E

private theorem sixNode52x64 : Both (rowsShape [9,7,6,6,2]) (six 7 6 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode52x63 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x18
  exact E

private theorem sixNode52x65 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 8 8 7 4 4) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x64 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x66 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 8 5 5) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x18 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x67 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 8 8 7 5 3) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x64 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x68 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 8 6 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x19 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 9 7 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x69 : Both (rowsShape [9,7,6,6,2]) (six 7 6 6 5 4 2) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode52x63 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x18
  exact E

private theorem sixNode52x70 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 8 8 7 6 2) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x69 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x71 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 8 7 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x20 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 9 8 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x72 : Both (rowsShape [5,4,4,4,2,1]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x33
  exact E

private theorem sixNode52x73 : Both (rowsShape [9,7,6,6,2]) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode52x72 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x18
  exact E

private theorem sixNode52x74 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 8 8 7 7 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x73 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x75 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 8 8 2) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x21 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 9 9 3) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x34 : ([5,3,2]++[4,1,1]).Perm [5,4,3,2,1,1] ∨ ConjugateTable ([5,3,2]++[4,1,1]) [5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x76 : Both (rowsShape [5,4,3,2,1,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[5,4,3,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion52x34
  exact E

private theorem sixMotion52x35 : ([5,4,3,2,1,1]++[4,4,2]).Perm [5,4,4,4,3,2,2,1,1] ∨ ConjugateTable ([5,4,3,2,1,1]++[4,4,2]) [5,4,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x77 : Both (rowsShape [5,4,4,4,3,2,2,1,1]) (six 6 5 5 5 3 2) := by
  have E := six_join (w:=[5,4,4,4,3,2,2,1,1]) sixNode52x76 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion52x35
  exact E

private theorem sixMotion52x36 : ([5,4,4,4,3,2,2,1,1]++[5,4,1]).Perm [12,9,7,6,2] ∨ ConjugateTable ([5,4,4,4,3,2,2,1,1]++[5,4,1]) [12,9,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x78 : Both (rowsShape [12,9,7,6,2]) (six 8 7 7 7 4 3) := by
  have E := six_join (w:=[12,9,7,6,2]) sixNode52x77 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion52x36
  exact E

private theorem sixMotion52x37 : ([12,9,7,6,2]++[4,4,1,1]).Perm [12,9,7,6,4,4,2,1,1] ∨ ConjugateTable ([12,9,7,6,2]++[4,4,1,1]) [12,9,7,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x79 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 9 5 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x78 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion52x37
  exact E

private theorem sixPath52x22 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 10 6 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x80 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 9 6 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x78 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x37
  exact E

private theorem sixPath52x23 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 10 7 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x81 : Both (rowsShape [12,9,7,6,2]) (six 8 7 7 7 5 2) := by
  have E := six_join (w:=[12,9,7,6,2]) sixNode52x77 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x36
  exact E

private theorem sixNode52x82 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 9 7 2) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x81 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x37
  exact E

private theorem sixPath52x24 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 10 8 3) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x83 : Both (rowsShape [5,4,4,4,3,2,2,1,1]) (six 6 5 5 5 4 1) := by
  have E := six_join (w:=[5,4,4,4,3,2,2,1,1]) sixNode52x76 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x35
  exact E

private theorem sixNode52x84 : Both (rowsShape [12,9,7,6,2]) (six 8 7 7 7 6 1) := by
  have E := six_join (w:=[12,9,7,6,2]) sixNode52x83 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x36
  exact E

private theorem sixNode52x85 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 9 9 9 8 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x84 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x37
  exact E

private theorem sixPath52x25 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 10 9 2) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x38 : ([3,3,2,2,1]++[3,3,2,2]).Perm [9,8,4] ∨ ConjugateTable ([3,3,2,2,1]++[3,3,2,2]) [9,8,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x86 : Both (rowsShape [9,8,4]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[9,8,4]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom3_3_2_2x2_2_2_2_2 (by decide) sixMotion52x38
  exact E

private theorem sixMotion52x39 : ([9,8,4]++[6,4,1]).Perm [9,8,6,4,4,1] ∨ ConjugateTable ([9,8,4]++[6,4,1]) [9,8,6,4,4,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x87 : Both (rowsShape [9,8,6,4,4,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[9,8,6,4,4,1]) sixNode52x86 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion52x39
  exact E

private theorem sixMotion52x40 : ([9,8,6,4,4,1]++[6,2,2]).Perm [9,8,6,6,4,4,2,2,1] ∨ ConjugateTable ([9,8,6,4,4,1]++[6,2,2]) [9,8,6,6,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x88 : Both (rowsShape [9,8,6,6,4,4,2,2,1]) (six 9 8 8 8 8 1) := by
  have E := six_join (w:=[9,8,6,6,4,4,2,2,1]) sixNode52x87 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion52x40
  exact E

private theorem sixMotion52x41 : ([9,8,6,6,4,4,2,2,1]++[3,1,1]).Perm [12,9,7,6,4,4,2,2,1] ∨ ConjugateTable ([9,8,6,6,4,4,2,2,1]++[3,1,1]) [12,9,7,6,4,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x89 : Both (rowsShape [12,9,7,6,4,4,2,2,1]) (six 10 9 9 9 9 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,2,1]) sixNode52x88 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x41
  exact E

private theorem sixMotion52x42 : ([12,9,7,6,4,4,2,2,1]++[3,1,1]).Perm (finiteSourceRows 42) ∨ ConjugateTable ([12,9,7,6,4,4,2,2,1]++[3,1,1]) (finiteSourceRows 42) :=
  by decide +kernel

private theorem sixPath52x26 : Both (rowsShape (finiteSourceRows 42)) (six 11 10 10 10 10 1) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x89 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x42
  exact E

private theorem sixMotion52x43 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x90 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion52x43
  exact E

private theorem sixMotion52x44 : ([6,4,2]++[4,4,1]).Perm [6,4,4,4,2,1] ∨ ConjugateTable ([6,4,2]++[4,4,1]) [6,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x91 : Both (rowsShape [6,4,4,4,2,1]) (six 5 5 5 2 2 2) := by
  have E := six_join (w:=[6,4,4,4,2,1]) sixNode52x90 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion52x44
  exact E

private theorem sixMotion52x45 : ([6,4,4,4,2,1]++[4,4,1]).Perm [9,7,6,6,1,1] ∨ ConjugateTable ([6,4,4,4,2,1]++[4,4,1]) [9,7,6,6,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x92 : Both (rowsShape [9,7,6,6,1,1]) (six 7 7 7 3 3 3) := by
  have E := six_join (w:=[9,7,6,6,1,1]) sixNode52x91 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion52x45
  exact E

private theorem sixMotion52x46 : ([9,7,6,6,1,1]++[4,4,2]).Perm [9,7,6,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,1,1]++[4,4,2]) [9,7,6,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x93 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 5 4 4) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x92 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion52x46
  exact E

private theorem sixNode52x94 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 6 5 5) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x27 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x95 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 5 5 3) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x92 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x46
  exact E

private theorem sixNode52x96 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 6 6 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x28 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x97 : Both (rowsShape [9,7,6,6,1,1]) (six 7 7 7 4 3 2) := by
  have E := six_join (w:=[9,7,6,6,1,1]) sixNode52x91 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion52x45
  exact E

private theorem sixNode52x98 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 6 4 3) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x97 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion52x46
  exact E

private theorem sixNode52x99 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 7 5 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x98 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x29 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x100 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 6 5 2) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x97 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x46
  exact E

private theorem sixNode52x101 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 7 6 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x30 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x101 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x47 : ([4,3,2]++[3,1,1]).Perm [6,4,3,1] ∨ ConjugateTable ([4,3,2]++[3,1,1]) [6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x102 : Both (rowsShape [6,4,3,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[6,4,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x47
  exact E

private theorem sixMotion52x48 : ([6,4,3,1]++[5,4,1]).Perm [7,5,5,4,2,1] ∨ ConjugateTable ([6,4,3,1]++[5,4,1]) [7,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x103 : Both (rowsShape [7,5,5,4,2,1]) (six 5 5 5 4 4 1) := by
  have E := six_join (w:=[7,5,5,4,2,1]) sixNode52x102 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x48
  exact E

private theorem sixMotion52x49 : ([7,5,5,4,2,1]++[5,4,1]).Perm [9,7,6,6,4,1,1] ∨ ConjugateTable ([7,5,5,4,2,1]++[5,4,1]) [9,7,6,6,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x104 : Both (rowsShape [9,7,6,6,4,1,1]) (six 7 7 7 6 6 1) := by
  have E := six_join (w:=[9,7,6,6,4,1,1]) sixNode52x103 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x49
  exact E

private theorem sixMotion52x50 : ([9,7,6,6,4,1,1]++[4,2]).Perm [9,7,6,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,6,4,1,1]++[4,2]) [9,7,6,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x105 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 6 6 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x104 sixAtom4_2x2_2_2 (by decide) sixMotion52x50
  exact E

private theorem sixNode52x106 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 7 7 2) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x105 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x31 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x51 : ([5,3,1,1]++[5,5]).Perm [5,5,5,3,1,1] ∨ ConjugateTable ([5,3,1,1]++[5,5]) [5,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x107 : Both (rowsShape [5,5,5,3,1,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[5,5,5,3,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion52x51
  exact E

private theorem sixMotion52x52 : ([5,5,5,3,1,1]++[5,3,2]).Perm [9,7,6,4,4] ∨ ConjugateTable ([5,5,5,3,1,1]++[5,3,2]) [9,7,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x108 : Both (rowsShape [9,7,6,4,4]) (six 7 7 7 5 2 2) := by
  have E := six_join (w:=[9,7,6,4,4]) sixNode52x107 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion52x52
  exact E

private theorem sixMotion52x53 : ([9,7,6,4,4]++[6,2,1,1]).Perm [9,7,6,6,4,4,2,1,1] ∨ ConjugateTable ([9,7,6,4,4]++[6,2,1,1]) [9,7,6,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x109 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 7 3 3) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x108 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion52x53
  exact E

private theorem sixNode52x110 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 8 4 4) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x32 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 9 5 5) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x111 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 7 4 2) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x108 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion52x53
  exact E

private theorem sixNode52x112 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 8 5 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x33 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 9 6 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x113 : Both (rowsShape [9,7,6,4,4]) (six 7 7 7 5 3 1) := by
  have E := six_join (w:=[9,7,6,4,4]) sixNode52x107 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion52x52
  exact E

private theorem sixNode52x114 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 7 5 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x113 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion52x53
  exact E

private theorem sixNode52x115 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 8 6 2) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x114 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x34 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 9 7 3) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x115 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x54 : ([6,4,3,1]++[4,3]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,4,3,1]++[4,3]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x116 : Both (rowsShape [6,5,5,3,1,1]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode52x102 sixAtom4_3x2_2_2_1 (by decide) sixMotion52x54
  exact E

private theorem sixMotion52x55 : ([6,5,5,3,1,1]++[5,3,2]).Perm [9,7,6,4,4,1] ∨ ConjugateTable ([6,5,5,3,1,1]++[5,3,2]) [9,7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x117 : Both (rowsShape [9,7,6,4,4,1]) (six 7 7 7 5 4 1) := by
  have E := six_join (w:=[9,7,6,4,4,1]) sixNode52x116 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion52x55
  exact E

private theorem sixMotion52x56 : ([9,7,6,4,4,1]++[6,2,2]).Perm [9,7,6,6,4,4,2,2,1] ∨ ConjugateTable ([9,7,6,4,4,1]++[6,2,2]) [9,7,6,6,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x118 : Both (rowsShape [9,7,6,6,4,4,2,2,1]) (six 9 9 9 7 6 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,2,1]) sixNode52x117 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion52x56
  exact E

private theorem sixNode52x119 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 8 7 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x118 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x27
  exact E

private theorem sixPath52x35 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 9 8 2) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x57 : ([6,4,2]++[4,4,2]).Perm [6,4,4,4,2,2] ∨ ConjugateTable ([6,4,2]++[4,4,2]) [6,4,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x120 : Both (rowsShape [6,4,4,4,2,2]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[6,4,4,4,2,2]) sixNode52x90 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x57
  exact E

private theorem sixMotion52x58 : ([6,4,4,4,2,2]++[5,4,1]).Perm [9,8,6,6,2,1] ∨ ConjugateTable ([6,4,4,4,2,2]++[5,4,1]) [9,8,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x121 : Both (rowsShape [9,8,6,6,2,1]) (six 7 7 7 5 5 1) := by
  have E := six_join (w:=[9,8,6,6,2,1]) sixNode52x120 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion52x58
  exact E

private theorem sixMotion52x59 : ([9,8,6,6,2,1]++[4,4,2]).Perm [9,8,6,6,4,4,2,2,1] ∨ ConjugateTable ([9,8,6,6,2,1]++[4,4,2]) [9,8,6,6,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x122 : Both (rowsShape [9,8,6,6,4,4,2,2,1]) (six 9 9 9 7 7 1) := by
  have E := six_join (w:=[9,8,6,6,4,4,2,2,1]) sixNode52x121 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x59
  exact E

private theorem sixNode52x123 : Both (rowsShape [12,9,7,6,4,4,2,2,1]) (six 10 10 10 8 8 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,2,1]) sixNode52x122 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x41
  exact E

private theorem sixPath52x36 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 9 9 1) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x123 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x42
  exact E

private theorem sixMotion52x60 : ([4,3,2]++[2,2]).Perm [5,5,2,1] ∨ ConjugateTable ([4,3,2]++[2,2]) [5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x124 : Both (rowsShape [5,5,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion52x60
  exact E

private theorem sixMotion52x61 : ([5,5,2,1]++[4,4]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,5,2,1]++[4,4]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x125 : Both (rowsShape [5,5,4,4,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixNode52x124 sixAtom4_4x2_2_2_2 (by decide) sixMotion52x61
  exact E

private theorem sixMotion52x62 : ([5,5,4,4,2,1]++[4,4,1]).Perm [9,7,6,6,2] ∨ ConjugateTable ([5,5,4,4,2,1]++[4,4,1]) [9,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x126 : Both (rowsShape [9,7,6,6,2]) (six 7 7 7 6 2 1) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode52x125 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion52x62
  exact E

private theorem sixNode52x127 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 8 3 2) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x126 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x128 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 9 4 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x37 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 10 5 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x128 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x129 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 8 4 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x126 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x130 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 9 5 2) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x129 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x38 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 10 6 3) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x63 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x131 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion52x63
  exact E

private theorem sixMotion52x64 : ([6,5,2]++[5,3,1]).Perm [6,5,5,3,2,1] ∨ ConjugateTable ([6,5,2]++[5,3,1]) [6,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x132 : Both (rowsShape [6,5,5,3,2,1]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,5,3,2,1]) sixNode52x131 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion52x64
  exact E

private theorem sixMotion52x65 : ([6,5,5,3,2,1]++[5,3,1]).Perm [9,7,6,4,4,1] ∨ ConjugateTable ([6,5,5,3,2,1]++[5,3,1]) [9,7,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x133 : Both (rowsShape [9,7,6,4,4,1]) (six 7 7 7 6 3 1) := by
  have E := six_join (w:=[9,7,6,4,4,1]) sixNode52x132 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion52x65
  exact E

private theorem sixNode52x134 : Both (rowsShape [9,7,6,6,4,4,2,2,1]) (six 9 9 9 8 5 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,2,1]) sixNode52x133 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion52x56
  exact E

private theorem sixNode52x135 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 9 6 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x134 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x27
  exact E

private theorem sixPath52x39 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 10 7 2) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x66 : ([6,5,5,3,2,1]++[5,3,2]).Perm [9,8,6,4,4,1] ∨ ConjugateTable ([6,5,5,3,2,1]++[5,3,2]) [9,8,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x136 : Both (rowsShape [9,8,6,4,4,1]) (six 7 7 7 6 4 1) := by
  have E := six_join (w:=[9,8,6,4,4,1]) sixNode52x132 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion52x66
  exact E

private theorem sixNode52x137 : Both (rowsShape [9,8,6,6,4,4,2,2,1]) (six 9 9 9 8 6 1) := by
  have E := six_join (w:=[9,8,6,6,4,4,2,2,1]) sixNode52x136 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion52x40
  exact E

private theorem sixNode52x138 : Both (rowsShape [12,9,7,6,4,4,2,2,1]) (six 10 10 10 9 7 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,2,1]) sixNode52x137 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x41
  exact E

private theorem sixPath52x40 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 10 8 1) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x138 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x42
  exact E

private theorem sixMotion52x67 : ([5,3,2]++[2,2]).Perm [5,5,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,2]) [5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x139 : Both (rowsShape [5,5,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion52x67
  exact E

private theorem sixMotion52x68 : ([5,5,2,1,1]++[4,4]).Perm [5,5,4,4,2,1,1] ∨ ConjugateTable ([5,5,2,1,1]++[4,4]) [5,5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x140 : Both (rowsShape [5,5,4,4,2,1,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[5,5,4,4,2,1,1]) sixNode52x139 sixAtom4_4x2_2_2_2 (by decide) sixMotion52x68
  exact E

private theorem sixMotion52x69 : ([5,5,4,4,2,1,1]++[4,4]).Perm [9,7,6,6,2] ∨ ConjugateTable ([5,5,4,4,2,1,1]++[4,4]) [9,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x141 : Both (rowsShape [9,7,6,6,2]) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=[9,7,6,6,2]) sixNode52x140 sixAtom4_4x2_2_2_2 (by decide) sixMotion52x69
  exact E

private theorem sixNode52x142 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 9 2 2) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x141 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x143 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 10 3 3) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x142 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x41 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 11 4 4) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixNode52x144 : Both (rowsShape [9,7,6,6,4,4,2,1,1]) (six 9 9 9 9 3 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,1,1]) sixNode52x141 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion52x19
  exact E

private theorem sixNode52x145 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 10 4 2) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x144 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x7
  exact E

private theorem sixPath52x42 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 11 5 3) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x70 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x146 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion52x70
  exact E

private theorem sixMotion52x71 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode52x147 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode52x146 sixAtom4_4x2_2_2_2 (by decide) sixMotion52x71
  exact E

private theorem sixMotion52x72 : ([6,5,4,4,2,1]++[4,4,1]).Perm [9,7,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[4,4,1]) [9,7,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x148 : Both (rowsShape [9,7,6,6,2,1]) (six 7 7 7 7 2 1) := by
  have E := six_join (w:=[9,7,6,6,2,1]) sixNode52x147 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion52x72
  exact E

private theorem sixNode52x149 : Both (rowsShape [9,7,6,6,4,4,2,2,1]) (six 9 9 9 9 4 1) := by
  have E := six_join (w:=[9,7,6,6,4,4,2,2,1]) sixNode52x148 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x26
  exact E

private theorem sixNode52x150 : Both (rowsShape [12,9,7,6,4,4,2,1,1]) (six 10 10 10 10 5 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,1,1]) sixNode52x149 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x27
  exact E

private theorem sixPath52x43 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 11 6 2) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x150 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion52x3
  exact E

private theorem sixMotion52x73 : ([6,5,4,4,2,1]++[4,4,2]).Perm [9,8,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[4,4,2]) [9,8,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode52x151 : Both (rowsShape [9,8,6,6,2,1]) (six 7 7 7 7 3 1) := by
  have E := six_join (w:=[9,8,6,6,2,1]) sixNode52x147 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x73
  exact E

private theorem sixNode52x152 : Both (rowsShape [9,8,6,6,4,4,2,2,1]) (six 9 9 9 9 5 1) := by
  have E := six_join (w:=[9,8,6,6,4,4,2,2,1]) sixNode52x151 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion52x59
  exact E

private theorem sixNode52x153 : Both (rowsShape [12,9,7,6,4,4,2,2,1]) (six 10 10 10 10 6 1) := by
  have E := six_join (w:=[12,9,7,6,4,4,2,2,1]) sixNode52x152 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x41
  exact E

private theorem sixPath52x44 : Both (rowsShape (finiteSourceRows 42)) (six 11 11 11 11 7 1) := by
  have E := six_join (w:=(finiteSourceRows 42)) sixNode52x153 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion52x42
  exact E

theorem sixEx52_valid : ∀ x ∈ sixEx52, SixLabel.valid 42 x := by
  simp only [sixEx52,List.forall_mem_cons]
  exact ⟨sixPath52x0,
    sixPath52x1,
    sixPath52x2,
    sixPath52x3,
    sixPath52x4,
    sixPath52x5,
    sixPath52x6,
    sixPath52x7,
    sixPath52x8,
    sixPath52x9,
    sixPath52x10,
    sixPath52x11,
    sixPath52x12,
    sixPath52x13,
    sixPath52x14,
    sixPath52x15,
    sixPath52x16,
    sixPath52x17,
    sixPath52x18,
    sixPath52x19,
    sixPath52x20,
    sixPath52x21,
    sixPath52x22,
    sixPath52x23,
    sixPath52x24,
    sixPath52x25,
    sixPath52x26,
    sixPath52x27,
    sixPath52x28,
    sixPath52x29,
    sixPath52x30,
    sixPath52x31,
    sixPath52x32,
    sixPath52x33,
    sixPath52x34,
    sixPath52x35,
    sixPath52x36,
    sixPath52x37,
    sixPath52x38,
    sixPath52x39,
    sixPath52x40,
    sixPath52x41,
    sixPath52x42,
    sixPath52x43,
    sixPath52x44,by simp⟩

#print axioms sixEx52_valid
end
end KiwiLean.S0047.FiniteCore
