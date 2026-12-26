import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion46
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 48. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion48x0 : ([5,4,2,1]++[5,5,2]).Perm [5,5,5,4,2,2,1] ∨ ConjugateTable ([5,4,2,1]++[5,5,2]) [5,5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x0 : Both (rowsShape [5,5,5,4,2,2,1]) (six 4 4 4 4 4 4) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_4_2_1x2_2_2_2_2_2 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion48x0
  exact E

private theorem sixMotion48x1 : ([5,5,5,4,2,2,1]++[5,3,3,1]).Perm [11,9,7,5,4] ∨ ConjugateTable ([5,5,5,4,2,2,1]++[5,3,3,1]) [11,9,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x1 : Both (rowsShape [11,9,7,5,4]) (six 6 6 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x0 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixMotion48x2 : ([11,9,7,5,4]++[3,2,1]).Perm [11,9,7,5,4,3,2,1] ∨ ConjugateTable ([11,9,7,5,4]++[3,2,1]) [11,9,7,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x2 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 7 7 7 7 7 7) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixMotion48x3 : ([11,9,7,5,4,3,2,1]++[3,2,1]).Perm (finiteSourceRows 38) ∨ ConjugateTable ([11,9,7,5,4,3,2,1]++[3,2,1]) (finiteSourceRows 38) :=
  by decide +kernel

private theorem sixPath48x0 : Both (rowsShape (finiteSourceRows 38)) (six 8 8 8 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x4 : ([5,5,2]++[5,4,2,1]).Perm [5,5,5,4,2,2,1] ∨ ConjugateTable ([5,5,2]++[5,4,2,1]) [5,5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x3 : Both (rowsShape [5,5,5,4,2,2,1]) (six 5 4 4 4 4 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x3_2_2_2_2_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x4 : Both (rowsShape [11,9,7,5,4]) (six 7 6 6 6 6 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x3 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x5 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 7 7 7 7 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x1 : Both (rowsShape (finiteSourceRows 38)) (six 9 8 8 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x6 : Both (rowsShape [5,5,5,4,2,2,1]) (six 5 5 4 4 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x3_3_2_2_1_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x7 : Both (rowsShape [11,9,7,5,4]) (six 7 7 6 6 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x6 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x8 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 7 7 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x2 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x9 : Both (rowsShape [5,5,5,4,2,2,1]) (six 5 5 4 4 4 2) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_4_2_1x2_2_2_2_2_2 sixAtom5_5_2x3_3_2_2_2 (by decide) sixMotion48x0
  exact E

private theorem sixNode48x10 : Both (rowsShape [11,9,7,5,4]) (six 7 7 6 6 6 4) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x9 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x11 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 7 7 7 5) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x3 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x12 : Both (rowsShape [5,5,5,4,2,2,1]) (six 5 5 5 3 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_4_2_1x3_3_3_1_1_1 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion48x0
  exact E

private theorem sixNode48x13 : Both (rowsShape [11,9,7,5,4]) (six 7 7 7 5 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x12 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x14 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 8 6 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x4 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 9 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x5 : ([5,4,2]++[4,3]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,4,2]++[4,3]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x15 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion48x5
  exact E

private theorem sixMotion48x6 : ([5,5,4,3,1]++[5,5,2]).Perm [5,5,5,5,4,3,2,1] ∨ ConjugateTable ([5,5,4,3,1]++[5,5,2]) [5,5,5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x16 : Both (rowsShape [5,5,5,5,4,3,2,1]) (six 6 6 6 5 4 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,2,1]) sixNode48x15 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion48x6
  exact E

private theorem sixMotion48x7 : ([5,5,5,5,4,3,2,1]++[3,2,1]).Perm [11,9,7,5,4] ∨ ConjugateTable ([5,5,5,5,4,3,2,1]++[3,2,1]) [11,9,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x17 : Both (rowsShape [11,9,7,5,4]) (six 7 7 7 6 5 4) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x7
  exact E

private theorem sixNode48x18 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 8 7 6 5) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x5 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 9 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x8 : ([5,4,2]++[2,1]).Perm [5,4,2,2,1] ∨ ConjugateTable ([5,4,2]++[2,1]) [5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x19 : Both (rowsShape [5,4,2,2,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,2,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom2_1x1_1_1 (by decide) sixMotion48x8
  exact E

private theorem sixMotion48x9 : ([5,4,2,2,1]++[4,4,3]).Perm [8,7,5,4,1] ∨ ConjugateTable ([5,4,2,2,1]++[4,4,3]) [8,7,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x20 : Both (rowsShape [8,7,5,4,1]) (six 5 5 5 4 4 2) := by
  have E := six_join (w:=[8,7,5,4,1]) sixNode48x19 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion48x9
  exact E

private theorem sixMotion48x10 : ([8,7,5,4,1]++[6,3,2]).Perm [8,7,6,5,4,3,2,1] ∨ ConjugateTable ([8,7,5,4,1]++[6,3,2]) [8,7,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x21 : Both (rowsShape [8,7,6,5,4,3,2,1]) (six 7 7 7 6 6 3) := by
  have E := six_join (w:=[8,7,6,5,4,3,2,1]) sixNode48x20 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion48x10
  exact E

private theorem sixMotion48x11 : ([8,7,6,5,4,3,2,1]++[3,2,1]).Perm [11,9,7,5,4,3,2,1] ∨ ConjugateTable ([8,7,6,5,4,3,2,1]++[3,2,1]) [11,9,7,5,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x22 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 8 7 7 4) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x11
  exact E

private theorem sixPath48x6 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 9 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x12 : ([5,3,2]++[4,4]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x23 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion48x12
  exact E

private theorem sixNode48x24 : Both (rowsShape [5,5,5,5,4,3,2,1]) (six 6 6 6 6 3 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,2,1]) sixNode48x23 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion48x6
  exact E

private theorem sixNode48x25 : Both (rowsShape [11,9,7,5,4]) (six 7 7 7 7 4 4) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x7
  exact E

private theorem sixNode48x26 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 8 8 5 5) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x7 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 9 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x13 : ([5,3,2]++[2,2]).Perm [5,5,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,2]) [5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x27 : Both (rowsShape [5,5,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion48x13
  exact E

private theorem sixMotion48x14 : ([5,5,2,1,1]++[5,4,2]).Perm [5,5,5,4,2,2,1,1] ∨ ConjugateTable ([5,5,2,1,1]++[5,4,2]) [5,5,5,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x28 : Both (rowsShape [5,5,5,4,2,2,1,1]) (six 5 5 5 5 3 2) := by
  have E := six_join (w:=[5,5,5,4,2,2,1,1]) sixNode48x27 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion48x14
  exact E

private theorem sixMotion48x15 : ([5,5,5,4,2,2,1,1]++[5,3,3]).Perm [11,9,7,5,4] ∨ ConjugateTable ([5,5,5,4,2,2,1,1]++[5,3,3]) [11,9,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x29 : Both (rowsShape [11,9,7,5,4]) (six 7 7 7 7 5 3) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x28 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion48x15
  exact E

private theorem sixNode48x30 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 8 8 6 4) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x8 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 9 9 7 5) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x16 : ([5,4,2]++[2,2]).Perm [5,5,2,2,1] ∨ ConjugateTable ([5,4,2]++[2,2]) [5,5,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x31 : Both (rowsShape [5,5,2,2,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[5,5,2,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion48x16
  exact E

private theorem sixMotion48x17 : ([5,5,2,2,1]++[5,4,1]).Perm [5,5,5,4,2,2,1,1] ∨ ConjugateTable ([5,5,2,2,1]++[5,4,1]) [5,5,5,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x32 : Both (rowsShape [5,5,5,4,2,2,1,1]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[5,5,5,4,2,2,1,1]) sixNode48x31 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion48x17
  exact E

private theorem sixNode48x33 : Both (rowsShape [11,9,7,5,4]) (six 7 7 7 7 6 2) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x32 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion48x15
  exact E

private theorem sixNode48x34 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 8 8 7 3) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x9 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 9 9 8 4) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x34 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x18 : ([4,3,3,1]++[4,3,3]).Perm [4,4,3,3,3,3,1] ∨ ConjugateTable ([4,3,3,1]++[4,3,3]) [4,4,3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x35 : Both (rowsShape [4,4,3,3,3,3,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,3,3,3,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion48x18
  exact E

private theorem sixMotion48x19 : ([4,4,3,3,3,3,1]++[5,2,2,1]).Perm [11,9,7,3,1] ∨ ConjugateTable ([4,4,3,3,3,3,1]++[5,2,2,1]) [11,9,7,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x36 : Both (rowsShape [11,9,7,3,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[11,9,7,3,1]) sixNode48x35 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion48x19
  exact E

private theorem sixMotion48x20 : ([11,9,7,3,1]++[5,4,2]).Perm [11,9,7,5,4,3,2,1] ∨ ConjugateTable ([11,9,7,3,1]++[5,4,2]) [11,9,7,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x37 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 8 8 8 8 8 2) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x36 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion48x20
  exact E

private theorem sixPath48x10 : Both (rowsShape (finiteSourceRows 38)) (six 9 9 9 9 9 3) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x38 : Both (rowsShape [5,5,5,4,2,2,1]) (six 6 4 4 4 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x4_2_2_2_1_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x39 : Both (rowsShape [11,9,7,5,4]) (six 8 6 6 6 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x38 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x40 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 7 7 7 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x11 : Both (rowsShape (finiteSourceRows 38)) (six 10 8 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x21 : ([5,5,2]++[1]).Perm [5,5,2,1] ∨ ConjugateTable ([5,5,2]++[1]) [5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x41 : Both (rowsShape [5,5,2,1]) (six 4 2 2 2 2 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom5_5_2x3_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion48x21
  exact E

private theorem sixMotion48x22 : ([5,5,2,1]++[5,4,2]).Perm [5,5,5,4,2,2,1] ∨ ConjugateTable ([5,5,2,1]++[5,4,2]) [5,5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x42 : Both (rowsShape [5,5,5,4,2,2,1]) (six 6 4 4 4 4 2) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixNode48x41 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion48x22
  exact E

private theorem sixNode48x43 : Both (rowsShape [11,9,7,5,4]) (six 8 6 6 6 6 4) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x42 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x44 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 7 7 7 7 5) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x12 : Both (rowsShape (finiteSourceRows 38)) (six 10 8 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x45 : Both (rowsShape [5,5,5,4,2,2,1]) (six 6 5 4 3 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x4_3_2_1_1_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x46 : Both (rowsShape [11,9,7,5,4]) (six 8 7 6 5 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x45 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x47 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 8 7 6 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x13 : Both (rowsShape (finiteSourceRows 38)) (six 10 9 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x48 : Both (rowsShape [5,4,2,2,1]) (six 4 3 2 2 2 1) := by
  have E := six_join (w:=[5,4,2,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom2_1x2_1 (by decide) sixMotion48x8
  exact E

private theorem sixNode48x49 : Both (rowsShape [8,7,5,4,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[8,7,5,4,1]) sixNode48x48 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion48x9
  exact E

private theorem sixNode48x50 : Both (rowsShape [8,7,6,5,4,3,2,1]) (six 8 7 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,5,4,3,2,1]) sixNode48x49 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion48x10
  exact E

private theorem sixNode48x51 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 8 7 7 7 4) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x11
  exact E

private theorem sixPath48x14 : Both (rowsShape (finiteSourceRows 38)) (six 10 9 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x23 : ([5,4,3]++[3,3]).Perm [5,5,5,2,1] ∨ ConjugateTable ([5,4,3]++[3,3]) [5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x52 : Both (rowsShape [5,5,5,2,1]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[5,5,5,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom3_3x2_2_2 (by decide) sixMotion48x23
  exact E

private theorem sixMotion48x24 : ([5,5,5,2,1]++[5,4,3]).Perm [5,5,5,5,4,3,2,1] ∨ ConjugateTable ([5,5,5,2,1]++[5,4,3]) [5,5,5,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x53 : Both (rowsShape [5,5,5,5,4,3,2,1]) (six 7 6 6 4 4 3) := by
  have E := six_join (w:=[5,5,5,5,4,3,2,1]) sixNode48x52 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion48x24
  exact E

private theorem sixNode48x54 : Both (rowsShape [11,9,7,5,4]) (six 8 7 7 5 5 4) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x53 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x7
  exact E

private theorem sixNode48x55 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 8 8 6 6 5) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x15 : Both (rowsShape (finiteSourceRows 38)) (six 10 9 9 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x25 : ([5,4,2]++[5,5,1]).Perm [5,5,5,4,2,1] ∨ ConjugateTable ([5,4,2]++[5,5,1]) [5,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x56 : Both (rowsShape [5,5,5,4,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[5,5,5,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion48x25
  exact E

private theorem sixMotion48x26 : ([5,5,5,4,2,1]++[2,1]).Perm [5,5,5,4,2,2,1,1] ∨ ConjugateTable ([5,5,5,4,2,1]++[2,1]) [5,5,5,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x57 : Both (rowsShape [5,5,5,4,2,2,1,1]) (six 6 5 5 4 4 1) := by
  have E := six_join (w:=[5,5,5,4,2,2,1,1]) sixNode48x56 sixAtom2_1x1_1_1 (by decide) sixMotion48x26
  exact E

private theorem sixNode48x58 : Both (rowsShape [11,9,7,5,4]) (six 8 7 7 6 6 2) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x57 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion48x15
  exact E

private theorem sixNode48x59 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 8 8 7 7 3) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x58 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x16 : Both (rowsShape (finiteSourceRows 38)) (six 10 9 9 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x27 : ([4,3,3,1]++[4,4,3]).Perm [4,4,4,3,3,3,1] ∨ ConjugateTable ([4,3,3,1]++[4,4,3]) [4,4,4,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x60 : Both (rowsShape [4,4,4,3,3,3,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,3,3,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_4_3x3_2_2_2_2 (by decide) sixMotion48x27
  exact E

private theorem sixMotion48x28 : ([4,4,4,3,3,3,1]++[5,2,2,1]).Perm [11,9,7,4,1] ∨ ConjugateTable ([4,4,4,3,3,3,1]++[5,2,2,1]) [11,9,7,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode48x61 : Both (rowsShape [11,9,7,4,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[11,9,7,4,1]) sixNode48x60 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion48x28
  exact E

private theorem sixMotion48x29 : ([11,9,7,4,1]++[5,3,2]).Perm [11,9,7,5,4,3,2,1] ∨ ConjugateTable ([11,9,7,4,1]++[5,3,2]) [11,9,7,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x62 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 8 8 8 8 1) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x61 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion48x29
  exact E

private theorem sixPath48x17 : Both (rowsShape (finiteSourceRows 38)) (six 10 9 9 9 9 2) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x63 : Both (rowsShape [5,5,5,4,2,2,1]) (six 6 6 3 3 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x4_4_1_1_1_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x64 : Both (rowsShape [11,9,7,5,4]) (six 8 8 5 5 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x63 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x65 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 9 9 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x18 : Both (rowsShape (finiteSourceRows 38)) (six 10 10 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x66 : Both (rowsShape [5,5,5,4,2,2,1]) (six 7 4 4 3 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x5_2_2_1_1_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x67 : Both (rowsShape [11,9,7,5,4]) (six 9 6 6 5 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x66 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x68 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 10 7 7 6 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x19 : Both (rowsShape (finiteSourceRows 38)) (six 11 8 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixMotion48x30 : ([5,5,2,1]++[1]).Perm [5,5,2,1,1] ∨ ConjugateTable ([5,5,2,1]++[1]) [5,5,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode48x69 : Both (rowsShape [5,5,2,1,1]) (six 5 2 2 2 2 1) := by
  have E := six_join (w:=[5,5,2,1,1]) sixNode48x41 sixAtom1x1 (by decide) sixMotion48x30
  exact E

private theorem sixNode48x70 : Both (rowsShape [5,5,5,4,2,2,1,1]) (six 7 4 4 4 4 2) := by
  have E := six_join (w:=[5,5,5,4,2,2,1,1]) sixNode48x69 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion48x14
  exact E

private theorem sixNode48x71 : Both (rowsShape [11,9,7,5,4]) (six 9 6 6 6 6 3) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x70 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion48x15
  exact E

private theorem sixNode48x72 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 10 7 7 7 7 4) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x20 : Both (rowsShape (finiteSourceRows 38)) (six 11 8 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x73 : Both (rowsShape [5,5,5,4,2,2,1]) (six 7 5 3 3 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x5_3_1_1_1_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x74 : Both (rowsShape [11,9,7,5,4]) (six 9 7 5 5 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x73 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x75 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 10 8 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x74 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x21 : Both (rowsShape (finiteSourceRows 38)) (six 11 9 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

private theorem sixNode48x76 : Both (rowsShape [5,5,5,4,2,2,1]) (six 8 4 3 3 3 3) := by
  have E := six_join (w:=[5,5,5,4,2,2,1]) sixAtom5_5_2x6_2_1_1_1_1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion48x4
  exact E

private theorem sixNode48x77 : Both (rowsShape [11,9,7,5,4]) (six 10 6 5 5 5 5) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode48x76 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion48x1
  exact E

private theorem sixNode48x78 : Both (rowsShape [11,9,7,5,4,3,2,1]) (six 11 7 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,5,4,3,2,1]) sixNode48x77 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x2
  exact E

private theorem sixPath48x22 : Both (rowsShape (finiteSourceRows 38)) (six 12 8 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 38)) sixNode48x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion48x3
  exact E

theorem sixEx48_valid : ∀ x ∈ sixEx48, SixLabel.valid 38 x := by
  simp only [sixEx48,List.forall_mem_cons]
  exact ⟨sixPath48x0,
    sixPath48x1,
    sixPath48x2,
    sixPath48x3,
    sixPath48x4,
    sixPath48x5,
    sixPath48x6,
    sixPath48x7,
    sixPath48x8,
    sixPath48x9,
    sixPath48x10,
    sixPath48x11,
    sixPath48x12,
    sixPath48x13,
    sixPath48x14,
    sixPath48x15,
    sixPath48x16,
    sixPath48x17,
    sixPath48x18,
    sixPath48x19,
    sixPath48x20,
    sixPath48x21,
    sixPath48x22,by simp⟩

#print axioms sixEx48_valid
end
end KiwiLean.S0047.FiniteCore
