import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion40
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms40Low
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion44x0 : ([3,3,2]++[4,3,3,1,1]).Perm [8,6,5,1] ∨ ConjugateTable ([3,3,2]++[4,3,3,1,1]) [8,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x0 : Both (rowsShape [8,6,5,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[8,6,5,1]) sixAtom3_3_2x2_2_1_1_1_1 ⟨true,sixAtom4_3_3_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion44x0
  exact E

private theorem sixMotion44x1 : ([8,6,5,1]++[5,4,2,1]).Perm [8,6,5,5,4,2,1,1] ∨ ConjugateTable ([8,6,5,1]++[5,4,2,1]) [8,6,5,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x1 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 6 6 5 5 5 5) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x0 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion44x1
  exact E

private theorem sixMotion44x2 : ([8,6,5,5,4,2,1,1]++[3,2,1]).Perm [11,8,6,5,4,2,1,1] ∨ ConjugateTable ([8,6,5,5,4,2,1,1]++[3,2,1]) [11,8,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x2 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 7 7 6 6 6 6) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixMotion44x3 : ([11,8,6,5,4,2,1,1]++[3,2,1]).Perm (finiteSourceRows 34) ∨ ConjugateTable ([11,8,6,5,4,2,1,1]++[3,2,1]) (finiteSourceRows 34) :=
  by decide +kernel

private theorem sixPath44x0 : Both (rowsShape (finiteSourceRows 34)) (six 8 8 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x4 : ([4,3,2]++[3,3,3,1,1]).Perm [8,6,5,1] ∨ ConjugateTable ([4,3,2]++[3,3,3,1,1]) [8,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x3 : Both (rowsShape [8,6,5,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[8,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion44x4
  exact E

private theorem sixNode44x4 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 6 6 6 5 5 4) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x3 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion44x1
  exact E

private theorem sixNode44x5 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 7 7 7 6 6 5) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x1 : Both (rowsShape (finiteSourceRows 34)) (six 8 8 8 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x5 : ([3,3,2,1,1]++[4,3,3]).Perm [8,6,5,1] ∨ ConjugateTable ([3,3,2,1,1]++[4,3,3]) [8,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x6 : Both (rowsShape [8,6,5,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[8,6,5,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion44x5
  exact E

private theorem sixNode44x7 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 6 6 6 6 4 4) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x6 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion44x1
  exact E

private theorem sixNode44x8 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 7 7 7 7 5 5) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x2 : Both (rowsShape (finiteSourceRows 34)) (six 8 8 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x6 : ([3,3,2,1,1]++[5,3,3]).Perm [8,6,5,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[5,3,3]) [8,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x9 : Both (rowsShape [8,6,5,1,1]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[8,6,5,1,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion44x6
  exact E

private theorem sixMotion44x7 : ([8,6,5,1,1]++[5,4,2]).Perm [8,6,5,5,4,2,1,1] ∨ ConjugateTable ([8,6,5,1,1]++[5,4,2]) [8,6,5,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x10 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 6 6 6 6 5 3) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x9 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion44x7
  exact E

private theorem sixNode44x11 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 7 7 7 7 6 4) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x3 : Both (rowsShape (finiteSourceRows 34)) (six 8 8 8 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x8 : ([5,3,2,1]++[3,3,3,1]).Perm [8,6,5,1,1] ∨ ConjugateTable ([5,3,2,1]++[3,3,3,1]) [8,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x12 : Both (rowsShape [8,6,5,1,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[8,6,5,1,1]) sixAtom5_3_2_1x2_2_2_2_2_1 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion44x8
  exact E

private theorem sixNode44x13 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 6 6 6 6 6 2) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x12 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion44x7
  exact E

private theorem sixNode44x14 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 7 7 7 7 7 3) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x4 : Both (rowsShape (finiteSourceRows 34)) (six 8 8 8 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixNode44x15 : Both (rowsShape [8,6,5,1]) (six 5 4 3 3 3 2) := by
  have E := six_join (w:=[8,6,5,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion44x4
  exact E

private theorem sixNode44x16 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 6 5 5 5 4) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x15 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion44x1
  exact E

private theorem sixNode44x17 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 7 6 6 6 5) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x5 : Both (rowsShape (finiteSourceRows 34)) (six 9 8 7 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x9 : ([3,3,3,1,1]++[5,3,2]).Perm [8,6,5,1,1] ∨ ConjugateTable ([3,3,3,1,1]++[5,3,2]) [8,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x18 : Both (rowsShape [8,6,5,1,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[8,6,5,1,1]) sixAtom3_3_3_1_1x3_2_2_2_1_1 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion44x9
  exact E

private theorem sixNode44x19 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 6 6 6 4 3) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x18 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion44x7
  exact E

private theorem sixNode44x20 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 7 7 7 5 4) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x6 : Both (rowsShape (finiteSourceRows 34)) (six 9 8 8 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixNode44x21 : Both (rowsShape [8,6,5,1,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,1,1]) sixAtom3_3_3_1_1x3_2_2_2_1_1 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion44x9
  exact E

private theorem sixNode44x22 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 6 6 6 5 2) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x21 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion44x7
  exact E

private theorem sixNode44x23 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 7 7 7 6 3) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x7 : Both (rowsShape (finiteSourceRows 34)) (six 9 8 8 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x10 : ([4,3,3,1]++[1]).Perm [4,3,3,1,1] ∨ ConjugateTable ([4,3,3,1]++[1]) [4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x24 : Both (rowsShape [4,3,3,1,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[4,3,3,1,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion44x10
  exact E

private theorem sixMotion44x11 : ([4,3,3,1,1]++[5,3,2]).Perm [8,6,5,2,1] ∨ ConjugateTable ([4,3,3,1,1]++[5,3,2]) [8,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x25 : Both (rowsShape [8,6,5,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[8,6,5,2,1]) sixNode44x24 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion44x11
  exact E

private theorem sixMotion44x12 : ([8,6,5,2,1]++[5,4,1]).Perm [8,6,5,5,4,2,1,1] ∨ ConjugateTable ([8,6,5,2,1]++[5,4,1]) [8,6,5,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x26 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x25 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion44x12
  exact E

private theorem sixNode44x27 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 7 7 7 7 2) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x8 : Both (rowsShape (finiteSourceRows 34)) (six 9 8 8 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x13 : ([3,3,3,1]++[4,3,2,1]).Perm [8,6,5,1] ∨ ConjugateTable ([3,3,3,1]++[4,3,2,1]) [8,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x28 : Both (rowsShape [8,6,5,1]) (six 5 5 3 3 2 2) := by
  have E := six_join (w:=[8,6,5,1]) sixAtom3_3_3_1x3_3_1_1_1_1 ⟨true,sixAtom4_3_2_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion44x13
  exact E

private theorem sixNode44x29 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 7 5 5 4 4) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x28 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion44x1
  exact E

private theorem sixNode44x30 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 6 6 5 5) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x9 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 7 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixNode44x31 : Both (rowsShape [8,6,5,1,1]) (six 5 5 3 3 3 2) := by
  have E := six_join (w:=[8,6,5,1,1]) sixAtom3_3_2_1_1x3_3_1_1_1_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion44x6
  exact E

private theorem sixNode44x32 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 7 5 5 5 3) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x31 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion44x7
  exact E

private theorem sixNode44x33 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 6 6 6 4) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x10 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 7 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x14 : ([4,3,1]++[2,2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,1]++[2,2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x34 : Both (rowsShape [5,4,2,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion44x14
  exact E

private theorem sixMotion44x15 : ([5,4,2,1]++[3,3,3,1]).Perm [8,6,5,2,1] ∨ ConjugateTable ([5,4,2,1]++[3,3,3,1]) [8,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x35 : Both (rowsShape [8,6,5,2,1]) (six 5 5 4 4 2 2) := by
  have E := six_join (w:=[8,6,5,2,1]) sixNode44x34 sixAtom3_3_3_1x2_2_2_2_1_1 (by decide) sixMotion44x15
  exact E

private theorem sixNode44x36 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 7 6 6 3 3) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x35 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion44x12
  exact E

private theorem sixNode44x37 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 7 7 4 4) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x11 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 8 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixNode44x38 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 7 6 6 4 2) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x35 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion44x12
  exact E

private theorem sixNode44x39 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 7 7 5 3) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x12 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 8 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixNode44x40 : Both (rowsShape [8,6,5,2,1]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[8,6,5,2,1]) sixNode44x34 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion44x15
  exact E

private theorem sixNode44x41 : Both (rowsShape [8,6,5,5,4,2,1,1]) (six 7 7 6 6 5 1) := by
  have E := six_join (w:=[8,6,5,5,4,2,1,1]) sixNode44x40 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion44x12
  exact E

private theorem sixNode44x42 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 7 7 6 2) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x2
  exact E

private theorem sixPath44x13 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 8 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x16 : ([4,3,1]++[4,4,1,1]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,3,1]++[4,4,1,1]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x43 : Both (rowsShape [4,4,4,3,1,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion44x16
  exact E

private theorem sixMotion44x17 : ([4,4,4,3,1,1,1]++[4,2,2,2]).Perm [11,8,5,4] ∨ ConjugateTable ([4,4,4,3,1,1,1]++[4,2,2,2]) [11,8,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x44 : Both (rowsShape [11,8,5,4]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[11,8,5,4]) sixNode44x43 sixAtom4_2_2_2x2_2_2_2_2 (by decide) sixMotion44x17
  exact E

private theorem sixMotion44x18 : ([11,8,5,4]++[6,2,1,1]).Perm [11,8,6,5,4,2,1,1] ∨ ConjugateTable ([11,8,5,4]++[6,2,1,1]) [11,8,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x45 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 7 7 7 1) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x44 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion44x18
  exact E

private theorem sixPath44x14 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 8 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x45 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x19 : ([5,3,1,1]++[4,4]).Perm [6,4,4,3,1] ∨ ConjugateTable ([5,3,1,1]++[4,4]) [6,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x46 : Both (rowsShape [6,4,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,4,4,3,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion44x19
  exact E

private theorem sixMotion44x20 : ([6,4,4,3,1]++[3,2,1]).Perm [8,6,5,3,1,1] ∨ ConjugateTable ([6,4,4,3,1]++[3,2,1]) [8,6,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x47 : Both (rowsShape [8,6,5,3,1,1]) (six 5 5 5 5 2 2) := by
  have E := six_join (w:=[8,6,5,3,1,1]) sixNode44x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x20
  exact E

private theorem sixMotion44x21 : ([8,6,5,3,1,1]++[5,4,1]).Perm [8,6,5,5,4,3,1,1,1] ∨ ConjugateTable ([8,6,5,3,1,1]++[5,4,1]) [8,6,5,5,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x48 : Both (rowsShape [8,6,5,5,4,3,1,1,1]) (six 7 7 7 7 3 3) := by
  have E := six_join (w:=[8,6,5,5,4,3,1,1,1]) sixNode44x47 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion44x21
  exact E

private theorem sixMotion44x22 : ([8,6,5,5,4,3,1,1,1]++[2,2]).Perm [11,8,6,5,4,2,1,1] ∨ ConjugateTable ([8,6,5,5,4,3,1,1,1]++[2,2]) [11,8,6,5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x49 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 8 8 3 3) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x48 sixAtom2_2x1_1_1_1 (by decide) sixMotion44x22
  exact E

private theorem sixPath44x15 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 9 9 4 4) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x49 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x23 : ([4,3,1,1,1]++[4,4]).Perm [4,4,4,3,1,1,1] ∨ ConjugateTable ([4,3,1,1,1]++[4,4]) [4,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x50 : Both (rowsShape [4,4,4,3,1,1,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[4,4,4,3,1,1,1]) sixAtom4_3_1_1_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion44x23
  exact E

private theorem sixNode44x51 : Both (rowsShape [11,8,5,4]) (six 6 6 6 6 2 2) := by
  have E := six_join (w:=[11,8,5,4]) sixNode44x50 sixAtom4_2_2_2x2_2_2_2_1_1 (by decide) sixMotion44x17
  exact E

private theorem sixNode44x52 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 8 8 4 2) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x51 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion44x18
  exact E

private theorem sixPath44x16 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 9 9 5 3) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixNode44x53 : Both (rowsShape [11,8,5,4]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[11,8,5,4]) sixNode44x50 sixAtom4_2_2_2x2_2_2_2_2 (by decide) sixMotion44x17
  exact E

private theorem sixNode44x54 : Both (rowsShape [11,8,6,5,4,2,1,1]) (six 8 8 8 8 5 1) := by
  have E := six_join (w:=[11,8,6,5,4,2,1,1]) sixNode44x53 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion44x18
  exact E

private theorem sixPath44x17 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 9 9 6 2) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion44x3
  exact E

private theorem sixMotion44x24 : ([5,3,1,1]++[4,4,1]).Perm [5,4,4,3,1,1,1] ∨ ConjugateTable ([5,3,1,1]++[4,4,1]) [5,4,4,3,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x55 : Both (rowsShape [5,4,4,3,1,1,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[5,4,4,3,1,1,1]) sixAtom5_3_1_1x2_2_2_2_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion44x24
  exact E

private theorem sixMotion44x25 : ([5,4,4,3,1,1,1]++[4,2,2,2]).Perm [11,8,5,4,1] ∨ ConjugateTable ([5,4,4,3,1,1,1]++[4,2,2,2]) [11,8,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode44x56 : Both (rowsShape [11,8,5,4,1]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[11,8,5,4,1]) sixNode44x55 sixAtom4_2_2_2x2_2_2_2_2 (by decide) sixMotion44x25
  exact E

private theorem sixMotion44x26 : ([11,8,5,4,1]++[6,2,2]).Perm [11,8,6,5,4,2,2,1] ∨ ConjugateTable ([11,8,5,4,1]++[6,2,2]) [11,8,6,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode44x57 : Both (rowsShape [11,8,6,5,4,2,2,1]) (six 8 8 8 8 6 1) := by
  have E := six_join (w:=[11,8,6,5,4,2,2,1]) sixNode44x56 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion44x26
  exact E

private theorem sixMotion44x27 : ([11,8,6,5,4,2,2,1]++[3,1,1]).Perm (finiteSourceRows 34) ∨ ConjugateTable ([11,8,6,5,4,2,2,1]++[3,1,1]) (finiteSourceRows 34) :=
  by decide +kernel

private theorem sixPath44x18 : Both (rowsShape (finiteSourceRows 34)) (six 9 9 9 9 7 1) := by
  have E := six_join (w:=(finiteSourceRows 34)) sixNode44x57 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion44x27
  exact E

theorem sixEx44_valid : ∀ x ∈ sixEx44, SixLabel.valid 34 x := by
  simp only [sixEx44,List.forall_mem_cons]
  exact ⟨sixPath44x0,
    sixPath44x1,
    sixPath44x2,
    sixPath44x3,
    sixPath44x4,
    sixPath44x5,
    sixPath44x6,
    sixPath44x7,
    sixPath44x8,
    sixPath44x9,
    sixPath44x10,
    sixPath44x11,
    sixPath44x12,
    sixPath44x13,
    sixPath44x14,
    sixPath44x15,
    sixPath44x16,
    sixPath44x17,
    sixPath44x18,by simp⟩

#print axioms sixEx44_valid
end
end KiwiLean.S0047.FiniteCore
