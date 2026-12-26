import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion50
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Low
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Low
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixAtoms50Low
import KiwiLean.S0047.FiniteSixAtoms50Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1

/-! Explicit six-row paths at degree 50. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion50x0 : ([3,2,2,1]++[4,4,4]).Perm [4,4,4,3,2,2,1] ∨ ConjugateTable ([3,2,2,1]++[4,4,4]) [4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x0 : Both (rowsShape [4,4,4,3,2,2,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[4,4,4,3,2,2,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion50x0
  exact E

private theorem sixMotion50x1 : ([4,4,4,3,2,2,1]++[5,3,3,1]).Perm [11,9,7,4,1] ∨ ConjugateTable ([4,4,4,3,2,2,1]++[5,3,3,1]) [11,9,7,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x1 : Both (rowsShape [11,9,7,4,1]) (six 6 6 5 5 5 5) := by
  have E := six_join (w:=[11,9,7,4,1]) sixNode50x0 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x1
  exact E

private theorem sixMotion50x2 : ([11,9,7,4,1]++[6,4,2]).Perm [11,9,7,6,4,4,2,1] ∨ ConjugateTable ([11,9,7,4,1]++[6,4,2]) [11,9,7,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x2 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 8 8 7 7 7 7) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x1 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x2
  exact E

private theorem sixMotion50x3 : ([11,9,7,6,4,4,2,1]++[3,2,1]).Perm (finiteSourceRows 40) ∨ ConjugateTable ([11,9,7,6,4,4,2,1]++[3,2,1]) (finiteSourceRows 40) :=
  by decide +kernel

private theorem sixPath50x0 : Both (rowsShape (finiteSourceRows 40)) (six 9 9 8 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x4 : ([4,2,2,1]++[4,4,3]).Perm [4,4,4,3,2,2,1] ∨ ConjugateTable ([4,2,2,1]++[4,4,3]) [4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x3 : Both (rowsShape [4,4,4,3,2,2,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[4,4,4,3,2,2,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x4
  exact E

private theorem sixNode50x4 : Both (rowsShape [11,9,7,4,1]) (six 6 6 6 5 5 4) := by
  have E := six_join (w:=[11,9,7,4,1]) sixNode50x3 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x1
  exact E

private theorem sixNode50x5 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 8 8 8 7 7 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x4 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x2
  exact E

private theorem sixPath50x1 : Both (rowsShape (finiteSourceRows 40)) (six 9 9 9 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x5 : ([4,3,2,1]++[4,4,2]).Perm [4,4,4,3,2,2,1] ∨ ConjugateTable ([4,3,2,1]++[4,4,2]) [4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x6 : Both (rowsShape [4,4,4,3,2,2,1]) (six 4 4 4 4 2 2) := by
  have E := six_join (w:=[4,4,4,3,2,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x5
  exact E

private theorem sixNode50x7 : Both (rowsShape [11,9,7,4,1]) (six 6 6 6 6 4 4) := by
  have E := six_join (w:=[11,9,7,4,1]) sixNode50x6 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x1
  exact E

private theorem sixNode50x8 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 8 8 8 8 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x7 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x2
  exact E

private theorem sixPath50x2 : Both (rowsShape (finiteSourceRows 40)) (six 9 9 9 9 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x9 : Both (rowsShape [4,4,4,3,2,2,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[4,4,4,3,2,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x5
  exact E

private theorem sixNode50x10 : Both (rowsShape [11,9,7,4,1]) (six 6 6 6 6 5 3) := by
  have E := six_join (w:=[11,9,7,4,1]) sixNode50x9 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x1
  exact E

private theorem sixNode50x11 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 8 8 8 8 7 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x10 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x2
  exact E

private theorem sixPath50x3 : Both (rowsShape (finiteSourceRows 40)) (six 9 9 9 9 8 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x6 : ([4,4,2,1]++[4,4,2,1]).Perm [4,4,4,4,2,2,1,1] ∨ ConjugateTable ([4,4,2,1]++[4,4,2,1]) [4,4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x12 : Both (rowsShape [4,4,4,4,2,2,1,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[4,4,4,4,2,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x6
  exact E

private theorem sixMotion50x7 : ([4,4,4,4,2,2,1,1]++[4,4,3]).Perm [11,9,7,6] ∨ ConjugateTable ([4,4,4,4,2,2,1,1]++[4,4,3]) [11,9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x13 : Both (rowsShape [11,9,7,6]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x12 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x7
  exact E

private theorem sixMotion50x8 : ([11,9,7,6]++[4,4,2,1]).Perm [11,9,7,6,4,4,2,1] ∨ ConjugateTable ([11,9,7,6]++[4,4,2,1]) [11,9,7,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x14 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 8 8 8 8 8 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x13 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x4 : Both (rowsShape (finiteSourceRows 40)) (six 9 9 9 9 9 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x9 : ([5,3,3,1]++[2]).Perm [5,3,3,2,1] ∨ ConjugateTable ([5,3,3,1]++[2]) [5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x15 : Both (rowsShape [5,3,3,2,1]) (six 4 2 2 2 2 2) := by
  have E := six_join (w:=[5,3,3,2,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom2x2 (by decide) sixMotion50x9
  exact E

private theorem sixMotion50x10 : ([5,3,3,2,1]++[4,4,4]).Perm [8,7,6,4,1] ∨ ConjugateTable ([5,3,3,2,1]++[4,4,4]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x16 : Both (rowsShape [8,7,6,4,1]) (six 6 4 4 4 4 4) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x15 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion50x10
  exact E

private theorem sixMotion50x11 : ([8,7,6,4,1]++[6,4,2]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,4,1]++[6,4,2]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x17 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 6 6 6 6 6) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x16 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixMotion50x12 : ([8,7,6,6,4,4,2,1]++[3,2,1]).Perm [11,9,7,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,4,2,1]++[3,2,1]) [11,9,7,6,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x18 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 7 7 7 7 7) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x17 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x5 : Both (rowsShape (finiteSourceRows 40)) (six 10 8 8 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x19 : Both (rowsShape [4,4,4,3,2,2,1]) (six 5 4 3 3 3 2) := by
  have E := six_join (w:=[4,4,4,3,2,2,1]) sixAtom4_2_2_1x3_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x4
  exact E

private theorem sixNode50x20 : Both (rowsShape [11,9,7,4,1]) (six 7 6 5 5 5 4) := by
  have E := six_join (w:=[11,9,7,4,1]) sixNode50x19 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x1
  exact E

private theorem sixNode50x21 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 8 7 7 7 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x20 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x2
  exact E

private theorem sixPath50x6 : Both (rowsShape (finiteSourceRows 40)) (six 10 9 8 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x13 : ([4,4,3]++[2,1]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,4,3]++[2,1]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x22 : Both (rowsShape [4,4,3,2,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x13
  exact E

private theorem sixMotion50x14 : ([4,4,3,2,1]++[5,4,3]).Perm [8,7,6,4,1] ∨ ConjugateTable ([4,4,3,2,1]++[5,4,3]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x23 : Both (rowsShape [8,7,6,4,1]) (six 6 5 5 4 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x22 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion50x14
  exact E

private theorem sixNode50x24 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 7 7 6 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x23 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x25 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 8 8 7 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x7 : Both (rowsShape (finiteSourceRows 40)) (six 10 9 9 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x15 : ([5,4,3]++[2,1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,3]++[2,1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x26 : Both (rowsShape [5,4,3,2,1]) (six 4 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x15
  exact E

private theorem sixMotion50x16 : ([5,4,3,2,1]++[4,4,3]).Perm [8,7,6,4,1] ∨ ConjugateTable ([5,4,3,2,1]++[4,4,3]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x27 : Both (rowsShape [8,7,6,4,1]) (six 6 5 5 4 4 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x26 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x16
  exact E

private theorem sixNode50x28 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 7 7 6 6 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x27 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x29 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 8 8 7 7 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x8 : Both (rowsShape (finiteSourceRows 40)) (six 10 9 9 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x17 : ([5,4,3]++[4,4]).Perm [5,4,4,4,3] ∨ ConjugateTable ([5,4,3]++[4,4]) [5,4,4,4,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x30 : Both (rowsShape [5,4,4,4,3]) (six 5 4 4 4 2 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixMotion50x18 : ([5,4,4,4,3]++[3,2,1]).Perm [8,7,6,4,1] ∨ ConjugateTable ([5,4,4,4,3]++[3,2,1]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x31 : Both (rowsShape [8,7,6,4,1]) (six 6 5 5 5 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x32 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 7 7 7 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x31 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x33 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 8 8 8 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x9 : Both (rowsShape (finiteSourceRows 40)) (six 10 9 9 9 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x34 : Both (rowsShape [4,4,4,4,2,2,1,1]) (six 5 4 4 4 3 2) := by
  have E := six_join (w:=[4,4,4,4,2,2,1,1]) sixAtom4_4_2_1x3_2_2_2_1_1 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x6
  exact E

private theorem sixNode50x35 : Both (rowsShape [11,9,7,6]) (six 7 6 6 6 5 3) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x34 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x7
  exact E

private theorem sixNode50x36 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 8 8 8 7 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x35 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x10 : Both (rowsShape (finiteSourceRows 40)) (six 10 9 9 9 8 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x19 : ([4,4,2,1]++[1]).Perm [4,4,2,1,1] ∨ ConjugateTable ([4,4,2,1]++[1]) [4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x37 : Both (rowsShape [4,4,2,1,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion50x19
  exact E

private theorem sixMotion50x20 : ([4,4,2,1,1]++[4,4,2]).Perm [4,4,4,4,2,2,1,1] ∨ ConjugateTable ([4,4,2,1,1]++[4,4,2]) [4,4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x38 : Both (rowsShape [4,4,4,4,2,2,1,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,4,2,2,1,1]) sixNode50x37 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x20
  exact E

private theorem sixNode50x39 : Both (rowsShape [11,9,7,6]) (six 7 6 6 6 6 2) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x38 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x7
  exact E

private theorem sixNode50x40 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 8 8 8 8 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x39 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x11 : Both (rowsShape (finiteSourceRows 40)) (six 10 9 9 9 9 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x21 : ([5,3,2]++[3,1]).Perm [5,3,3,2,1] ∨ ConjugateTable ([5,3,2]++[3,1]) [5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x41 : Both (rowsShape [5,3,3,2,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[5,3,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_2 (by decide) sixMotion50x21
  exact E

private theorem sixNode50x42 : Both (rowsShape [8,7,6,4,1]) (six 6 6 4 4 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x41 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion50x10
  exact E

private theorem sixNode50x43 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 6 6 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x42 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x44 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 7 7 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x43 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x12 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x22 : ([5,4,2]++[3,1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x45 : Both (rowsShape [5,4,3,2,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1x2_2 (by decide) sixMotion50x22
  exact E

private theorem sixNode50x46 : Both (rowsShape [8,7,6,4,1]) (six 6 6 4 4 4 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x45 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x16
  exact E

private theorem sixNode50x47 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 6 6 6 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x46 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x48 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 7 7 7 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x13 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x49 : Both (rowsShape [4,4,3,2,1]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x13
  exact E

private theorem sixNode50x50 : Both (rowsShape [8,7,6,4,1]) (six 6 6 5 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x49 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion50x14
  exact E

private theorem sixNode50x51 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 7 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x50 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x52 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 8 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x14 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 9 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x52 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x23 : ([4,4,4]++[2,1]).Perm [4,4,4,2,1] ∨ ConjugateTable ([4,4,4]++[2,1]) [4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x53 : Both (rowsShape [4,4,4,2,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x23
  exact E

private theorem sixMotion50x24 : ([4,4,4,2,1]++[5,3,3]).Perm [8,7,6,4,1] ∨ ConjugateTable ([4,4,4,2,1]++[5,3,3]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x54 : Both (rowsShape [8,7,6,4,1]) (six 6 6 5 4 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x53 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion50x24
  exact E

private theorem sixNode50x55 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 7 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x54 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x56 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 8 7 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x15 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 9 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x57 : Both (rowsShape [4,4,4,4,2,2,1,1]) (six 5 5 4 3 3 2) := by
  have E := six_join (w:=[4,4,4,4,2,2,1,1]) sixAtom4_4_2_1x3_3_2_1_1_1 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x6
  exact E

private theorem sixNode50x58 : Both (rowsShape [11,9,7,6]) (six 7 7 6 5 5 3) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x57 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x7
  exact E

private theorem sixNode50x59 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 8 7 7 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x58 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x16 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 9 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x60 : Both (rowsShape [5,4,4,4,3]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x3_3_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x61 : Both (rowsShape [8,7,6,4,1]) (six 6 6 5 5 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x62 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 7 7 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x61 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x63 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 8 8 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x17 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 9 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x25 : ([4,3,1]++[2,2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,1]++[2,2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x64 : Both (rowsShape [5,4,2,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion50x25
  exact E

private theorem sixMotion50x26 : ([5,4,2,1]++[4,4,2,1]).Perm [8,6,4,4,1] ∨ ConjugateTable ([5,4,2,1]++[4,4,2,1]) [8,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x65 : Both (rowsShape [8,6,4,4,1]) (six 5 5 4 4 3 2) := by
  have E := six_join (w:=[8,6,4,4,1]) sixNode50x64 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x26
  exact E

private theorem sixMotion50x27 : ([8,6,4,4,1]++[4,4,2]).Perm [8,7,6,6,2,2,1,1] ∨ ConjugateTable ([8,6,4,4,1]++[4,4,2]) [8,7,6,6,2,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x66 : Both (rowsShape [8,7,6,6,2,2,1,1]) (six 7 7 6 6 4 3) := by
  have E := six_join (w:=[8,7,6,6,2,2,1,1]) sixNode50x65 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x27
  exact E

private theorem sixMotion50x28 : ([8,7,6,6,2,2,1,1]++[4,4,3]).Perm [11,9,7,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,2,2,1,1]++[4,4,3]) [11,9,7,6,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x67 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 8 8 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x66 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x28
  exact E

private theorem sixPath50x18 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 9 9 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x68 : Both (rowsShape [4,4,4,4,2,2,1,1]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[4,4,4,4,2,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_2_1x3_3_2_2_1 (by decide) sixMotion50x6
  exact E

private theorem sixNode50x69 : Both (rowsShape [11,9,7,6]) (six 7 7 6 6 5 2) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x68 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x7
  exact E

private theorem sixNode50x70 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 8 8 7 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x69 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x19 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 9 9 8 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x29 : ([3,3,2]++[3,3,2,1,1]).Perm [3,3,3,3,2,2,1,1] ∨ ConjugateTable ([3,3,2]++[3,3,2,1,1]) [3,3,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x71 : Both (rowsShape [3,3,3,3,2,2,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[3,3,3,3,2,2,1,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2_1_1x2_2_2_2_2 (by decide) sixMotion50x29
  exact E

private theorem sixMotion50x30 : ([3,3,3,3,2,2,1,1]++[4,3,3]).Perm [11,9,7,1] ∨ ConjugateTable ([3,3,3,3,2,2,1,1]++[4,3,3]) [11,9,7,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x72 : Both (rowsShape [11,9,7,1]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[11,9,7,1]) sixNode50x71 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion50x30
  exact E

private theorem sixMotion50x31 : ([11,9,7,1]++[6,2,2,1]).Perm [11,9,7,6,2,2,1,1] ∨ ConjugateTable ([11,9,7,1]++[6,2,2,1]) [11,9,7,6,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x73 : Both (rowsShape [11,9,7,6,2,2,1,1]) (six 8 8 7 7 7 2) := by
  have E := six_join (w:=[11,9,7,6,2,2,1,1]) sixNode50x72 ⟨true,sixAtom6_2_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x31
  exact E

private theorem sixMotion50x32 : ([11,9,7,6,2,2,1,1]++[4,4,3]).Perm (finiteSourceRows 40) ∨ ConjugateTable ([11,9,7,6,2,2,1,1]++[4,4,3]) (finiteSourceRows 40) :=
  by decide +kernel

private theorem sixPath50x20 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 9 9 9 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x73 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x32
  exact E

private theorem sixNode50x74 : Both (rowsShape [5,4,3,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_3x3_3_3_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x15
  exact E

private theorem sixNode50x75 : Both (rowsShape [8,7,6,4,1]) (six 6 6 6 3 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x74 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x16
  exact E

private theorem sixNode50x76 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 8 5 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x75 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x77 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 6 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x76 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x21 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x77 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x78 : Both (rowsShape [5,4,4,4,3]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x3_3_3_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x79 : Both (rowsShape [8,7,6,4,1]) (six 6 6 6 4 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x80 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 8 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x79 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x81 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x22 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x33 : ([5,4,2]++[3,2,1]).Perm [6,5,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,2,1]) [6,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x82 : Both (rowsShape [6,5,3,2,1]) (six 3 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x33
  exact E

private theorem sixMotion50x34 : ([6,5,3,2,1]++[4,4,3]).Perm [8,7,6,4,2,1] ∨ ConjugateTable ([6,5,3,2,1]++[4,4,3]) [8,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x83 : Both (rowsShape [8,7,6,4,2,1]) (six 5 5 5 5 5 3) := by
  have E := six_join (w:=[8,7,6,4,2,1]) sixNode50x82 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x34
  exact E

private theorem sixMotion50x35 : ([8,7,6,4,2,1]++[6,4]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,4,2,1]++[6,4]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x84 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 8 6 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x83 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x35
  exact E

private theorem sixNode50x85 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 7 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x23 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x36 : ([5,4,2]++[4,4,3]).Perm [6,6,5,4,1] ∨ ConjugateTable ([5,4,2]++[4,4,3]) [6,6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x86 : Both (rowsShape [6,6,5,4,1]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,4,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x36
  exact E

private theorem sixMotion50x37 : ([6,6,5,4,1]++[5,4,2]).Perm [8,7,6,6,4,2] ∨ ConjugateTable ([6,6,5,4,1]++[5,4,2]) [8,7,6,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x87 : Both (rowsShape [8,7,6,6,4,2]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,2]) sixNode50x86 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x37
  exact E

private theorem sixMotion50x38 : ([8,7,6,6,4,2]++[4,2]).Perm [8,7,6,6,4,4,2,2] ∨ ConjugateTable ([8,7,6,6,4,2]++[4,2]) [8,7,6,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x88 : Both (rowsShape [8,7,6,6,4,4,2,2]) (six 8 8 8 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,2]) sixNode50x87 sixAtom4_2x2_2_2 (by decide) sixMotion50x38
  exact E

private theorem sixMotion50x39 : ([8,7,6,6,4,4,2,2]++[3,1,1]).Perm [11,9,7,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,4,2,2]++[3,1,1]) [11,9,7,6,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x89 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 7 7 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x88 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x39
  exact E

private theorem sixPath50x24 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x40 : ([5,4,2]++[4,4,1]).Perm [5,4,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[4,4,1]) [5,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x90 : Both (rowsShape [5,4,4,4,2,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion50x40
  exact E

private theorem sixMotion50x41 : ([5,4,4,4,2,1]++[4,4]).Perm [8,7,6,6,1] ∨ ConjugateTable ([5,4,4,4,2,1]++[4,4]) [8,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x91 : Both (rowsShape [8,7,6,6,1]) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x90 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x41
  exact E

private theorem sixMotion50x42 : ([8,7,6,6,1]++[4,4,2]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,1]++[4,4,2]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x92 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 8 7 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x91 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x93 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 8 5 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x25 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 9 6 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x93 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x94 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 8 8 8 7 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x91 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x95 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 8 6 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x26 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 9 7 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x43 : ([5,3,2]++[2,1]).Perm [5,4,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,1]) [5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x96 : Both (rowsShape [5,4,2,1,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x43
  exact E

private theorem sixMotion50x44 : ([5,4,2,1,1]++[4,4,2]).Perm [8,6,4,4,1] ∨ ConjugateTable ([5,4,2,1,1]++[4,4,2]) [8,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x97 : Both (rowsShape [8,6,4,4,1]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[8,6,4,4,1]) sixNode50x96 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x44
  exact E

private theorem sixNode50x98 : Both (rowsShape [8,7,6,6,2,2,1,1]) (six 7 7 7 6 5 1) := by
  have E := six_join (w:=[8,7,6,6,2,2,1,1]) sixNode50x97 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x27
  exact E

private theorem sixNode50x99 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 8 7 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x98 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x28
  exact E

private theorem sixPath50x27 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 9 8 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x45 : ([5,4,2]++[2,1]).Perm [5,4,2,2,1] ∨ ConjugateTable ([5,4,2]++[2,1]) [5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x100 : Both (rowsShape [5,4,2,2,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,2,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x45
  exact E

private theorem sixMotion50x46 : ([5,4,2,2,1]++[5,4,1]).Perm [8,6,4,4,2] ∨ ConjugateTable ([5,4,2,2,1]++[5,4,1]) [8,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x101 : Both (rowsShape [8,6,4,4,2]) (six 5 5 5 4 4 1) := by
  have E := six_join (w:=[8,6,4,4,2]) sixNode50x100 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x46
  exact E

private theorem sixMotion50x47 : ([8,6,4,4,2]++[5,4,1]).Perm [8,7,6,6,3,2,1,1] ∨ ConjugateTable ([8,6,4,4,2]++[5,4,1]) [8,7,6,6,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x102 : Both (rowsShape [8,7,6,6,3,2,1,1]) (six 7 7 7 6 6 1) := by
  have E := six_join (w:=[8,7,6,6,3,2,1,1]) sixNode50x101 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x47
  exact E

private theorem sixMotion50x48 : ([8,7,6,6,3,2,1,1]++[4,4,2]).Perm [11,9,7,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,3,2,1,1]++[4,4,2]) [11,9,7,6,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x103 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 8 8 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x102 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x48
  exact E

private theorem sixPath50x28 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 9 9 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x49 : ([5,3,2]++[2,2]).Perm [5,5,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,2]) [5,5,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x104 : Both (rowsShape [5,5,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion50x49
  exact E

private theorem sixMotion50x50 : ([5,5,2,1,1]++[4,4,2]).Perm [8,6,4,4,2] ∨ ConjugateTable ([5,5,2,1,1]++[4,4,2]) [8,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x105 : Both (rowsShape [8,6,4,4,2]) (six 5 5 5 5 2 2) := by
  have E := six_join (w:=[8,6,4,4,2]) sixNode50x104 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x50
  exact E

private theorem sixNode50x106 : Both (rowsShape [8,7,6,6,3,2,1,1]) (six 7 7 7 7 3 3) := by
  have E := six_join (w:=[8,7,6,6,3,2,1,1]) sixNode50x105 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion50x47
  exact E

private theorem sixNode50x107 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 9 4 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x106 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x48
  exact E

private theorem sixPath50x29 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 10 5 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x108 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 9 5 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x106 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x48
  exact E

private theorem sixPath50x30 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 10 6 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x109 : Both (rowsShape [8,7,6,6,3,2,1,1]) (six 7 7 7 7 4 2) := by
  have E := six_join (w:=[8,7,6,6,3,2,1,1]) sixNode50x105 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x47
  exact E

private theorem sixNode50x110 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 9 6 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x109 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x48
  exact E

private theorem sixPath50x31 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 10 7 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x111 : Both (rowsShape [8,6,4,4,2]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[8,6,4,4,2]) sixNode50x104 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x50
  exact E

private theorem sixNode50x112 : Both (rowsShape [8,7,6,6,3,2,1,1]) (six 7 7 7 7 5 1) := by
  have E := six_join (w:=[8,7,6,6,3,2,1,1]) sixNode50x111 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x47
  exact E

private theorem sixNode50x113 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 9 9 9 9 7 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x112 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x48
  exact E

private theorem sixPath50x32 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 10 8 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x113 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x51 : ([3,3,2,1,1]++[4,3,3]).Perm [4,3,3,3,3,2,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[4,3,3]) [4,3,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x114 : Both (rowsShape [4,3,3,3,3,2,1,1]) (six 4 4 4 4 3 1) := by
  have E := six_join (w:=[4,3,3,3,3,2,1,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion50x51
  exact E

private theorem sixMotion50x52 : ([4,3,3,3,3,2,1,1]++[4,4,2]).Perm [11,9,7,3] ∨ ConjugateTable ([4,3,3,3,3,2,1,1]++[4,4,2]) [11,9,7,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x115 : Both (rowsShape [11,9,7,3]) (six 6 6 6 6 5 1) := by
  have E := six_join (w:=[11,9,7,3]) sixNode50x114 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x52
  exact E

private theorem sixMotion50x53 : ([11,9,7,3]++[6,2,1,1]).Perm [11,9,7,6,3,2,1,1] ∨ ConjugateTable ([11,9,7,3]++[6,2,1,1]) [11,9,7,6,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x116 : Both (rowsShape [11,9,7,6,3,2,1,1]) (six 8 8 8 8 7 1) := by
  have E := six_join (w:=[11,9,7,6,3,2,1,1]) sixNode50x115 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion50x53
  exact E

private theorem sixMotion50x54 : ([11,9,7,6,3,2,1,1]++[4,4,2]).Perm (finiteSourceRows 40) ∨ ConjugateTable ([11,9,7,6,3,2,1,1]++[4,4,2]) (finiteSourceRows 40) :=
  by decide +kernel

private theorem sixPath50x33 : Both (rowsShape (finiteSourceRows 40)) (six 10 10 10 10 9 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x116 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x54
  exact E

private theorem sixMotion50x55 : ([4,4,3,1]++[2]).Perm [4,4,3,2,1] ∨ ConjugateTable ([4,4,3,1]++[2]) [4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x117 : Both (rowsShape [4,4,3,2,1]) (six 5 2 2 2 2 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_3_1x3_2_2_2_2_1 sixAtom2x2 (by decide) sixMotion50x55
  exact E

private theorem sixNode50x118 : Both (rowsShape [8,7,6,4,1]) (six 7 4 4 4 4 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x117 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion50x14
  exact E

private theorem sixNode50x119 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 6 6 6 6 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x118 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x120 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 7 7 7 7 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x119 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x34 : Both (rowsShape (finiteSourceRows 40)) (six 11 8 8 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x56 : ([4,4,4]++[2]).Perm [4,4,4,2] ∨ ConjugateTable ([4,4,4]++[2]) [4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x121 : Both (rowsShape [4,4,4,2]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom2x2 (by decide) sixMotion50x56
  exact E

private theorem sixMotion50x57 : ([4,4,4,2]++[5,3,3,1]).Perm [8,7,6,4,1] ∨ ConjugateTable ([4,4,4,2]++[5,3,3,1]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x122 : Both (rowsShape [8,7,6,4,1]) (six 7 5 4 4 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x121 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x57
  exact E

private theorem sixNode50x123 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 6 6 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x122 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x124 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 7 7 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x35 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x124 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x125 : Both (rowsShape [5,4,3,2,1]) (six 5 3 2 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom2_1x2_1 (by decide) sixMotion50x15
  exact E

private theorem sixNode50x126 : Both (rowsShape [8,7,6,4,1]) (six 7 5 4 4 4 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x125 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x16
  exact E

private theorem sixNode50x127 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 6 6 6 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x126 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x128 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 7 7 7 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x36 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x128 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x129 : Both (rowsShape [4,4,3,2,1]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_3x4_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x13
  exact E

private theorem sixNode50x130 : Both (rowsShape [8,7,6,4,1]) (six 7 5 5 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x129 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion50x14
  exact E

private theorem sixNode50x131 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 7 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x130 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x132 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 8 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x37 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 9 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x132 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x58 : ([4,4,3]++[3,1]).Perm [4,4,3,3,1] ∨ ConjugateTable ([4,4,3]++[3,1]) [4,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x133 : Both (rowsShape [4,4,3,3,1]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[4,4,3,3,1]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion50x58
  exact E

private theorem sixMotion50x59 : ([4,4,3,3,1]++[5,4,2]).Perm [8,7,6,4,1] ∨ ConjugateTable ([4,4,3,3,1]++[5,4,2]) [8,7,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x134 : Both (rowsShape [8,7,6,4,1]) (six 7 5 5 4 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x133 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x59
  exact E

private theorem sixNode50x135 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 7 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x134 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x136 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 8 7 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x38 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 9 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x60 : ([8,7,6,6,4,2]++[4,1]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,2]++[4,1]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x137 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 7 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x87 sixAtom4_1x3_1_1 (by decide) sixMotion50x60
  exact E

private theorem sixNode50x138 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 8 7 7 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x137 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x39 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 9 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x138 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x139 : Both (rowsShape [5,4,4,4,3]) (six 6 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x4_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x140 : Both (rowsShape [8,7,6,4,1]) (six 7 5 5 5 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x141 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 7 7 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x140 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x142 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 8 8 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x141 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x40 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 9 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x142 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x61 : ([5,4,2]++[3,2]).Perm [5,5,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,2]) [5,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x143 : Both (rowsShape [5,5,3,2,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[5,5,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion50x61
  exact E

private theorem sixMotion50x62 : ([5,5,3,2,1]++[4,4,3]).Perm [8,7,6,4,2] ∨ ConjugateTable ([5,5,3,2,1]++[4,4,3]) [8,7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x144 : Both (rowsShape [8,7,6,4,2]) (six 6 5 5 5 4 2) := by
  have E := six_join (w:=[8,7,6,4,2]) sixNode50x143 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x62
  exact E

private theorem sixMotion50x63 : ([8,7,6,4,2]++[6,4,1]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,4,2]++[6,4,1]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x145 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 7 7 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x144 sixAtom6_4_1x3_2_2_2_1_1 (by decide) sixMotion50x63
  exact E

private theorem sixNode50x146 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 8 8 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x145 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x41 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 9 9 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x146 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x147 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 7 7 7 6 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x144 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion50x63
  exact E

private theorem sixNode50x148 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 8 8 7 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x147 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x42 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 9 9 8 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x64 : ([4,4,2,1]++[4,4,3]).Perm [4,4,4,4,3,2,1] ∨ ConjugateTable ([4,4,2,1]++[4,4,3]) [4,4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x149 : Both (rowsShape [4,4,4,4,3,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x3_2_2_2_2 (by decide) sixMotion50x64
  exact E

private theorem sixMotion50x65 : ([4,4,4,4,3,2,1]++[1]).Perm [4,4,4,4,3,2,1,1] ∨ ConjugateTable ([4,4,4,4,3,2,1]++[1]) [4,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x150 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 6 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode50x149 sixAtom1x1 (by decide) sixMotion50x65
  exact E

private theorem sixMotion50x66 : ([4,4,4,4,3,2,1,1]++[4,4,2]).Perm [11,9,7,6] ∨ ConjugateTable ([4,4,4,4,3,2,1,1]++[4,4,2]) [11,9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x151 : Both (rowsShape [11,9,7,6]) (six 8 6 6 6 6 1) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x150 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x66
  exact E

private theorem sixNode50x152 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 8 8 8 8 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x151 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x43 : Both (rowsShape (finiteSourceRows 40)) (six 11 9 9 9 9 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x152 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x153 : Both (rowsShape [4,4,3,2,1]) (six 5 4 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,1]) sixAtom4_4_3x4_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x13
  exact E

private theorem sixNode50x154 : Both (rowsShape [8,7,6,4,1]) (six 7 6 4 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x153 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion50x14
  exact E

private theorem sixNode50x155 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 6 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x154 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x156 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 7 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x44 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x157 : Both (rowsShape [5,4,4,4,3]) (six 6 5 3 3 2 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x158 : Both (rowsShape [8,7,6,4,1]) (six 7 6 4 4 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x157 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x159 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 6 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x158 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x160 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 7 7 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x159 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x45 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 8 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x160 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x161 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x87 sixAtom4_1x3_2 (by decide) sixMotion50x60
  exact E

private theorem sixNode50x162 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 7 7 7 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x46 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x163 : Both (rowsShape [4,4,4,2,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_4x4_3_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x23
  exact E

private theorem sixNode50x164 : Both (rowsShape [8,7,6,4,1]) (six 7 6 5 3 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x163 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion50x24
  exact E

private theorem sixNode50x165 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 7 5 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x164 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x166 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 6 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x47 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x166 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x167 : Both (rowsShape [5,4,4,4,3]) (six 6 5 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x4_3_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x168 : Both (rowsShape [8,7,6,4,1]) (six 7 6 5 4 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x167 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x169 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 7 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x168 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x170 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x169 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x48 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x171 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 7 6 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x144 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion50x63
  exact E

private theorem sixNode50x172 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 7 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x49 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x172 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x173 : Both (rowsShape [5,5,3,2,1]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[5,5,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_2x2_2_1 (by decide) sixMotion50x61
  exact E

private theorem sixNode50x174 : Both (rowsShape [8,7,6,4,2]) (six 6 6 5 4 4 2) := by
  have E := six_join (w:=[8,7,6,4,2]) sixNode50x173 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x62
  exact E

private theorem sixNode50x175 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 7 6 6 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x174 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion50x63
  exact E

private theorem sixNode50x176 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 7 7 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x175 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x50 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x176 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x177 : Both (rowsShape [5,4,4,4,2,1]) (six 5 4 3 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion50x40
  exact E

private theorem sixNode50x178 : Both (rowsShape [8,7,6,6,1]) (six 7 6 5 5 3 2) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x177 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x41
  exact E

private theorem sixNode50x179 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 7 7 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x178 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x180 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 8 5 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x179 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x51 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 9 6 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x180 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x181 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 7 7 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x178 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x182 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 8 6 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x181 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x52 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 9 7 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x182 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x67 : ([4,4,2,1,1]++[4,4,3]).Perm [4,4,4,4,3,2,1,1] ∨ ConjugateTable ([4,4,2,1,1]++[4,4,3]) [4,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x183 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 6 5 4 4 3 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode50x37 sixAtom4_4_3x3_3_2_2_1 (by decide) sixMotion50x67
  exact E

private theorem sixNode50x184 : Both (rowsShape [11,9,7,6]) (six 8 7 6 6 5 1) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x183 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x66
  exact E

private theorem sixNode50x185 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 8 7 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x184 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x53 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 9 8 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x185 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x186 : Both (rowsShape [5,4,2,2,1]) (six 4 3 2 2 2 1) := by
  have E := six_join (w:=[5,4,2,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom2_1x2_1 (by decide) sixMotion50x45
  exact E

private theorem sixNode50x187 : Both (rowsShape [8,6,4,4,2]) (six 6 5 4 4 4 1) := by
  have E := six_join (w:=[8,6,4,4,2]) sixNode50x186 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x46
  exact E

private theorem sixNode50x188 : Both (rowsShape [8,7,6,6,3,2,1,1]) (six 8 7 6 6 6 1) := by
  have E := six_join (w:=[8,7,6,6,3,2,1,1]) sixNode50x187 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x47
  exact E

private theorem sixNode50x189 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 8 8 8 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x188 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x48
  exact E

private theorem sixPath50x54 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 9 9 9 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x189 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x68 : ([5,4,1]++[5,5]).Perm [5,4,4,4,3] ∨ ConjugateTable ([5,4,1]++[5,5]) [5,4,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x190 : Both (rowsShape [5,4,4,4,3]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion50x68
  exact E

private theorem sixNode50x191 : Both (rowsShape [8,7,6,4,1]) (six 7 6 6 3 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x190 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x192 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 5 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x191 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x193 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 6 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x192 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x55 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x193 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x69 : ([5,4,1]++[4,4,3]).Perm [6,5,5,4,1] ∨ ConjugateTable ([5,4,1]++[4,4,3]) [6,5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x194 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x69
  exact E

private theorem sixMotion50x70 : ([6,5,5,4,1]++[5,4,2]).Perm [8,7,6,6,4,1] ∨ ConjugateTable ([6,5,5,4,1]++[5,4,2]) [8,7,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x195 : Both (rowsShape [8,7,6,6,4,1]) (six 7 6 6 5 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode50x194 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x70
  exact E

private theorem sixMotion50x71 : ([8,7,6,6,4,1]++[4,2]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,1]++[4,2]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x196 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 5 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x195 sixAtom4_2x2_2_2 (by decide) sixMotion50x71
  exact E

private theorem sixNode50x197 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 6 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x56 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x72 : ([4,4,2]++[4,4,1]).Perm [4,4,4,4,2,1] ∨ ConjugateTable ([4,4,2]++[4,4,1]) [4,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x198 : Both (rowsShape [4,4,4,4,2,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[4,4,4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion50x72
  exact E

private theorem sixMotion50x73 : ([4,4,4,4,2,1]++[4,4]).Perm [8,7,6,6] ∨ ConjugateTable ([4,4,4,4,2,1]++[4,4]) [8,7,6,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x199 : Both (rowsShape [8,7,6,6]) (six 7 6 6 4 2 2) := by
  have E := six_join (w:=[8,7,6,6]) sixNode50x198 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x73
  exact E

private theorem sixMotion50x74 : ([8,7,6,6]++[4,4,2,1]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6]++[4,4,2,1]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x200 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 6 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x199 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x74
  exact E

private theorem sixNode50x201 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 7 5 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x57 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x75 : ([4,4,3]++[5,4,1]).Perm [6,5,5,4,1] ∨ ConjugateTable ([4,4,3]++[5,4,1]) [6,5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x202 : Both (rowsShape [6,5,5,4,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x75
  exact E

private theorem sixNode50x203 : Both (rowsShape [8,7,6,6,4,1]) (six 7 6 6 6 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode50x202 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x70
  exact E

private theorem sixNode50x204 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 6 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x203 sixAtom4_2x2_2_2 (by decide) sixMotion50x71
  exact E

private theorem sixNode50x205 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 7 6 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x204 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x58 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x76 : ([5,4,2]++[5,4,1]).Perm [6,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [6,5,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x206 : Both (rowsShape [6,5,4,4,2]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x76
  exact E

private theorem sixMotion50x77 : ([6,5,4,4,2]++[5,5,1]).Perm [8,7,6,6,4,1] ∨ ConjugateTable ([6,5,4,4,2]++[5,5,1]) [8,7,6,6,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x207 : Both (rowsShape [8,7,6,6,4,1]) (six 7 6 6 6 6 1) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode50x206 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion50x77
  exact E

private theorem sixNode50x208 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 6 6 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x207 sixAtom4_2x2_2_2 (by decide) sixMotion50x71
  exact E

private theorem sixNode50x209 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 7 7 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x208 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x59 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x78 : ([4,4,2]++[4,4]).Perm [4,4,4,4,2] ∨ ConjugateTable ([4,4,2]++[4,4]) [4,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x210 : Both (rowsShape [4,4,4,4,2]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,4,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x78
  exact E

private theorem sixMotion50x79 : ([4,4,4,4,2]++[5,4,1]).Perm [8,7,6,6,1] ∨ ConjugateTable ([4,4,4,4,2]++[5,4,1]) [8,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x211 : Both (rowsShape [8,7,6,6,1]) (six 7 6 6 5 2 2) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x210 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion50x79
  exact E

private theorem sixNode50x212 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 7 3 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x211 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x213 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 8 4 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x60 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 9 5 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x213 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x214 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 7 4 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x211 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x215 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 8 5 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x214 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x61 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 9 6 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x215 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x216 : Both (rowsShape [8,7,6,6,1]) (six 7 6 6 5 3 1) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x210 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x79
  exact E

private theorem sixNode50x217 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 8 8 7 5 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x216 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x218 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 8 6 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x217 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x62 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 9 7 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x218 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x80 : ([5,3,2]++[3,1]).Perm [5,4,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,1]) [5,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x219 : Both (rowsShape [5,4,3,1,1]) (six 4 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion50x80
  exact E

private theorem sixMotion50x81 : ([5,4,3,1,1]++[4,4,2]).Perm [5,4,4,4,3,2,1,1] ∨ ConjugateTable ([5,4,3,1,1]++[4,4,2]) [5,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x220 : Both (rowsShape [5,4,4,4,3,2,1,1]) (six 6 5 5 4 3 1) := by
  have E := six_join (w:=[5,4,4,4,3,2,1,1]) sixNode50x219 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x81
  exact E

private theorem sixMotion50x82 : ([5,4,4,4,3,2,1,1]++[4,4,2]).Perm [11,9,7,6,1] ∨ ConjugateTable ([5,4,4,4,3,2,1,1]++[4,4,2]) [11,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x221 : Both (rowsShape [11,9,7,6,1]) (six 8 7 7 6 5 1) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x220 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x82
  exact E

private theorem sixMotion50x83 : ([11,9,7,6,1]++[4,4,2]).Perm [11,9,7,6,4,4,2,1] ∨ ConjugateTable ([11,9,7,6,1]++[4,4,2]) [11,9,7,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x222 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 8 7 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x221 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x63 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 9 8 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x222 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x84 : ([4,3,3]++[4,3,3]).Perm [4,4,3,3,3,3] ∨ ConjugateTable ([4,3,3]++[4,3,3]) [4,4,3,3,3,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x223 : Both (rowsShape [4,4,3,3,3,3]) (six 5 4 4 3 3 1) := by
  have E := six_join (w:=[4,4,3,3,3,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion50x84
  exact E

private theorem sixMotion50x85 : ([4,4,3,3,3,3]++[4,2,2,1,1]).Perm [11,9,7,3] ∨ ConjugateTable ([4,4,3,3,3,3]++[4,2,2,1,1]) [11,9,7,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x224 : Both (rowsShape [11,9,7,3]) (six 7 6 6 5 5 1) := by
  have E := six_join (w:=[11,9,7,3]) sixNode50x223 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion50x85
  exact E

private theorem sixNode50x225 : Both (rowsShape [11,9,7,6,3,2,1,1]) (six 9 8 8 7 7 1) := by
  have E := six_join (w:=[11,9,7,6,3,2,1,1]) sixNode50x224 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion50x53
  exact E

private theorem sixPath50x64 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 9 9 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x225 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x54
  exact E

private theorem sixMotion50x86 : ([5,3,2]++[4,1,1]).Perm [5,4,3,2,1,1] ∨ ConjugateTable ([5,3,2]++[4,1,1]) [5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x226 : Both (rowsShape [5,4,3,2,1,1]) (six 4 3 3 3 2 1) := by
  have E := six_join (w:=[5,4,3,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion50x86
  exact E

private theorem sixMotion50x87 : ([5,4,3,2,1,1]++[4,4]).Perm [5,4,4,4,3,2,1,1] ∨ ConjugateTable ([5,4,3,2,1,1]++[4,4]) [5,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x227 : Both (rowsShape [5,4,4,4,3,2,1,1]) (six 6 5 5 5 2 1) := by
  have E := six_join (w:=[5,4,4,4,3,2,1,1]) sixNode50x226 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x87
  exact E

private theorem sixNode50x228 : Both (rowsShape [11,9,7,6,1]) (six 8 7 7 7 3 2) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x227 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x82
  exact E

private theorem sixNode50x229 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 9 4 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x228 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x65 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 10 5 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x229 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x230 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 9 5 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x228 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x66 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 10 6 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x230 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x231 : Both (rowsShape [11,9,7,6,1]) (six 8 7 7 7 4 1) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x227 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x82
  exact E

private theorem sixNode50x232 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 9 9 9 6 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x231 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x67 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 10 7 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x232 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x88 : ([5,3,2]++[3,2]).Perm [5,5,3,1,1] ∨ ConjugateTable ([5,3,2]++[3,2]) [5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x233 : Both (rowsShape [5,5,3,1,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[5,5,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion50x88
  exact E

private theorem sixMotion50x89 : ([5,5,3,1,1]++[5,3,2]).Perm [5,5,5,3,3,2,1,1] ∨ ConjugateTable ([5,5,3,1,1]++[5,3,2]) [5,5,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x234 : Both (rowsShape [5,5,5,3,3,2,1,1]) (six 6 5 5 5 3 1) := by
  have E := six_join (w:=[5,5,5,3,3,2,1,1]) sixNode50x233 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion50x89
  exact E

private theorem sixMotion50x90 : ([5,5,5,3,3,2,1,1]++[5,3,2]).Perm [11,9,7,4,4] ∨ ConjugateTable ([5,5,5,3,3,2,1,1]++[5,3,2]) [11,9,7,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x235 : Both (rowsShape [11,9,7,4,4]) (six 8 7 7 7 5 1) := by
  have E := six_join (w:=[11,9,7,4,4]) sixNode50x234 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion50x90
  exact E

private theorem sixMotion50x91 : ([11,9,7,4,4]++[6,2,2]).Perm [11,9,7,6,4,4,2,2] ∨ ConjugateTable ([11,9,7,4,4]++[6,2,2]) [11,9,7,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x236 : Both (rowsShape [11,9,7,6,4,4,2,2]) (six 10 9 9 9 7 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,2]) sixNode50x235 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion50x91
  exact E

private theorem sixMotion50x92 : ([11,9,7,6,4,4,2,2]++[3,1,1]).Perm (finiteSourceRows 40) ∨ ConjugateTable ([11,9,7,6,4,4,2,2]++[3,1,1]) (finiteSourceRows 40) :=
  by decide +kernel

private theorem sixPath50x68 : Both (rowsShape (finiteSourceRows 40)) (six 11 10 10 10 8 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x236 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x92
  exact E

private theorem sixNode50x237 : Both (rowsShape [5,3,3,2,1]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[5,3,3,2,1]) sixAtom5_3_2x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion50x21
  exact E

private theorem sixNode50x238 : Both (rowsShape [8,7,6,4,1]) (six 7 7 3 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x237 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion50x10
  exact E

private theorem sixNode50x239 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 5 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x238 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x240 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x239 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x69 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x240 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x241 : Both (rowsShape [4,4,4,2,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x23
  exact E

private theorem sixNode50x242 : Both (rowsShape [8,7,6,4,1]) (six 7 7 4 3 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x241 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion50x24
  exact E

private theorem sixNode50x243 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 6 5 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x242 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x244 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 7 6 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x243 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x70 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 8 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x244 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x245 : Both (rowsShape [5,4,4,4,3]) (six 6 6 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x4_4_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x246 : Both (rowsShape [8,7,6,4,1]) (six 7 7 4 4 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x245 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x247 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 6 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x246 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x248 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 7 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x247 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x71 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x248 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x93 : ([3,3,2]++[3,1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x249 : Both (rowsShape [3,3,3,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion50x93
  exact E

private theorem sixMotion50x94 : ([3,3,3,2,1]++[4,3,3]).Perm [8,7,6,1] ∨ ConjugateTable ([3,3,3,2,1]++[4,3,3]) [8,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x250 : Both (rowsShape [8,7,6,1]) (six 6 6 3 3 2 2) := by
  have E := six_join (w:=[8,7,6,1]) sixNode50x249 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion50x94
  exact E

private theorem sixMotion50x95 : ([8,7,6,1]++[6,2,2,1]).Perm [8,7,6,6,2,2,1,1] ∨ ConjugateTable ([8,7,6,1]++[6,2,2,1]) [8,7,6,6,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x251 : Both (rowsShape [8,7,6,6,2,2,1,1]) (six 8 8 5 5 4 3) := by
  have E := six_join (w:=[8,7,6,6,2,2,1,1]) sixNode50x250 ⟨true,sixAtom6_2_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x95
  exact E

private theorem sixNode50x252 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 7 7 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x251 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x28
  exact E

private theorem sixPath50x72 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 8 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x252 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x253 : Both (rowsShape [4,4,4,4,2,2,1,1]) (six 6 6 3 3 3 1) := by
  have E := six_join (w:=[4,4,4,4,2,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_2_1x4_4_1_1_1 (by decide) sixMotion50x6
  exact E

private theorem sixNode50x254 : Both (rowsShape [11,9,7,6]) (six 8 8 5 5 5 2) := by
  have E := six_join (w:=[11,9,7,6]) sixNode50x253 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x7
  exact E

private theorem sixNode50x255 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 7 7 7 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x254 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x8
  exact E

private theorem sixPath50x73 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 8 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x255 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x96 : ([4,4,3]++[5,4]).Perm [5,4,4,4,3] ∨ ConjugateTable ([4,4,3]++[5,4]) [5,4,4,4,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x256 : Both (rowsShape [5,4,4,4,3]) (six 6 6 4 2 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom5_4x3_3_2_1 (by decide) sixMotion50x96
  exact E

private theorem sixNode50x257 : Both (rowsShape [8,7,6,4,1]) (six 7 7 5 3 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x256 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x258 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 7 5 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x257 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x259 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 6 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x258 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x74 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 7 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x259 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x260 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 7 5 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x174 ⟨true,sixAtom6_4_1x3_3_2_1_1_1 true⟩ (by decide) sixMotion50x63
  exact E

private theorem sixNode50x261 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 6 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x260 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x75 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 7 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x261 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x97 : ([5,4,2]++[4,4]).Perm [5,4,4,4,2] ∨ ConjugateTable ([5,4,2]++[4,4]) [5,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x262 : Both (rowsShape [5,4,4,4,2]) (six 5 5 3 3 2 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion50x97
  exact E

private theorem sixMotion50x98 : ([5,4,4,4,2]++[4,4,1]).Perm [8,7,6,6,1] ∨ ConjugateTable ([5,4,4,4,2]++[4,4,1]) [8,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x263 : Both (rowsShape [8,7,6,6,1]) (six 7 7 5 4 3 2) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x262 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion50x98
  exact E

private theorem sixNode50x264 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 7 6 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x263 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x265 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 7 5 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x264 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x76 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 8 6 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x265 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x266 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 7 6 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x263 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x267 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 7 6 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x266 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x77 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 8 7 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x267 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x99 : ([4,3,3]++[2,1]).Perm [4,3,3,2,1] ∨ ConjugateTable ([4,3,3]++[2,1]) [4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x268 : Both (rowsShape [4,3,3,2,1]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,2,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x99
  exact E

private theorem sixMotion50x100 : ([4,3,3,2,1]++[4,3,3]).Perm [8,7,6,2] ∨ ConjugateTable ([4,3,3,2,1]++[4,3,3]) [8,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x269 : Both (rowsShape [8,7,6,2]) (six 6 6 4 3 3 1) := by
  have E := six_join (w:=[8,7,6,2]) sixNode50x268 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion50x100
  exact E

private theorem sixMotion50x101 : ([8,7,6,2]++[6,2,1,1]).Perm [8,7,6,6,2,2,1,1] ∨ ConjugateTable ([8,7,6,2]++[6,2,1,1]) [8,7,6,6,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x270 : Both (rowsShape [8,7,6,6,2,2,1,1]) (six 8 8 6 5 5 1) := by
  have E := six_join (w:=[8,7,6,6,2,2,1,1]) sixNode50x269 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion50x101
  exact E

private theorem sixNode50x271 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 7 7 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x270 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x28
  exact E

private theorem sixPath50x78 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 8 8 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x271 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x102 : ([4,3,1]++[4,4]).Perm [5,4,4,3] ∨ ConjugateTable ([4,3,1]++[4,4]) [5,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x272 : Both (rowsShape [5,4,4,3]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x102
  exact E

private theorem sixMotion50x103 : ([5,4,4,3]++[4,2,2]).Perm [5,4,4,4,3,2,2] ∨ ConjugateTable ([5,4,4,3]++[4,2,2]) [5,4,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x273 : Both (rowsShape [5,4,4,4,3,2,2]) (six 6 6 4 4 2 2) := by
  have E := six_join (w:=[5,4,4,4,3,2,2]) sixNode50x272 ⟨true,sixAtom4_2_2x2_2_1_1_1_1 true⟩ (by decide) sixMotion50x103
  exact E

private theorem sixMotion50x104 : ([5,4,4,4,3,2,2]++[4,4,1,1]).Perm [11,9,7,6,1] ∨ ConjugateTable ([5,4,4,4,3,2,2]++[4,4,1,1]) [11,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x274 : Both (rowsShape [11,9,7,6,1]) (six 8 8 6 6 3 3) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x273 sixAtom4_4_1_1x2_2_2_2_1_1 (by decide) sixMotion50x104
  exact E

private theorem sixNode50x275 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 8 4 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x274 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x79 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 9 5 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x275 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x276 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 8 5 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x274 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x80 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 9 6 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x276 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x277 : Both (rowsShape [11,9,7,6,1]) (six 8 8 6 6 4 2) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x273 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion50x104
  exact E

private theorem sixNode50x278 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 8 6 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x277 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x81 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 9 7 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x278 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x279 : Both (rowsShape [5,4,3,1,1]) (six 4 4 2 2 1 1) := by
  have E := six_join (w:=[5,4,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_1x2_2 (by decide) sixMotion50x80
  exact E

private theorem sixNode50x280 : Both (rowsShape [5,4,4,4,3,2,1,1]) (six 6 6 4 4 3 1) := by
  have E := six_join (w:=[5,4,4,4,3,2,1,1]) sixNode50x279 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x81
  exact E

private theorem sixNode50x281 : Both (rowsShape [11,9,7,6,1]) (six 8 8 6 6 5 1) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x280 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x82
  exact E

private theorem sixNode50x282 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 8 8 7 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x281 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x82 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 9 8 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x282 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x283 : Both (rowsShape [4,4,3,3,3,3]) (six 5 5 3 3 3 1) := by
  have E := six_join (w:=[4,4,3,3,3,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion50x84
  exact E

private theorem sixNode50x284 : Both (rowsShape [11,9,7,3]) (six 7 7 5 5 5 1) := by
  have E := six_join (w:=[11,9,7,3]) sixNode50x283 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion50x85
  exact E

private theorem sixNode50x285 : Both (rowsShape [11,9,7,6,3,2,1,1]) (six 9 9 7 7 7 1) := by
  have E := six_join (w:=[11,9,7,6,3,2,1,1]) sixNode50x284 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion50x53
  exact E

private theorem sixPath50x83 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 9 9 9 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x285 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x54
  exact E

private theorem sixNode50x286 : Both (rowsShape [5,4,4,4,3]) (six 6 6 5 1 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom5_4x3_3_3 (by decide) sixMotion50x96
  exact E

private theorem sixNode50x287 : Both (rowsShape [8,7,6,4,1]) (six 7 7 6 2 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x286 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x288 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 4 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x287 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x289 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 5 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x288 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x84 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x289 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x105 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x290 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x105
  exact E

private theorem sixMotion50x106 : ([6,5,3]++[4,4,3]).Perm [6,6,6,4,2,1] ∨ ConjugateTable ([6,5,3]++[4,4,3]) [6,6,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x291 : Both (rowsShape [6,6,6,4,2,1]) (six 5 5 4 4 4 3) := by
  have E := six_join (w:=[6,6,6,4,2,1]) sixNode50x290 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion50x106
  exact E

private theorem sixMotion50x107 : ([6,6,6,4,2,1]++[6,4]).Perm [8,7,6,6,4,4] ∨ ConjugateTable ([6,6,6,4,2,1]++[6,4]) [8,7,6,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x292 : Both (rowsShape [8,7,6,6,4,4]) (six 8 8 7 5 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4]) sixNode50x291 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x107
  exact E

private theorem sixMotion50x108 : ([8,7,6,6,4,4]++[2,1]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,4]++[2,1]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x293 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 5 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x292 sixAtom2_1x1_1_1 (by decide) sixMotion50x108
  exact E

private theorem sixNode50x294 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 6 5 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x293 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x85 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x294 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x295 : Both (rowsShape [6,5,5,4,1]) (six 5 5 4 3 3 1) := by
  have E := six_join (w:=[6,5,5,4,1]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x75
  exact E

private theorem sixNode50x296 : Both (rowsShape [8,7,6,6,4,1]) (six 7 7 6 5 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,1]) sixNode50x295 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion50x70
  exact E

private theorem sixNode50x297 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 5 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x296 sixAtom4_2x2_2_2 (by decide) sixMotion50x71
  exact E

private theorem sixNode50x298 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 6 6 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x297 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x86 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x298 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x109 : ([3,3,2]++[2,1]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2]++[2,1]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x299 : Both (rowsShape [5,4,2]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x109
  exact E

private theorem sixNode50x300 : Both (rowsShape [5,4,4,4,2,1]) (six 5 5 4 2 2 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixNode50x299 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion50x40
  exact E

private theorem sixNode50x301 : Both (rowsShape [8,7,6,6,1]) (six 7 7 6 4 2 2) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x300 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x41
  exact E

private theorem sixNode50x302 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 6 3 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x301 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x303 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 7 4 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x87 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 8 5 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x303 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x304 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 6 4 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x301 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x305 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 7 5 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x304 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x88 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 8 6 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x305 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x110 : ([4,3,1]++[5,4,1]).Perm [6,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[5,4,1]) [6,4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x306 : Both (rowsShape [6,4,4,3,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[6,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x110
  exact E

private theorem sixMotion50x111 : ([6,4,4,3,1]++[5,3,2]).Perm [8,7,6,4,2,1] ∨ ConjugateTable ([6,4,4,3,1]++[5,3,2]) [8,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x307 : Both (rowsShape [8,7,6,4,2,1]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[8,7,6,4,2,1]) sixNode50x306 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion50x111
  exact E

private theorem sixNode50x308 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 6 5 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x307 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x35
  exact E

private theorem sixNode50x309 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 7 6 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x308 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x89 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 8 7 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x309 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x112 : ([4,3,1]++[4,2]).Perm [5,4,3,2] ∨ ConjugateTable ([4,3,1]++[4,2]) [5,4,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x310 : Both (rowsShape [5,4,3,2]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,4,3,2]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion50x112
  exact E

private theorem sixMotion50x113 : ([5,4,3,2]++[4,4,2]).Perm [5,4,4,4,3,2,2] ∨ ConjugateTable ([5,4,3,2]++[4,4,2]) [5,4,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x311 : Both (rowsShape [5,4,4,4,3,2,2]) (six 6 6 5 3 3 1) := by
  have E := six_join (w:=[5,4,4,4,3,2,2]) sixNode50x310 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x113
  exact E

private theorem sixNode50x312 : Both (rowsShape [11,9,7,6,1]) (six 8 8 7 5 5 1) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x311 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion50x104
  exact E

private theorem sixNode50x313 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 7 7 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x312 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x90 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 8 8 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x313 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x314 : Both (rowsShape [5,4,4,4,2]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixNode50x299 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x97
  exact E

private theorem sixNode50x315 : Both (rowsShape [8,7,6,6,1]) (six 7 7 6 5 2 1) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x314 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion50x98
  exact E

private theorem sixNode50x316 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 7 3 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x315 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x317 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 8 4 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x316 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x91 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 9 5 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x317 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x318 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 7 4 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x315 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x319 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 8 5 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x318 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x92 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 9 6 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x319 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x114 : ([5,4,4,4,2]++[5,4,1]).Perm [8,7,6,6,2] ∨ ConjugateTable ([5,4,4,4,2]++[5,4,1]) [8,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x320 : Both (rowsShape [8,7,6,6,2]) (six 7 7 6 5 3 1) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode50x314 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x114
  exact E

private theorem sixMotion50x115 : ([8,7,6,6,2]++[4,4,2]).Perm [8,7,6,6,4,4,2,2] ∨ ConjugateTable ([8,7,6,6,2]++[4,4,2]) [8,7,6,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x321 : Both (rowsShape [8,7,6,6,4,4,2,2]) (six 9 9 8 7 5 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,2]) sixNode50x320 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x115
  exact E

private theorem sixNode50x322 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 8 6 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x321 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x39
  exact E

private theorem sixPath50x93 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 9 7 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x322 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x323 : Both (rowsShape [5,5,3,1,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[5,5,3,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion50x88
  exact E

private theorem sixNode50x324 : Both (rowsShape [5,5,5,3,3,2,1,1]) (six 6 6 5 4 3 1) := by
  have E := six_join (w:=[5,5,5,3,3,2,1,1]) sixNode50x323 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion50x89
  exact E

private theorem sixNode50x325 : Both (rowsShape [11,9,7,4,4]) (six 8 8 7 6 5 1) := by
  have E := six_join (w:=[11,9,7,4,4]) sixNode50x324 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion50x90
  exact E

private theorem sixNode50x326 : Both (rowsShape [11,9,7,6,4,4,2,2]) (six 10 10 9 8 7 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,2]) sixNode50x325 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion50x91
  exact E

private theorem sixPath50x94 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 9 8 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x326 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x92
  exact E

private theorem sixMotion50x116 : ([5,4,2,1]++[4,4]).Perm [5,4,4,4,2,1] ∨ ConjugateTable ([5,4,2,1]++[4,4]) [5,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x327 : Both (rowsShape [5,4,4,4,2,1]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixNode50x64 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x116
  exact E

private theorem sixNode50x328 : Both (rowsShape [8,7,6,6,1]) (six 7 7 6 6 1 1) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x327 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x41
  exact E

private theorem sixNode50x329 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 8 2 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x328 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x330 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 9 3 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x329 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x95 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 10 4 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x330 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x331 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 8 8 3 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x328 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x332 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 9 4 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x331 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x96 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 10 5 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x332 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x117 : ([3,3,2]++[2,2]).Perm [5,5,2] ∨ ConjugateTable ([3,3,2]++[2,2]) [5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x333 : Both (rowsShape [5,5,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,5,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion50x117
  exact E

private theorem sixMotion50x118 : ([5,5,2]++[4,4]).Perm [5,5,4,4,2] ∨ ConjugateTable ([5,5,2]++[4,4]) [5,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x334 : Both (rowsShape [5,5,4,4,2]) (six 5 5 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,4,2]) sixNode50x333 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x118
  exact E

private theorem sixMotion50x119 : ([5,5,4,4,2]++[4,4,1]).Perm [8,7,6,6,2] ∨ ConjugateTable ([5,5,4,4,2]++[4,4,1]) [8,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x335 : Both (rowsShape [8,7,6,6,2]) (six 7 7 6 6 2 1) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode50x334 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion50x119
  exact E

private theorem sixNode50x336 : Both (rowsShape [8,7,6,6,4,4,2,2]) (six 9 9 8 8 4 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,2]) sixNode50x335 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x115
  exact E

private theorem sixNode50x337 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 9 9 5 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x336 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x39
  exact E

private theorem sixPath50x97 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 10 6 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x337 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x120 : ([5,5,4,4,2]++[4,4,2]).Perm [8,8,6,6,2] ∨ ConjugateTable ([5,5,4,4,2]++[4,4,2]) [8,8,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x338 : Both (rowsShape [8,8,6,6,2]) (six 7 7 6 6 3 1) := by
  have E := six_join (w:=[8,8,6,6,2]) sixNode50x334 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x120
  exact E

private theorem sixMotion50x121 : ([8,8,6,6,2]++[4,4,2]).Perm [8,8,6,6,4,4,2,2] ∨ ConjugateTable ([8,8,6,6,2]++[4,4,2]) [8,8,6,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x339 : Both (rowsShape [8,8,6,6,4,4,2,2]) (six 9 9 8 8 5 1) := by
  have E := six_join (w:=[8,8,6,6,4,4,2,2]) sixNode50x338 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x121
  exact E

private theorem sixMotion50x122 : ([8,8,6,6,4,4,2,2]++[3,1,1]).Perm [11,9,7,6,4,4,2,2] ∨ ConjugateTable ([8,8,6,6,4,4,2,2]++[3,1,1]) [11,9,7,6,4,4,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x340 : Both (rowsShape [11,9,7,6,4,4,2,2]) (six 10 10 9 9 6 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,2]) sixNode50x339 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x122
  exact E

private theorem sixPath50x98 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 10 10 7 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x340 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x92
  exact E

private theorem sixMotion50x123 : ([5,4,2]++[5,4]).Perm [5,5,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4]) [5,5,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x341 : Both (rowsShape [5,5,4,4,2]) (six 5 5 5 2 2 1) := by
  have E := six_join (w:=[5,5,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4x3_3_3 (by decide) sixMotion50x123
  exact E

private theorem sixNode50x342 : Both (rowsShape [8,7,6,6,2]) (six 7 7 7 3 3 2) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode50x341 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion50x119
  exact E

private theorem sixMotion50x124 : ([8,7,6,6,2]++[4,4,1]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,2]++[4,4,1]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x343 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 4 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x342 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion50x124
  exact E

private theorem sixNode50x344 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 5 5 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x343 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x99 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x344 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x125 : ([4,3,2]++[5,3,1]).Perm [6,5,4,2,1] ∨ ConjugateTable ([4,3,2]++[5,3,1]) [6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x345 : Both (rowsShape [6,5,4,2,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion50x125
  exact E

private theorem sixMotion50x126 : ([6,5,4,2,1]++[4,3,3]).Perm [8,7,6,4,2,1] ∨ ConjugateTable ([6,5,4,2,1]++[4,3,3]) [8,7,6,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x346 : Both (rowsShape [8,7,6,4,2,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[8,7,6,4,2,1]) sixNode50x345 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion50x126
  exact E

private theorem sixNode50x347 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 5 3 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x346 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x35
  exact E

private theorem sixNode50x348 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 6 4 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x347 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x100 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x348 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x349 : Both (rowsShape [8,7,6,4,2,1]) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=[8,7,6,4,2,1]) sixNode50x345 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion50x126
  exact E

private theorem sixNode50x350 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 5 4 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x349 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x35
  exact E

private theorem sixNode50x351 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 6 5 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x350 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x101 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x351 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x127 : ([4,3,2]++[4,2]).Perm [4,4,3,2,2] ∨ ConjugateTable ([4,3,2]++[4,2]) [4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x352 : Both (rowsShape [4,4,3,2,2]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[4,4,3,2,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion50x127
  exact E

private theorem sixMotion50x128 : ([4,4,3,2,2]++[4,4,1]).Perm [4,4,4,4,3,2,2,1] ∨ ConjugateTable ([4,4,3,2,2]++[4,4,1]) [4,4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x353 : Both (rowsShape [4,4,4,4,3,2,2,1]) (six 6 6 6 2 2 2) := by
  have E := six_join (w:=[4,4,4,4,3,2,2,1]) sixNode50x352 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion50x128
  exact E

private theorem sixMotion50x129 : ([4,4,4,4,3,2,2,1]++[5,4,1]).Perm [11,9,7,6,1] ∨ ConjugateTable ([4,4,4,4,3,2,2,1]++[5,4,1]) [11,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x354 : Both (rowsShape [11,9,7,6,1]) (six 8 8 8 4 4 2) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x353 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x129
  exact E

private theorem sixNode50x355 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 6 6 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x354 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x102 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x355 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x356 : Both (rowsShape [6,5,4,2,1]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion50x125
  exact E

private theorem sixNode50x357 : Both (rowsShape [8,7,6,4,2,1]) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=[8,7,6,4,2,1]) sixNode50x356 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion50x126
  exact E

private theorem sixNode50x358 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 6 3 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x357 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x35
  exact E

private theorem sixNode50x359 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 7 4 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x358 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x103 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 8 5 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x359 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x360 : Both (rowsShape [8,7,6,4,2,1]) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=[8,7,6,4,2,1]) sixNode50x356 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion50x126
  exact E

private theorem sixNode50x361 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 6 4 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x360 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x35
  exact E

private theorem sixNode50x362 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 7 5 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x361 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x104 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 8 6 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x362 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x130 : ([3,3,2,1]++[3,3,2,2]).Perm [8,7,4] ∨ ConjugateTable ([3,3,2,1]++[3,3,2,2]) [8,7,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x363 : Both (rowsShape [8,7,4]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[8,7,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_2_2x2_2_2_2_2 (by decide) sixMotion50x130
  exact E

private theorem sixMotion50x131 : ([8,7,4]++[6,4]).Perm [8,7,6,4,4] ∨ ConjugateTable ([8,7,4]++[6,4]) [8,7,6,4,4] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x364 : Both (rowsShape [8,7,6,4,4]) (six 7 7 7 4 3 1) := by
  have E := six_join (w:=[8,7,6,4,4]) sixNode50x363 sixAtom6_4x3_3_3_1 (by decide) sixMotion50x131
  exact E

private theorem sixMotion50x132 : ([8,7,6,4,4]++[6,2,2]).Perm [8,7,6,6,4,4,2,2] ∨ ConjugateTable ([8,7,6,4,4]++[6,2,2]) [8,7,6,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x365 : Both (rowsShape [8,7,6,6,4,4,2,2]) (six 9 9 9 6 5 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,2]) sixNode50x364 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion50x132
  exact E

private theorem sixNode50x366 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 7 6 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x365 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x39
  exact E

private theorem sixPath50x105 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 8 7 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x366 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x133 : ([4,3,2]++[4,2]).Perm [5,5,3,2] ∨ ConjugateTable ([4,3,2]++[4,2]) [5,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x367 : Both (rowsShape [5,5,3,2]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_2x2_2_2 (by decide) sixMotion50x133
  exact E

private theorem sixMotion50x134 : ([5,5,3,2]++[5,3,1,1]).Perm [5,5,5,3,3,2,1,1] ∨ ConjugateTable ([5,5,3,2]++[5,3,1,1]) [5,5,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x368 : Both (rowsShape [5,5,5,3,3,2,1,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[5,5,5,3,3,2,1,1]) sixNode50x367 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion50x134
  exact E

private theorem sixNode50x369 : Both (rowsShape [11,9,7,4,4]) (six 8 8 8 5 5 1) := by
  have E := six_join (w:=[11,9,7,4,4]) sixNode50x368 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion50x90
  exact E

private theorem sixNode50x370 : Both (rowsShape [11,9,7,6,4,4,2,2]) (six 10 10 10 7 7 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,2]) sixNode50x369 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion50x91
  exact E

private theorem sixPath50x106 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 8 8 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x370 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x92
  exact E

private theorem sixMotion50x135 : ([4,3,2]++[2,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2]++[2,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x371 : Both (rowsShape [5,4,2,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion50x135
  exact E

private theorem sixNode50x372 : Both (rowsShape [5,4,4,4,2,1]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixNode50x371 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x116
  exact E

private theorem sixNode50x373 : Both (rowsShape [8,7,6,6,1]) (six 7 7 7 5 1 1) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x372 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x41
  exact E

private theorem sixNode50x374 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 7 2 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x373 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x375 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 8 3 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x374 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x107 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 9 4 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x375 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x376 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 7 3 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x373 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x377 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 8 4 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x376 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x108 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 9 5 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x377 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x136 : ([5,3,2]++[5,5]).Perm [5,5,5,3,2] ∨ ConjugateTable ([5,3,2]++[5,5]) [5,5,5,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x378 : Both (rowsShape [5,5,5,3,2]) (six 5 5 5 3 1 1) := by
  have E := six_join (w:=[5,5,5,3,2]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom5_5x3_3_3_1 (by decide) sixMotion50x136
  exact E

private theorem sixMotion50x137 : ([5,5,5,3,2]++[5,3,1]).Perm [8,7,6,4,4] ∨ ConjugateTable ([5,5,5,3,2]++[5,3,1]) [8,7,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x379 : Both (rowsShape [8,7,6,4,4]) (six 7 7 7 5 2 1) := by
  have E := six_join (w:=[8,7,6,4,4]) sixNode50x378 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion50x137
  exact E

private theorem sixNode50x380 : Both (rowsShape [8,7,6,6,4,4,2,2]) (six 9 9 9 7 4 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,2]) sixNode50x379 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion50x132
  exact E

private theorem sixNode50x381 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 8 5 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x380 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x39
  exact E

private theorem sixPath50x109 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 9 6 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x381 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x138 : ([5,5,5,3,2]++[5,3,2]).Perm [8,8,6,4,4] ∨ ConjugateTable ([5,5,5,3,2]++[5,3,2]) [8,8,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x382 : Both (rowsShape [8,8,6,4,4]) (six 7 7 7 5 3 1) := by
  have E := six_join (w:=[8,8,6,4,4]) sixNode50x378 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion50x138
  exact E

private theorem sixMotion50x139 : ([8,8,6,4,4]++[6,2,2]).Perm [8,8,6,6,4,4,2,2] ∨ ConjugateTable ([8,8,6,4,4]++[6,2,2]) [8,8,6,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x383 : Both (rowsShape [8,8,6,6,4,4,2,2]) (six 9 9 9 7 5 1) := by
  have E := six_join (w:=[8,8,6,6,4,4,2,2]) sixNode50x382 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion50x139
  exact E

private theorem sixNode50x384 : Both (rowsShape [11,9,7,6,4,4,2,2]) (six 10 10 10 8 6 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,2]) sixNode50x383 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x122
  exact E

private theorem sixPath50x110 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 9 7 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x384 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x92
  exact E

private theorem sixMotion50x140 : ([4,3,2]++[2,2]).Perm [5,5,2,1] ∨ ConjugateTable ([4,3,2]++[2,2]) [5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x385 : Both (rowsShape [5,5,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion50x140
  exact E

private theorem sixMotion50x141 : ([5,5,2,1]++[4,4]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,5,2,1]++[4,4]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x386 : Both (rowsShape [5,5,4,4,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixNode50x385 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x141
  exact E

private theorem sixMotion50x142 : ([5,5,4,4,2,1]++[4,4]).Perm [8,7,6,6,2] ∨ ConjugateTable ([5,5,4,4,2,1]++[4,4]) [8,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x387 : Both (rowsShape [8,7,6,6,2]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode50x386 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x142
  exact E

private theorem sixNode50x388 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 8 2 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x387 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion50x124
  exact E

private theorem sixNode50x389 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 9 3 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x388 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x111 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 10 4 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x389 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x390 : Both (rowsShape [8,7,6,6,4,4,2,2]) (six 9 9 9 8 3 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,2]) sixNode50x387 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x115
  exact E

private theorem sixNode50x391 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 9 4 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x390 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x39
  exact E

private theorem sixPath50x112 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 10 5 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x391 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x143 : ([3,3,2,1]++[3,3,2]).Perm [7,6,4] ∨ ConjugateTable ([3,3,2,1]++[3,3,2]) [7,6,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x392 : Both (rowsShape [7,6,4]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[7,6,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion50x143
  exact E

private theorem sixMotion50x144 : ([7,6,4]++[4,4]).Perm [5,5,5,5,2,2,1] ∨ ConjugateTable ([7,6,4]++[4,4]) [5,5,5,5,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x393 : Both (rowsShape [5,5,5,5,2,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[5,5,5,5,2,2,1]) sixNode50x392 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x144
  exact E

private theorem sixMotion50x145 : ([5,5,5,5,2,2,1]++[3,3,3,1]).Perm [11,9,7,4,4] ∨ ConjugateTable ([5,5,5,5,2,2,1]++[3,3,3,1]) [11,9,7,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x394 : Both (rowsShape [11,9,7,4,4]) (six 8 8 8 7 3 1) := by
  have E := six_join (w:=[11,9,7,4,4]) sixNode50x393 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion50x145
  exact E

private theorem sixNode50x395 : Both (rowsShape [11,9,7,6,4,4,2,2]) (six 10 10 10 9 5 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,2]) sixNode50x394 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion50x91
  exact E

private theorem sixPath50x113 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 10 6 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x395 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x92
  exact E

private theorem sixMotion50x146 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x396 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion50x146
  exact E

private theorem sixMotion50x147 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x397 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode50x396 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x147
  exact E

private theorem sixMotion50x148 : ([6,5,4,4,2,1]++[4,4]).Perm [8,7,6,6,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[4,4]) [8,7,6,6,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x398 : Both (rowsShape [8,7,6,6,2,1]) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=[8,7,6,6,2,1]) sixNode50x397 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x148
  exact E

private theorem sixMotion50x149 : ([8,7,6,6,2,1]++[4,4]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,2,1]++[4,4]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x399 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 9 9 9 9 1 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x398 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x149
  exact E

private theorem sixNode50x400 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 10 2 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x399 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x114 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 11 3 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x400 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x150 : ([5,2,2,1]++[4,4]).Perm [5,4,4,2,2,1] ∨ ConjugateTable ([5,2,2,1]++[4,4]) [5,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x401 : Both (rowsShape [5,4,4,2,2,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,4,4,2,2,1]) sixAtom5_2_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x150
  exact E

private theorem sixMotion50x151 : ([5,4,4,2,2,1]++[4,4]).Perm [5,4,4,4,4,2,2,1] ∨ ConjugateTable ([5,4,4,2,2,1]++[4,4]) [5,4,4,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x402 : Both (rowsShape [5,4,4,4,4,2,2,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[5,4,4,4,4,2,2,1]) sixNode50x401 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x151
  exact E

private theorem sixMotion50x152 : ([5,4,4,4,4,2,2,1]++[4,3,1]).Perm [11,9,7,6,1] ∨ ConjugateTable ([5,4,4,4,4,2,2,1]++[4,3,1]) [11,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x403 : Both (rowsShape [11,9,7,6,1]) (six 8 8 8 8 1 1) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x402 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion50x152
  exact E

private theorem sixNode50x404 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 10 10 10 10 3 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x403 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x115 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 11 4 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x404 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x153 : ([5,3,2]++[4,4]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x405 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x153
  exact E

private theorem sixMotion50x154 : ([5,5,4,3,1]++[4,4]).Perm [5,5,4,4,4,3,1] ∨ ConjugateTable ([5,5,4,3,1]++[4,4]) [5,5,4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x406 : Both (rowsShape [5,5,4,4,4,3,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[5,5,4,4,4,3,1]) sixNode50x405 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x154
  exact E

private theorem sixMotion50x155 : ([5,5,4,4,4,3,1]++[4,2,2,1]).Perm [11,9,7,6,2] ∨ ConjugateTable ([5,5,4,4,4,3,1]++[4,2,2,1]) [11,9,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x407 : Both (rowsShape [11,9,7,6,2]) (six 8 8 8 8 2 1) := by
  have E := six_join (w:=[11,9,7,6,2]) sixNode50x406 sixAtom4_2_2_1x2_2_2_2_1 (by decide) sixMotion50x155
  exact E

private theorem sixMotion50x156 : ([11,9,7,6,2]++[4,4,2]).Perm [11,9,7,6,4,4,2,2] ∨ ConjugateTable ([11,9,7,6,2]++[4,4,2]) [11,9,7,6,4,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x408 : Both (rowsShape [11,9,7,6,4,4,2,2]) (six 10 10 10 10 4 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,2]) sixNode50x407 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x156
  exact E

private theorem sixPath50x116 : Both (rowsShape (finiteSourceRows 40)) (six 11 11 11 11 5 1) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x408 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion50x92
  exact E

private theorem sixMotion50x157 : ([4,4,3]++[3]).Perm [4,4,4,2] ∨ ConjugateTable ([4,4,3]++[3]) [4,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x409 : Both (rowsShape [4,4,4,2]) (six 6 2 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion50x157
  exact E

private theorem sixNode50x410 : Both (rowsShape [8,7,6,4,1]) (six 8 4 4 4 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x409 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x57
  exact E

private theorem sixNode50x411 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 6 6 6 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x410 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x412 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 7 7 7 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x411 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x117 : Both (rowsShape (finiteSourceRows 40)) (six 12 8 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x412 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x158 : ([5,4,3]++[3]).Perm [4,4,4,2,1] ∨ ConjugateTable ([5,4,3]++[3]) [4,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x413 : Both (rowsShape [4,4,4,2,1]) (six 6 2 2 2 2 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom3x3 (by decide) sixMotion50x158
  exact E

private theorem sixNode50x414 : Both (rowsShape [8,7,6,4,1]) (six 8 4 4 4 4 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x413 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion50x24
  exact E

private theorem sixNode50x415 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 6 6 6 6 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x414 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x416 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 7 7 7 7 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x415 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x118 : Both (rowsShape (finiteSourceRows 40)) (six 12 8 8 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x416 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x417 : Both (rowsShape [4,4,4,2]) (six 6 3 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_4x4_3_2_1_1_1 sixAtom2x2 (by decide) sixMotion50x56
  exact E

private theorem sixNode50x418 : Both (rowsShape [8,7,6,4,1]) (six 8 5 4 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x417 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x57
  exact E

private theorem sixNode50x419 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 6 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x418 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x420 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 7 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x419 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x119 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x420 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x159 : ([4,4,4,2]++[1]).Perm [4,4,4,2,1] ∨ ConjugateTable ([4,4,4,2]++[1]) [4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x421 : Both (rowsShape [4,4,4,2,1]) (six 6 3 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixNode50x121 sixAtom1x1 (by decide) sixMotion50x159
  exact E

private theorem sixNode50x422 : Both (rowsShape [8,7,6,4,1]) (six 8 5 4 4 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x421 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion50x24
  exact E

private theorem sixNode50x423 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 6 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x422 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x424 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 7 7 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x423 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x120 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 8 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x424 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x425 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x87 sixAtom4_1x4_1 (by decide) sixMotion50x60
  exact E

private theorem sixNode50x426 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 7 7 7 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x425 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x121 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x426 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x427 : Both (rowsShape [5,4,4,4,3]) (six 7 4 4 2 2 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_4x4_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x428 : Both (rowsShape [8,7,6,4,1]) (six 8 5 5 3 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x427 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x429 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 7 5 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x428 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x430 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 6 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x429 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x122 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 7 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x430 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x431 : Both (rowsShape [5,4,4,4,3]) (six 7 4 4 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x5_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x432 : Both (rowsShape [8,7,6,4,1]) (six 8 5 5 4 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x431 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x433 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 7 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x432 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x434 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x433 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x123 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x434 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x160 : ([5,4,2]++[4,1]).Perm [5,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[4,1]) [5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x435 : Both (rowsShape [5,4,4,2,1]) (six 5 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_1x3_1_1 (by decide) sixMotion50x160
  exact E

private theorem sixMotion50x161 : ([5,4,4,2,1]++[5,3,3]).Perm [8,7,6,4,2] ∨ ConjugateTable ([5,4,4,2,1]++[5,3,3]) [8,7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x436 : Both (rowsShape [8,7,6,4,2]) (six 7 5 5 4 4 2) := by
  have E := six_join (w:=[8,7,6,4,2]) sixNode50x435 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion50x161
  exact E

private theorem sixNode50x437 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 7 6 5 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x436 sixAtom6_4_1x3_2_2_2_1_1 (by decide) sixMotion50x63
  exact E

private theorem sixNode50x438 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 7 6 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x437 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x124 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 8 7 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x438 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x439 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 7 6 6 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x436 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion50x63
  exact E

private theorem sixNode50x440 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 7 7 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x439 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x125 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 8 8 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x440 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x441 : Both (rowsShape [5,4,4,4,2,1]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion50x40
  exact E

private theorem sixNode50x442 : Both (rowsShape [8,7,6,6,1]) (six 8 5 5 5 3 2) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode50x441 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x41
  exact E

private theorem sixNode50x443 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 7 7 4 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x442 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x444 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 8 5 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x443 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x126 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 9 6 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x444 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x445 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 7 7 5 2) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x442 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x42
  exact E

private theorem sixNode50x446 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 8 6 3) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x445 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x127 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 9 7 4) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x446 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x162 : ([5,4,2]++[3,3]).Perm [5,4,3,3,2] ∨ ConjugateTable ([5,4,2]++[3,3]) [5,4,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x447 : Both (rowsShape [5,4,3,3,2]) (six 5 3 3 3 2 1) := by
  have E := six_join (w:=[5,4,3,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion50x162
  exact E

private theorem sixMotion50x163 : ([5,4,3,3,2]++[5,4,1]).Perm [8,7,6,4,2] ∨ ConjugateTable ([5,4,3,3,2]++[5,4,1]) [8,7,6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode50x448 : Both (rowsShape [8,7,6,4,2]) (six 7 5 5 5 4 1) := by
  have E := six_join (w:=[8,7,6,4,2]) sixNode50x447 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion50x163
  exact E

private theorem sixNode50x449 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 7 7 7 6 1) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x448 sixAtom6_4_1x3_2_2_2_2 (by decide) sixMotion50x63
  exact E

private theorem sixNode50x450 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 8 7 2) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x449 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x128 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 9 8 3) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x450 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x164 : ([5,4,2]++[3]).Perm [5,4,3,2] ∨ ConjugateTable ([5,4,2]++[3]) [5,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x451 : Both (rowsShape [5,4,3,2]) (six 5 2 2 2 2 1) := by
  have E := six_join (w:=[5,4,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3x3 (by decide) sixMotion50x164
  exact E

private theorem sixNode50x452 : Both (rowsShape [5,4,4,4,3,2,2]) (six 7 4 4 4 4 1) := by
  have E := six_join (w:=[5,4,4,4,3,2,2]) sixNode50x451 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x113
  exact E

private theorem sixNode50x453 : Both (rowsShape [11,9,7,6,1]) (six 9 6 6 6 6 1) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode50x452 sixAtom4_4_1_1x2_2_2_2_2 (by decide) sixMotion50x104
  exact E

private theorem sixNode50x454 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 8 8 8 8 1) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x453 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion50x83
  exact E

private theorem sixPath50x129 : Both (rowsShape (finiteSourceRows 40)) (six 12 9 9 9 9 2) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x454 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x455 : Both (rowsShape [4,4,4,2]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom2x2 (by decide) sixMotion50x56
  exact E

private theorem sixNode50x456 : Both (rowsShape [8,7,6,4,1]) (six 8 6 3 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x455 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x57
  exact E

private theorem sixNode50x457 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 8 5 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x456 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x458 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 9 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x457 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x130 : Both (rowsShape (finiteSourceRows 40)) (six 12 10 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x458 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x459 : Both (rowsShape [5,4,4,4,3]) (six 7 5 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x5_3_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x460 : Both (rowsShape [8,7,6,4,1]) (six 8 6 4 4 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x459 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x461 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 8 6 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x460 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x462 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 9 7 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x461 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x131 : Both (rowsShape (finiteSourceRows 40)) (six 12 10 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x462 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x463 : Both (rowsShape [5,4,4,4,3]) (six 7 5 5 1 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom4_4_3x4_2_2_1_1_1 sixAtom5_4x3_3_3 (by decide) sixMotion50x96
  exact E

private theorem sixNode50x464 : Both (rowsShape [8,7,6,4,1]) (six 8 6 6 2 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x463 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x465 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 10 8 8 4 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x464 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x466 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 11 9 9 5 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x465 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x132 : Both (rowsShape (finiteSourceRows 40)) (six 12 10 10 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x466 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x467 : Both (rowsShape [4,4,4,2]) (six 7 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_3x4_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion50x157
  exact E

private theorem sixNode50x468 : Both (rowsShape [8,7,6,4,1]) (six 9 4 4 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x467 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x57
  exact E

private theorem sixNode50x469 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 11 6 6 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x468 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x470 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 12 7 7 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x469 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x133 : Both (rowsShape (finiteSourceRows 40)) (six 13 8 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x470 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x471 : Both (rowsShape [5,4,4,4,3]) (six 8 3 3 3 2 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_4x5_1_1_1 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x472 : Both (rowsShape [8,7,6,4,1]) (six 9 4 4 4 3 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x471 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x473 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 11 6 6 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x472 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x474 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 12 7 7 7 6 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x473 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x134 : Both (rowsShape (finiteSourceRows 40)) (six 13 8 8 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x474 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixMotion50x165 : ([8,7,6,6,4,2]++[4]).Perm [8,7,6,6,4,4,2] ∨ ConjugateTable ([8,7,6,6,4,2]++[4]) [8,7,6,6,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x475 : Both (rowsShape [8,7,6,6,4,4,2]) (six 10 6 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2]) sixNode50x87 sixAtom4x4 (by decide) sixMotion50x165
  exact E

private theorem sixMotion50x166 : ([8,7,6,6,4,4,2]++[1]).Perm [8,7,6,6,4,4,2,1] ∨ ConjugateTable ([8,7,6,6,4,4,2]++[1]) [8,7,6,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode50x476 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 11 6 6 6 6 3) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x475 sixAtom1x1 (by decide) sixMotion50x166
  exact E

private theorem sixNode50x477 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 12 7 7 7 7 4) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x476 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x135 : Both (rowsShape (finiteSourceRows 40)) (six 13 8 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x477 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x478 : Both (rowsShape [4,4,4,2]) (six 7 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_3x4_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion50x157
  exact E

private theorem sixNode50x479 : Both (rowsShape [8,7,6,4,1]) (six 9 5 3 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x478 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x57
  exact E

private theorem sixNode50x480 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 11 7 5 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x479 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x481 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 12 8 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x480 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x136 : Both (rowsShape (finiteSourceRows 40)) (six 13 9 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x481 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x482 : Both (rowsShape [5,4,4,4,3]) (six 8 4 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x6_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x483 : Both (rowsShape [8,7,6,4,1]) (six 9 5 4 4 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x482 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x484 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 11 7 6 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x483 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x485 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 12 8 7 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x484 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x137 : Both (rowsShape (finiteSourceRows 40)) (six 13 9 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x485 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x486 : Both (rowsShape [4,4,4,2]) (six 8 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,2]) sixAtom4_4_3x5_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion50x157
  exact E

private theorem sixNode50x487 : Both (rowsShape [8,7,6,4,1]) (six 10 4 3 3 3 3) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x486 ⟨true,sixAtom5_3_3_1x2_2_2_2_2_2Both true⟩ (by decide) sixMotion50x57
  exact E

private theorem sixNode50x488 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 12 6 5 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x487 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x489 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 13 7 6 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x488 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x138 : Both (rowsShape (finiteSourceRows 40)) (six 14 8 7 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x489 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

private theorem sixNode50x490 : Both (rowsShape [5,4,4,4,3]) (six 9 3 3 3 1 1) := by
  have E := six_join (w:=[5,4,4,4,3]) sixAtom5_4_3x7_1_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion50x17
  exact E

private theorem sixNode50x491 : Both (rowsShape [8,7,6,4,1]) (six 10 4 4 4 2 2) := by
  have E := six_join (w:=[8,7,6,4,1]) sixNode50x490 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x18
  exact E

private theorem sixNode50x492 : Both (rowsShape [8,7,6,6,4,4,2,1]) (six 12 6 6 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,4,4,2,1]) sixNode50x491 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion50x11
  exact E

private theorem sixNode50x493 : Both (rowsShape [11,9,7,6,4,4,2,1]) (six 13 7 7 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,4,4,2,1]) sixNode50x492 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x12
  exact E

private theorem sixPath50x139 : Both (rowsShape (finiteSourceRows 40)) (six 14 8 8 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 40)) sixNode50x493 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion50x3
  exact E

theorem sixEx50_valid : ∀ x ∈ sixEx50, SixLabel.valid 40 x := by
  simp only [sixEx50,List.forall_mem_cons]
  exact ⟨sixPath50x0,
    sixPath50x1,
    sixPath50x2,
    sixPath50x3,
    sixPath50x4,
    sixPath50x5,
    sixPath50x6,
    sixPath50x7,
    sixPath50x8,
    sixPath50x9,
    sixPath50x10,
    sixPath50x11,
    sixPath50x12,
    sixPath50x13,
    sixPath50x14,
    sixPath50x15,
    sixPath50x16,
    sixPath50x17,
    sixPath50x18,
    sixPath50x19,
    sixPath50x20,
    sixPath50x21,
    sixPath50x22,
    sixPath50x23,
    sixPath50x24,
    sixPath50x25,
    sixPath50x26,
    sixPath50x27,
    sixPath50x28,
    sixPath50x29,
    sixPath50x30,
    sixPath50x31,
    sixPath50x32,
    sixPath50x33,
    sixPath50x34,
    sixPath50x35,
    sixPath50x36,
    sixPath50x37,
    sixPath50x38,
    sixPath50x39,
    sixPath50x40,
    sixPath50x41,
    sixPath50x42,
    sixPath50x43,
    sixPath50x44,
    sixPath50x45,
    sixPath50x46,
    sixPath50x47,
    sixPath50x48,
    sixPath50x49,
    sixPath50x50,
    sixPath50x51,
    sixPath50x52,
    sixPath50x53,
    sixPath50x54,
    sixPath50x55,
    sixPath50x56,
    sixPath50x57,
    sixPath50x58,
    sixPath50x59,
    sixPath50x60,
    sixPath50x61,
    sixPath50x62,
    sixPath50x63,
    sixPath50x64,
    sixPath50x65,
    sixPath50x66,
    sixPath50x67,
    sixPath50x68,
    sixPath50x69,
    sixPath50x70,
    sixPath50x71,
    sixPath50x72,
    sixPath50x73,
    sixPath50x74,
    sixPath50x75,
    sixPath50x76,
    sixPath50x77,
    sixPath50x78,
    sixPath50x79,
    sixPath50x80,
    sixPath50x81,
    sixPath50x82,
    sixPath50x83,
    sixPath50x84,
    sixPath50x85,
    sixPath50x86,
    sixPath50x87,
    sixPath50x88,
    sixPath50x89,
    sixPath50x90,
    sixPath50x91,
    sixPath50x92,
    sixPath50x93,
    sixPath50x94,
    sixPath50x95,
    sixPath50x96,
    sixPath50x97,
    sixPath50x98,
    sixPath50x99,
    sixPath50x100,
    sixPath50x101,
    sixPath50x102,
    sixPath50x103,
    sixPath50x104,
    sixPath50x105,
    sixPath50x106,
    sixPath50x107,
    sixPath50x108,
    sixPath50x109,
    sixPath50x110,
    sixPath50x111,
    sixPath50x112,
    sixPath50x113,
    sixPath50x114,
    sixPath50x115,
    sixPath50x116,
    sixPath50x117,
    sixPath50x118,
    sixPath50x119,
    sixPath50x120,
    sixPath50x121,
    sixPath50x122,
    sixPath50x123,
    sixPath50x124,
    sixPath50x125,
    sixPath50x126,
    sixPath50x127,
    sixPath50x128,
    sixPath50x129,
    sixPath50x130,
    sixPath50x131,
    sixPath50x132,
    sixPath50x133,
    sixPath50x134,
    sixPath50x135,
    sixPath50x136,
    sixPath50x137,
    sixPath50x138,
    sixPath50x139,by simp⟩

#print axioms sixEx50_valid
end
end KiwiLean.S0047.FiniteCore
