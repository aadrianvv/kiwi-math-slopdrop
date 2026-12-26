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

/-! Explicit six-row paths at degree 39. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion39x0 : ([5,4,2,1]++[2,1]).Perm [5,4,2,2,1,1] ∨ ConjugateTable ([5,4,2,1]++[2,1]) [5,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x0 : Both (rowsShape [5,4,2,2,1,1]) (six 3 3 3 2 2 2) := by
  have E := six_join (w:=[5,4,2,2,1,1]) sixAtom5_4_2_1x2_2_2_2_2_2 sixAtom2_1x1_1_1 (by decide) sixMotion39x0
  exact E

private theorem sixMotion39x1 : ([5,4,2,2,1,1]++[4,4,4]).Perm [9,7,5,5,1] ∨ ConjugateTable ([5,4,2,2,1,1]++[4,4,4]) [9,7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x1 : Both (rowsShape [9,7,5,5,1]) (six 5 5 5 4 4 4) := by
  have E := six_join (w:=[9,7,5,5,1]) sixNode39x0 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion39x1
  exact E

private theorem sixMotion39x2 : ([9,7,5,5,1]++[6,3,2,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,5,5,1]++[6,3,2,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x0 : Both (rowsShape (finiteSourceRows 29)) (six 7 7 7 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x1 ⟨true,sixAtom6_3_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion39x2
  exact E

private theorem sixMotion39x3 : ([5,4,1,1]++[2,2]).Perm [5,4,2,2,1,1] ∨ ConjugateTable ([5,4,1,1]++[2,2]) [5,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x2 : Both (rowsShape [5,4,2,2,1,1]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[5,4,2,2,1,1]) sixAtom5_4_1_1x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion39x3
  exact E

private theorem sixNode39x3 : Both (rowsShape [9,7,5,5,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,5,5,1]) sixNode39x2 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion39x1
  exact E

private theorem sixPath39x1 : Both (rowsShape (finiteSourceRows 29)) (six 7 7 7 7 6 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x3 ⟨true,sixAtom6_3_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion39x2
  exact E

private theorem sixMotion39x4 : ([5,4,2]++[3,1,1]).Perm [6,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,1,1]) [6,4,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x4 : Both (rowsShape [6,4,3,2,1]) (six 3 3 3 3 3 1) := by
  have E := six_join (w:=[6,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x4
  exact E

private theorem sixMotion39x5 : ([6,4,3,2,1]++[4,3,3,1]).Perm [9,7,6,3,1,1] ∨ ConjugateTable ([6,4,3,2,1]++[4,3,3,1]) [9,7,6,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x5 : Both (rowsShape [9,7,6,3,1,1]) (six 5 5 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,3,1,1]) sixNode39x4 ⟨true,sixAtom4_3_3_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x5
  exact E

private theorem sixMotion39x6 : ([9,7,6,3,1,1]++[5,5,2]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,3,1,1]++[5,5,2]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x2 : Both (rowsShape (finiteSourceRows 29)) (six 7 7 7 7 7 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x5 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x6
  exact E

private theorem sixMotion39x7 : ([4,3,1]++[5,4,3]).Perm [6,5,5,3,1] ∨ ConjugateTable ([4,3,1]++[5,4,3]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x6 : Both (rowsShape [6,5,5,3,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion39x7
  exact E

private theorem sixMotion39x8 : ([6,5,5,3,1]++[1]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,5,5,3,1]++[1]) [6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x7 : Both (rowsShape [6,5,5,3,1,1]) (six 5 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode39x6 sixAtom1x1 (by decide) sixMotion39x8
  exact E

private theorem sixMotion39x9 : ([6,5,5,3,1,1]++[5,5,2]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,3,1,1]++[5,5,2]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x8 : Both (rowsShape [9,7,6,5,5,1]) (six 7 6 5 5 5 5) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x7 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixMotion39x10 : ([9,7,6,5,5,1]++[3,2,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,5,5,1]++[3,2,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x3 : Both (rowsShape (finiteSourceRows 29)) (six 8 7 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x11 : ([6,3,3]++[4,4,1]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,3,3]++[4,4,1]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x9 : Both (rowsShape [6,5,5,3,1,1]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_3_3x3_2_2_2_2_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x11
  exact E

private theorem sixNode39x10 : Both (rowsShape [9,7,6,5,5,1]) (six 7 6 6 5 5 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x9 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x4 : Both (rowsShape (finiteSourceRows 29)) (six 8 7 7 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x12 : ([4,3,3,1,1]++[1]).Perm [6,3,3,1] ∨ ConjugateTable ([4,3,3,1,1]++[1]) [6,3,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x11 : Both (rowsShape [6,3,3,1]) (six 3 2 2 2 2 2) := by
  have E := six_join (w:=[6,3,3,1]) sixAtom4_3_3_1_1x2_2_2_2_2_2 sixAtom1x1 (by decide) sixMotion39x12
  exact E

private theorem sixMotion39x13 : ([6,3,3,1]++[4,4]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,3,3,1]++[4,4]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x12 : Both (rowsShape [6,5,5,3,1,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode39x11 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x13
  exact E

private theorem sixNode39x13 : Both (rowsShape [9,7,6,5,5,1]) (six 7 6 6 6 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x12 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x5 : Both (rowsShape (finiteSourceRows 29)) (six 8 7 7 7 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x14 : ([5,4,2]++[4,2,1]).Perm [5,4,4,2,2,1] ∨ ConjugateTable ([5,4,2]++[4,2,1]) [5,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x14 : Both (rowsShape [5,4,4,2,2,1]) (six 4 3 3 3 3 2) := by
  have E := six_join (w:=[5,4,4,2,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion39x14
  exact E

private theorem sixMotion39x15 : ([5,4,4,2,2,1]++[5,4,1]).Perm [9,7,5,5,2] ∨ ConjugateTable ([5,4,4,2,2,1]++[5,4,1]) [9,7,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x15 : Both (rowsShape [9,7,5,5,2]) (six 6 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x14 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x15
  exact E

private theorem sixMotion39x16 : ([9,7,5,5,2]++[6,3,1,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,5,5,2]++[6,3,1,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x6 : Both (rowsShape (finiteSourceRows 29)) (six 8 7 7 7 6 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x15 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixMotion39x17 : ([5,4,2]++[4,1,1]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,4,2]++[4,1,1]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x16 : Both (rowsShape [5,4,4,2,1,1]) (six 4 3 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion39x17
  exact E

private theorem sixMotion39x18 : ([5,4,4,2,1,1]++[5,4,2]).Perm [9,7,5,5,2] ∨ ConjugateTable ([5,4,4,2,1,1]++[5,4,2]) [9,7,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x17 : Both (rowsShape [9,7,5,5,2]) (six 6 5 5 5 5 2) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x16 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x18
  exact E

private theorem sixPath39x7 : Both (rowsShape (finiteSourceRows 29)) (six 8 7 7 7 7 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x17 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixMotion39x19 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x18 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x19
  exact E

private theorem sixMotion39x20 : ([6,4,3]++[4,3,1]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,4,3]++[4,3,1]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x19 : Both (rowsShape [6,5,5,3,1,1]) (six 5 5 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode39x18 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion39x20
  exact E

private theorem sixNode39x20 : Both (rowsShape [9,7,6,5,5,1]) (six 7 7 5 5 5 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x19 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x8 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x21 : ([6,4,1]++[4,3,3]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,4,1]++[4,3,3]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x21 : Both (rowsShape [6,5,5,3,1,1]) (six 5 5 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_4_1x3_3_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion39x21
  exact E

private theorem sixNode39x22 : Both (rowsShape [9,7,6,5,5,1]) (six 7 7 6 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x21 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x9 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x22 : ([4,3,1]++[4,4,1]).Perm [4,4,4,3,1,1] ∨ ConjugateTable ([4,3,1]++[4,4,1]) [4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x23 : Both (rowsShape [4,4,4,3,1,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,1,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x22
  exact E

private theorem sixMotion39x23 : ([4,4,4,3,1,1]++[5,4,2]).Perm [9,7,6,5,1] ∨ ConjugateTable ([4,4,4,3,1,1]++[5,4,2]) [9,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x24 : Both (rowsShape [9,7,6,5,1]) (six 6 6 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,1]) sixNode39x23 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x23
  exact E

private theorem sixMotion39x24 : ([9,7,6,5,1]++[5,3,2,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,5,1]++[5,3,2,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x10 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x24 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x24
  exact E

private theorem sixMotion39x25 : ([4,2,2]++[5,4,1]).Perm [5,4,4,2,2,1] ∨ ConjugateTable ([4,2,2]++[5,4,1]) [5,4,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x25 : Both (rowsShape [5,4,4,2,2,1]) (six 4 4 3 3 2 2) := by
  have E := six_join (w:=[5,4,4,2,2,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x25
  exact E

private theorem sixNode39x26 : Both (rowsShape [9,7,5,5,2]) (six 6 6 5 5 3 3) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x25 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x15
  exact E

private theorem sixPath39x11 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 7 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x26 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixNode39x27 : Both (rowsShape [5,4,4,2,1,1]) (six 4 4 3 3 2 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_1_1x2_2_1_1 (by decide) sixMotion39x17
  exact E

private theorem sixNode39x28 : Both (rowsShape [9,7,5,5,2]) (six 6 6 5 5 4 2) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x27 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x18
  exact E

private theorem sixPath39x12 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 7 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x28 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixNode39x29 : Both (rowsShape [5,4,4,2,2,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,2,2,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x25
  exact E

private theorem sixNode39x30 : Both (rowsShape [9,7,5,5,2]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x29 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x15
  exact E

private theorem sixPath39x13 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 7 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x30 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixNode39x31 : Both (rowsShape [6,5,5,3,1,1]) (six 5 5 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_3_3x3_3_3_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x11
  exact E

private theorem sixNode39x32 : Both (rowsShape [9,7,6,5,5,1]) (six 7 7 7 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x31 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x14 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x26 : ([4,3,2]++[4,4,1]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x33 : Both (rowsShape [4,4,4,3,2,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x26
  exact E

private theorem sixMotion39x27 : ([4,4,4,3,2,1]++[5,4,1]).Perm [9,7,6,5,1] ∨ ConjugateTable ([4,4,4,3,2,1]++[5,4,1]) [9,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x34 : Both (rowsShape [9,7,6,5,1]) (six 6 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,1]) sixNode39x33 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x27
  exact E

private theorem sixPath39x15 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x34 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x24
  exact E

private theorem sixMotion39x28 : ([5,4,1,1]++[4,2]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,4,1,1]++[4,2]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x35 : Both (rowsShape [5,4,4,2,1,1]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_1_1x2_2_2_2_2_1 sixAtom4_2x2_2_2 (by decide) sixMotion39x28
  exact E

private theorem sixNode39x36 : Both (rowsShape [9,7,5,5,2]) (six 6 6 6 4 4 2) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x35 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x18
  exact E

private theorem sixPath39x16 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x36 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixMotion39x29 : ([4,3,2]++[5,4,1]).Perm [5,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[5,4,1]) [5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x37 : Both (rowsShape [5,4,4,3,2,1]) (six 4 4 4 3 2 2) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x29
  exact E

private theorem sixMotion39x30 : ([5,4,4,3,2,1]++[5,4,1]).Perm [9,7,6,5,2] ∨ ConjugateTable ([5,4,4,3,2,1]++[5,4,1]) [9,7,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x38 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x37 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x30
  exact E

private theorem sixMotion39x31 : ([9,7,6,5,2]++[5,3,1,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,5,2]++[5,3,1,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x17 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x38 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x31
  exact E

private theorem sixPath39x18 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x38 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixNode39x39 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x37 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x30
  exact E

private theorem sixPath39x19 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x39 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixNode39x40 : Both (rowsShape [5,4,4,3,2,1]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x29
  exact E

private theorem sixNode39x41 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x40 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x30
  exact E

private theorem sixPath39x20 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x41 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixMotion39x32 : ([5,3,2]++[4,4,1]).Perm [5,4,4,3,2,1] ∨ ConjugateTable ([5,3,2]++[4,4,1]) [5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x42 : Both (rowsShape [5,4,4,3,2,1]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion39x32
  exact E

private theorem sixNode39x43 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 6 3 2) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x42 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x30
  exact E

private theorem sixPath39x21 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 8 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x43 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x31
  exact E

private theorem sixPath39x22 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 8 5 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x43 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixNode39x44 : Both (rowsShape [9,7,6,5,2]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x42 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x30
  exact E

private theorem sixPath39x23 : Both (rowsShape (finiteSourceRows 29)) (six 8 8 8 8 6 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x44 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixMotion39x33 : ([5,3,3,1]++[3]).Perm [5,4,4,1,1] ∨ ConjugateTable ([5,3,3,1]++[3]) [5,4,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x45 : Both (rowsShape [5,4,4,1,1]) (six 5 2 2 2 2 2) := by
  have E := six_join (w:=[5,4,4,1,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom3x3 (by decide) sixMotion39x33
  exact E

private theorem sixMotion39x34 : ([5,4,4,1,1]++[4,4,2,2]).Perm [9,7,5,5,1] ∨ ConjugateTable ([5,4,4,1,1]++[4,4,2,2]) [9,7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x46 : Both (rowsShape [9,7,5,5,1]) (six 7 4 4 4 4 4) := by
  have E := six_join (w:=[9,7,5,5,1]) sixNode39x45 ⟨true,sixAtom4_4_2_2x2_2_2_2_2_2 true⟩ (by decide) sixMotion39x34
  exact E

private theorem sixPath39x24 : Both (rowsShape (finiteSourceRows 29)) (six 9 6 6 6 6 6) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x46 ⟨true,sixAtom6_3_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion39x2
  exact E

private theorem sixMotion39x35 : ([6,3,1]++[4,4,3]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,3,1]++[4,4,3]) [6,5,5,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x47 : Both (rowsShape [6,5,5,3,1,1]) (six 6 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_3_1x4_2_1_1_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion39x35
  exact E

private theorem sixNode39x48 : Both (rowsShape [9,7,6,5,5,1]) (six 8 6 5 5 5 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x47 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x25 : Both (rowsShape (finiteSourceRows 29)) (six 9 7 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x48 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x49 : Both (rowsShape [6,5,5,3,1,1]) (six 6 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_4_1x4_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_1_1 (by decide) sixMotion39x21
  exact E

private theorem sixNode39x50 : Both (rowsShape [9,7,6,5,5,1]) (six 8 6 6 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x49 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x26 : Both (rowsShape (finiteSourceRows 29)) (six 9 7 7 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x36 : ([5,4,1]++[4,2,1]).Perm [5,4,4,2,1,1] ∨ ConjugateTable ([5,4,1]++[4,2,1]) [5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x51 : Both (rowsShape [5,4,4,2,1,1]) (six 5 3 3 2 2 2) := by
  have E := six_join (w:=[5,4,4,2,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion39x36
  exact E

private theorem sixNode39x52 : Both (rowsShape [9,7,5,5,2]) (six 7 5 5 4 4 3) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x51 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x18
  exact E

private theorem sixPath39x27 : Both (rowsShape (finiteSourceRows 29)) (six 9 7 7 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x52 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixMotion39x37 : ([3,3,3,2]++[3,3,3,1,1]).Perm [9,7,6] ∨ ConjugateTable ([3,3,3,2]++[3,3,3,1,1]) [9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x53 : Both (rowsShape [9,7,6]) (six 5 4 4 4 3 2) := by
  have E := six_join (w:=[9,7,6]) sixAtom3_3_3_2x3_2_2_2_1_1 sixAtom3_3_3_1_1x2_2_2_2_2_1 (by decide) sixMotion39x37
  exact E

private theorem sixMotion39x38 : ([9,7,6]++[5,5,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([9,7,6]++[5,5,1]) [9,7,6,5,5,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x54 : Both (rowsShape [9,7,6,5,5,1]) (six 8 6 6 6 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x53 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion39x38
  exact E

private theorem sixPath39x28 : Both (rowsShape (finiteSourceRows 29)) (six 9 7 7 7 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x55 : Both (rowsShape [9,7,6,5,5,1]) (six 8 6 6 6 5 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x53 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion39x38
  exact E

private theorem sixPath39x29 : Both (rowsShape (finiteSourceRows 29)) (six 9 7 7 7 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x39 : ([5,4,2]++[5,3,3]).Perm [6,6,5,3,2] ∨ ConjugateTable ([5,4,2]++[5,3,3]) [6,6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x56 : Both (rowsShape [6,6,5,3,2]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_3_3x2_2_2_2_2_1 (by decide) sixMotion39x39
  exact E

private theorem sixMotion39x40 : ([6,6,5,3,2]++[5,5,1]).Perm [6,6,5,5,5,3,2,1] ∨ ConjugateTable ([6,6,5,3,2]++[5,5,1]) [6,6,5,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x57 : Both (rowsShape [6,6,5,5,5,3,2,1]) (six 7 6 6 6 6 2) := by
  have E := six_join (w:=[6,6,5,5,5,3,2,1]) sixNode39x56 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion39x40
  exact E

private theorem sixMotion39x41 : ([6,6,5,5,5,3,2,1]++[1]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,5,5,3,2,1]++[1]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x58 : Both (rowsShape [9,7,6,5,5,2]) (six 8 6 6 6 6 2) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x57 sixAtom1x1 (by decide) sixMotion39x41
  exact E

private theorem sixMotion39x42 : ([9,7,6,5,5,2]++[3,1,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,5,5,2]++[3,1,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x30 : Both (rowsShape (finiteSourceRows 29)) (six 9 7 7 7 7 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x58 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x43 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x59 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x43
  exact E

private theorem sixMotion39x44 : ([6,5,3]++[4,3,1]).Perm [6,5,5,3,2,1] ∨ ConjugateTable ([6,5,3]++[4,3,1]) [6,5,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x60 : Both (rowsShape [6,5,5,3,2,1]) (six 5 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,3,2,1]) sixNode39x59 ⟨true,sixAtom4_3_1x2_2_1_1_1_1 true⟩ (by decide) sixMotion39x44
  exact E

private theorem sixMotion39x45 : ([6,5,5,3,2,1]++[5,5,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,3,2,1]++[5,5,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x61 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 5 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x60 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion39x45
  exact E

private theorem sixPath39x31 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x62 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 5 5 5 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x60 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion39x45
  exact E

private theorem sixPath39x32 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x46 : ([3,3,2]++[3,3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x63 : Both (rowsShape [6,5,4]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion39x46
  exact E

private theorem sixMotion39x47 : ([6,5,4]++[4,4,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,4]++[4,4,1]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x64 : Both (rowsShape [6,5,5,5,2,1]) (six 6 5 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x63 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixMotion39x48 : ([6,5,5,5,2,1]++[5,3,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,2,1]++[5,3,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x65 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 6 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x64 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x33 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x66 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 6 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x64 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x34 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 7 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x49 : ([6,5,4]++[5,4,1]).Perm [6,5,5,5,3,1] ∨ ConjugateTable ([6,5,4]++[5,4,1]) [6,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x67 : Both (rowsShape [6,5,5,5,3,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x63 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x49
  exact E

private theorem sixMotion39x50 : ([6,5,5,5,3,1]++[5,2,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,3,1]++[5,2,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x68 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 6 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x67 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x35 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x68 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x51 : ([4,3,1]++[3,3,1]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,1]++[3,3,1]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x69 : Both (rowsShape [6,4,4,1]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion39x51
  exact E

private theorem sixMotion39x52 : ([6,4,4,1]++[4,4]).Perm [6,5,5,5,1,1] ∨ ConjugateTable ([6,4,4,1]++[4,4]) [6,5,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x70 : Both (rowsShape [6,5,5,5,1,1]) (six 6 5 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x69 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x52
  exact E

private theorem sixMotion39x53 : ([6,5,5,5,1,1]++[5,3,2]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,1,1]++[5,3,2]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x71 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 6 6 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x70 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x36 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 7 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x72 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 6 6 4 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x70 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x37 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 7 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x54 : ([6,5,4]++[4,4,2]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,4]++[4,4,2]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x73 : Both (rowsShape [6,6,5,5,2,1]) (six 6 5 4 4 4 2) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode39x63 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion39x54
  exact E

private theorem sixMotion39x55 : ([6,6,5,5,2,1]++[5,3,1]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,5,2,1]++[5,3,1]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x74 : Both (rowsShape [9,7,6,5,5,2]) (six 8 7 6 6 5 2) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x73 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x55
  exact E

private theorem sixPath39x38 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 7 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x56 : ([5,2,2]++[5,4,1]).Perm [5,5,4,2,2,1] ∨ ConjugateTable ([5,2,2]++[5,4,1]) [5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x75 : Both (rowsShape [5,5,4,2,2,1]) (six 5 4 3 3 3 1) := by
  have E := six_join (w:=[5,5,4,2,2,1]) sixAtom5_2_2x3_2_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x56
  exact E

private theorem sixMotion39x57 : ([5,5,4,2,2,1]++[5,4,1]).Perm [9,7,5,5,3] ∨ ConjugateTable ([5,5,4,2,2,1]++[5,4,1]) [9,7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x76 : Both (rowsShape [9,7,5,5,3]) (six 7 6 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x75 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x57
  exact E

private theorem sixMotion39x58 : ([9,7,5,5,3]++[6,2,1,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,5,5,3]++[6,2,1,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x39 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 7 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x76 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x58
  exact E

private theorem sixMotion39x59 : ([5,4,1]++[4,4,1]).Perm [5,4,4,4,1,1] ∨ ConjugateTable ([5,4,1]++[4,4,1]) [5,4,4,4,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x77 : Both (rowsShape [5,4,4,4,1,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[5,4,4,4,1,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x59
  exact E

private theorem sixMotion39x60 : ([5,4,4,4,1,1]++[5,2,2]).Perm [9,7,5,5,2] ∨ ConjugateTable ([5,4,4,4,1,1]++[5,2,2]) [9,7,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x78 : Both (rowsShape [9,7,5,5,2]) (six 7 6 6 3 3 3) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x77 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion39x60
  exact E

private theorem sixPath39x40 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x78 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixMotion39x61 : ([4,3,3]++[3,2,1]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,3]++[3,2,1]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x79 : Both (rowsShape [6,5,4,1]) (six 4 3 3 2 2 2) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x61
  exact E

private theorem sixMotion39x62 : ([6,5,4,1]++[4,4]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,4,1]++[4,4]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x80 : Both (rowsShape [6,5,5,5,2,1]) (six 6 5 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x79 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x62
  exact E

private theorem sixNode39x81 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 7 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x80 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x41 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x63 : ([5,4,1]++[5,2,2]).Perm [5,5,4,2,2,1] ∨ ConjugateTable ([5,4,1]++[5,2,2]) [5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x82 : Both (rowsShape [5,5,4,2,2,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[5,5,4,2,2,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_2_2x2_2_2_1_1_1 (by decide) sixMotion39x63
  exact E

private theorem sixNode39x83 : Both (rowsShape [9,7,5,5,3]) (six 7 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x82 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x57
  exact E

private theorem sixPath39x42 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x83 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x58
  exact E

private theorem sixNode39x84 : Both (rowsShape [9,7,5,5,3]) (six 7 6 6 4 4 2) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x82 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x57
  exact E

private theorem sixPath39x43 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x84 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x58
  exact E

private theorem sixMotion39x64 : ([4,3,3]++[3,1,1]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,3]++[3,1,1]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x85 : Both (rowsShape [6,4,4,1]) (six 4 3 3 2 2 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x64
  exact E

private theorem sixNode39x86 : Both (rowsShape [6,5,5,5,1,1]) (six 6 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x85 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x52
  exact E

private theorem sixNode39x87 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 7 6 3 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x86 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x44 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x87 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x88 : Both (rowsShape [9,7,6,5,5,1]) (six 8 7 7 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x86 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x45 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x89 : Both (rowsShape [5,5,4,2,2,1]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[5,5,4,2,2,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom5_2_2x2_2_2_2_1 (by decide) sixMotion39x63
  exact E

private theorem sixNode39x90 : Both (rowsShape [9,7,5,5,3]) (six 7 6 6 5 4 1) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x89 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x57
  exact E

private theorem sixPath39x46 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x90 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x58
  exact E

private theorem sixMotion39x65 : ([5,2,2,1]++[5,4]).Perm [5,5,4,2,2,1] ∨ ConjugateTable ([5,2,2,1]++[5,4]) [5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x91 : Both (rowsShape [5,5,4,2,2,1]) (six 5 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,2,2,1]) sixAtom5_2_2_1x2_2_2_2_1_1 sixAtom5_4x3_2_2_2 (by decide) sixMotion39x65
  exact E

private theorem sixNode39x92 : Both (rowsShape [9,7,5,5,3]) (six 7 6 6 6 2 2) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x91 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x57
  exact E

private theorem sixPath39x47 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 8 3 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x92 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion39x58
  exact E

private theorem sixPath39x48 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 8 4 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x92 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x58
  exact E

private theorem sixNode39x93 : Both (rowsShape [9,7,5,5,3]) (six 7 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x91 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x57
  exact E

private theorem sixPath39x49 : Both (rowsShape (finiteSourceRows 29)) (six 9 8 8 8 5 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x93 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x58
  exact E

private theorem sixMotion39x66 : ([6,5,3]++[3,2,1]).Perm [6,5,4,2,2,1] ∨ ConjugateTable ([6,5,3]++[3,2,1]) [6,5,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x94 : Both (rowsShape [6,5,4,2,2,1]) (six 4 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,4,2,2,1]) sixNode39x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x66
  exact E

private theorem sixMotion39x67 : ([6,5,4,2,2,1]++[4,4,1]).Perm [9,7,5,5,2,1] ∨ ConjugateTable ([6,5,4,2,2,1]++[4,4,1]) [9,7,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x95 : Both (rowsShape [9,7,5,5,2,1]) (six 6 6 5 4 4 4) := by
  have E := six_join (w:=[9,7,5,5,2,1]) sixNode39x94 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x67
  exact E

private theorem sixMotion39x68 : ([9,7,5,5,2,1]++[6,3,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,5,5,2,1]++[6,3,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x50 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x95 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion39x68
  exact E

private theorem sixMotion39x69 : ([6,5,3]++[3,1,1]).Perm [6,4,4,2,2,1] ∨ ConjugateTable ([6,5,3]++[3,1,1]) [6,4,4,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x96 : Both (rowsShape [6,4,4,2,2,1]) (six 4 4 3 3 3 2) := by
  have E := six_join (w:=[6,4,4,2,2,1]) sixNode39x59 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x69
  exact E

private theorem sixMotion39x70 : ([6,4,4,2,2,1]++[5,4,1]).Perm [9,7,5,5,2,1] ∨ ConjugateTable ([6,4,4,2,2,1]++[5,4,1]) [9,7,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x97 : Both (rowsShape [9,7,5,5,2,1]) (six 6 6 5 5 4 3) := by
  have E := six_join (w:=[9,7,5,5,2,1]) sixNode39x96 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x70
  exact E

private theorem sixPath39x51 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x97 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion39x68
  exact E

private theorem sixNode39x98 : Both (rowsShape [9,7,5,5,2,1]) (six 6 6 5 5 5 2) := by
  have E := six_join (w:=[9,7,5,5,2,1]) sixNode39x96 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x70
  exact E

private theorem sixPath39x52 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x98 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion39x68
  exact E

private theorem sixNode39x99 : Both (rowsShape [6,5,4]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion39x46
  exact E

private theorem sixNode39x100 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x99 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x101 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x100 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x53 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x101 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x102 : Both (rowsShape [6,5,4,1]) (six 4 4 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x61
  exact E

private theorem sixNode39x103 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x102 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x62
  exact E

private theorem sixNode39x104 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x103 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x54 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x105 : Both (rowsShape [6,5,5,5,3,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x99 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x106 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x105 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x55 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x71 : ([4,3,1]++[3,3,3]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,1]++[3,3,3]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x107 : Both (rowsShape [6,5,5,1]) (six 4 4 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion39x71
  exact E

private theorem sixMotion39x72 : ([6,5,5,1]++[5,5]).Perm [6,5,5,5,5,1] ∨ ConjugateTable ([6,5,5,1]++[5,5]) [6,5,5,5,5,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x108 : Both (rowsShape [6,5,5,5,5,1]) (six 7 7 6 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x72
  exact E

private theorem sixMotion39x73 : ([6,5,5,5,5,1]++[3,2,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,5,1]++[3,2,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x109 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 7 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x56 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 8 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x109 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x74 : ([3,3,1,1]++[3,3]).Perm [6,4,4] ∨ ConjugateTable ([3,3,1,1]++[3,3]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x110 : Both (rowsShape [6,4,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion39x74
  exact E

private theorem sixMotion39x75 : ([6,4,4]++[4,4,1]).Perm [6,5,5,5,1,1] ∨ ConjugateTable ([6,4,4]++[4,4,1]) [6,5,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x111 : Both (rowsShape [6,5,5,5,1,1]) (six 6 6 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x110 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x75
  exact E

private theorem sixNode39x112 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 7 4 4 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x111 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x57 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 8 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x76 : ([3,3,2]++[3,3]).Perm [5,5,4] ∨ ConjugateTable ([3,3,2]++[3,3]) [5,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x113 : Both (rowsShape [5,5,4]) (six 4 4 3 1 1 1) := by
  have E := six_join (w:=[5,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion39x76
  exact E

private theorem sixMotion39x77 : ([5,5,4]++[5,4,1]).Perm [6,5,5,5,3] ∨ ConjugateTable ([5,5,4]++[5,4,1]) [6,5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x114 : Both (rowsShape [6,5,5,5,3]) (six 6 6 5 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,3]) sixNode39x113 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x77
  exact E

private theorem sixMotion39x78 : ([6,5,5,5,3]++[6,2,1,1]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,5,5,5,3]++[6,2,1,1]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x115 : Both (rowsShape [9,7,6,5,5,2]) (six 8 8 7 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x114 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x78
  exact E

private theorem sixPath39x58 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 8 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x115 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x79 : ([3,3,2,1]++[3,3]).Perm [6,5,4] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x116 : Both (rowsShape [6,5,4]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion39x79
  exact E

private theorem sixNode39x117 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 6 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x116 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x118 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 8 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x117 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x59 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x118 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x80 : ([4,3,2]++[3,3,3]).Perm [6,6,5,1] ∨ ConjugateTable ([4,3,2]++[3,3,3]) [6,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x119 : Both (rowsShape [6,6,5,1]) (six 4 4 4 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x2_2_2_1_1_1 (by decide) sixMotion39x80
  exact E

private theorem sixMotion39x81 : ([6,6,5,1]++[5,5]).Perm [6,5,5,5,5,2] ∨ ConjugateTable ([6,6,5,1]++[5,5]) [6,5,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x120 : Both (rowsShape [6,5,5,5,5,2]) (six 7 7 7 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x119 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x81
  exact E

private theorem sixMotion39x82 : ([6,5,5,5,5,2]++[3,1,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,5,2]++[3,1,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x121 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 8 4 3 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x120 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x60 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x121 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x122 : Both (rowsShape [6,5,5,5,3,1]) (six 6 6 6 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x116 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x123 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 8 4 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x122 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x61 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x83 : ([4,3,1,1]++[3,3]).Perm [6,4,4,1] ∨ ConjugateTable ([4,3,1,1]++[3,3]) [6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x124 : Both (rowsShape [6,4,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion39x83
  exact E

private theorem sixNode39x125 : Both (rowsShape [6,5,5,5,1,1]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x124 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x52
  exact E

private theorem sixNode39x126 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 8 5 2 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x125 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x62 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x126 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x127 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 8 5 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x125 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x63 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x84 : ([4,3,2]++[4,3,3]).Perm [6,6,5,2] ∨ ConjugateTable ([4,3,2]++[4,3,3]) [6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x128 : Both (rowsShape [6,6,5,2]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion39x84
  exact E

private theorem sixMotion39x85 : ([6,6,5,2]++[5,5]).Perm [6,6,5,5,5,2] ∨ ConjugateTable ([6,6,5,2]++[5,5]) [6,6,5,5,5,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x129 : Both (rowsShape [6,6,5,5,5,2]) (six 7 7 7 4 3 1) := by
  have E := six_join (w:=[6,6,5,5,5,2]) sixNode39x128 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x85
  exact E

private theorem sixMotion39x86 : ([6,6,5,5,5,2]++[3,1,1]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,5,5,2]++[3,1,1]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x130 : Both (rowsShape [9,7,6,5,5,2]) (six 8 8 8 5 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x129 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x86
  exact E

private theorem sixPath39x64 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x130 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x87 : ([3,3,2,1]++[4,3]).Perm [6,5,4,1] ∨ ConjugateTable ([3,3,2,1]++[4,3]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x131 : Both (rowsShape [6,5,4,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion39x87
  exact E

private theorem sixNode39x132 : Both (rowsShape [6,5,5,5,2,1]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x131 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x62
  exact E

private theorem sixNode39x133 : Both (rowsShape [9,7,6,5,5,1]) (six 8 8 8 6 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x132 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x65 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x133 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x88 : ([4,3,1,1]++[4,3]).Perm [6,4,4,2] ∨ ConjugateTable ([4,3,1,1]++[4,3]) [6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x134 : Both (rowsShape [6,4,4,2]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[6,4,4,2]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion39x88
  exact E

private theorem sixMotion39x89 : ([6,4,4,2]++[4,4]).Perm [6,6,5,5,1,1] ∨ ConjugateTable ([6,4,4,2]++[4,4]) [6,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x135 : Both (rowsShape [6,6,5,5,1,1]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[6,6,5,5,1,1]) sixNode39x134 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x89
  exact E

private theorem sixMotion39x90 : ([6,6,5,5,1,1]++[5,3,2]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,5,1,1]++[5,3,2]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x136 : Both (rowsShape [9,7,6,5,5,2]) (six 8 8 8 6 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x135 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x90
  exact E

private theorem sixPath39x66 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 7 4 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x136 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x91 : ([4,3,2]++[2,2]).Perm [5,5,2,1] ∨ ConjugateTable ([4,3,2]++[2,2]) [5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x137 : Both (rowsShape [5,5,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion39x91
  exact E

private theorem sixMotion39x92 : ([5,5,2,1]++[4,4]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,5,2,1]++[4,4]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x138 : Both (rowsShape [5,5,4,4,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixNode39x137 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x92
  exact E

private theorem sixMotion39x93 : ([5,5,4,4,2,1]++[5,2,1]).Perm [9,7,5,5,3] ∨ ConjugateTable ([5,5,4,4,2,1]++[5,2,1]) [9,7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x139 : Both (rowsShape [9,7,5,5,3]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x138 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x93
  exact E

private theorem sixPath39x67 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 8 2 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x139 sixAtom6_2_1_1x2_2_2_2_1_1 (by decide) sixMotion39x58
  exact E

private theorem sixMotion39x94 : ([4,3,2]++[4,3,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x140 : Both (rowsShape [6,5,4,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion39x94
  exact E

private theorem sixMotion39x95 : ([6,5,4,2]++[4,4]).Perm [6,6,5,5,2,1] ∨ ConjugateTable ([6,5,4,2]++[4,4]) [6,6,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x141 : Both (rowsShape [6,6,5,5,2,1]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode39x140 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x95
  exact E

private theorem sixNode39x142 : Both (rowsShape [9,7,6,5,5,2]) (six 8 8 8 7 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x141 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x55
  exact E

private theorem sixPath39x68 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 8 3 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x142 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x96 : ([4,3,2,1]++[2,2]).Perm [6,5,2,1] ∨ ConjugateTable ([4,3,2,1]++[2,2]) [6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x143 : Both (rowsShape [6,5,2,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion39x96
  exact E

private theorem sixMotion39x97 : ([6,5,2,1]++[4,4]).Perm [6,5,4,4,2,1] ∨ ConjugateTable ([6,5,2,1]++[4,4]) [6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x144 : Both (rowsShape [6,5,4,4,2,1]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,4,2,1]) sixNode39x143 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x97
  exact E

private theorem sixMotion39x98 : ([6,5,4,4,2,1]++[4,3,1]).Perm [9,7,6,5,2,1] ∨ ConjugateTable ([6,5,4,4,2,1]++[4,3,1]) [9,7,6,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x145 : Both (rowsShape [9,7,6,5,2,1]) (six 7 7 7 7 1 1) := by
  have E := six_join (w:=[9,7,6,5,2,1]) sixNode39x144 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion39x98
  exact E

private theorem sixMotion39x99 : ([9,7,6,5,2,1]++[5,3,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,5,2,1]++[5,3,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x69 : Both (rowsShape (finiteSourceRows 29)) (six 9 9 9 9 2 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x145 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x99
  exact E

private theorem sixMotion39x100 : ([5,4,3]++[4,3,1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([5,4,3]++[4,3,1]) [6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x146 : Both (rowsShape [6,5,5,3,1]) (six 6 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion39x100
  exact E

private theorem sixNode39x147 : Both (rowsShape [6,5,5,3,1,1]) (six 7 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode39x146 sixAtom1x1 (by decide) sixMotion39x8
  exact E

private theorem sixNode39x148 : Both (rowsShape [9,7,6,5,5,1]) (six 9 5 5 5 5 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x147 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x70 : Both (rowsShape (finiteSourceRows 29)) (six 10 6 6 6 6 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x149 : Both (rowsShape [6,5,5,5,3,1]) (six 6 5 4 4 3 3) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x63 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x150 : Both (rowsShape [9,7,6,5,5,1]) (six 9 6 5 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x149 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x71 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x150 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x151 : Both (rowsShape [9,7,6,5,5,1]) (six 9 6 5 5 5 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x67 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x72 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x101 : ([6,5,1]++[5,3,1]).Perm [6,5,5,3,1,1] ∨ ConjugateTable ([6,5,1]++[5,3,1]) [6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x152 : Both (rowsShape [6,5,5,3,1,1]) (six 7 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixAtom6_5_1x5_2_2_1_1_1 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x101
  exact E

private theorem sixNode39x153 : Both (rowsShape [9,7,6,5,5,1]) (six 9 6 6 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x152 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x73 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 7 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x153 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x102 : ([3,3,2,2,1]++[2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,2,1]++[2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x154 : Both (rowsShape [6,5,2]) (six 4 2 2 2 2 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom2x2 (by decide) sixMotion39x102
  exact E

private theorem sixMotion39x103 : ([6,5,2]++[5,5,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,2]++[5,5,1]) [6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x155 : Both (rowsShape [6,5,5,5,2,1]) (six 7 4 4 4 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x154 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion39x103
  exact E

private theorem sixNode39x156 : Both (rowsShape [9,7,6,5,5,1]) (six 9 6 6 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x155 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x74 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 7 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x157 : Both (rowsShape [6,5,5,5,2,1]) (six 7 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x154 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion39x103
  exact E

private theorem sixNode39x158 : Both (rowsShape [9,7,6,5,5,1]) (six 9 6 6 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x157 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x75 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 7 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x159 : Both (rowsShape [5,4,4,3,2,1]) (six 6 3 3 3 2 2) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x29
  exact E

private theorem sixNode39x160 : Both (rowsShape [9,7,6,5,2]) (six 8 5 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x159 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x30
  exact E

private theorem sixPath39x76 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 7 7 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x160 ⟨true,sixAtom5_3_1_1x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x31
  exact E

private theorem sixPath39x77 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 7 7 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x160 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixNode39x161 : Both (rowsShape [9,7,6,5,2]) (six 8 5 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x159 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x30
  exact E

private theorem sixPath39x78 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 7 7 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x161 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixNode39x162 : Both (rowsShape [5,4,4,3,2,1]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x29
  exact E

private theorem sixNode39x163 : Both (rowsShape [9,7,6,5,2]) (six 8 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,2]) sixNode39x162 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x30
  exact E

private theorem sixPath39x79 : Both (rowsShape (finiteSourceRows 29)) (six 10 7 7 7 7 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x163 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x31
  exact E

private theorem sixNode39x164 : Both (rowsShape [6,5,5,5,2,1]) (six 7 5 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x63 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x165 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 5 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x164 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x80 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x165 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x166 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x164 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x81 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x166 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x167 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x67 sixAtom5_2_1x3_2_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x82 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x167 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x168 : Both (rowsShape [6,5,4]) (six 5 3 2 2 2 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion39x46
  exact E

private theorem sixNode39x169 : Both (rowsShape [6,5,5,5,2,1]) (six 7 5 4 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x168 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x170 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x169 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x83 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x171 : Both (rowsShape [6,5,5,5,5,1]) (six 8 6 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x172 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x171 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x84 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x172 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x173 : Both (rowsShape [6,5,5,5,3,1]) (six 7 5 4 4 4 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x168 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x174 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x173 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x85 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x104 : ([4,3,3]++[3,3,1]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,3]++[3,3,1]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x175 : Both (rowsShape [6,5,5,1]) (six 5 3 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion39x104
  exact E

private theorem sixNode39x176 : Both (rowsShape [6,5,5,5,5,1]) (six 8 6 6 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x175 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x177 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 7 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x176 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x86 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x177 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x105 : ([3,3,3,1]++[3,1]).Perm [6,4,4] ∨ ConjugateTable ([3,3,3,1]++[3,1]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x178 : Both (rowsShape [6,4,4]) (six 5 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion39x105
  exact E

private theorem sixNode39x179 : Both (rowsShape [6,5,5,5,1,1]) (six 7 5 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x178 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x75
  exact E

private theorem sixNode39x180 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 7 4 4 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x179 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x87 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x180 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x181 : Both (rowsShape [6,5,5,5,5,2]) (six 8 6 6 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x119 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x81
  exact E

private theorem sixNode39x182 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 7 5 3 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x181 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x88 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x182 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x183 : Both (rowsShape [6,5,5,5,1,1]) (six 7 5 5 3 2 1) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x178 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion39x75
  exact E

private theorem sixNode39x184 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 7 5 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x183 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x89 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x184 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x106 : ([6,4,4]++[4,4,2]).Perm [6,6,5,5,1,1] ∨ ConjugateTable ([6,4,4]++[4,4,2]) [6,6,5,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x185 : Both (rowsShape [6,6,5,5,1,1]) (six 7 5 5 3 3 1) := by
  have E := six_join (w:=[6,6,5,5,1,1]) sixNode39x178 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion39x106
  exact E

private theorem sixNode39x186 : Both (rowsShape [9,7,6,5,5,2]) (six 9 7 7 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x185 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x90
  exact E

private theorem sixPath39x90 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x186 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixNode39x187 : Both (rowsShape [6,4,4,1]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion39x64
  exact E

private theorem sixNode39x188 : Both (rowsShape [6,5,5,5,1,1]) (six 7 5 5 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x187 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x52
  exact E

private theorem sixNode39x189 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 7 6 2 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x188 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x91 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x189 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x190 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 7 6 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x188 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x92 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x190 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x191 : Both (rowsShape [6,6,5,5,5,2]) (six 8 6 6 5 3 1) := by
  have E := six_join (w:=[6,6,5,5,5,2]) sixNode39x128 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x85
  exact E

private theorem sixNode39x192 : Both (rowsShape [9,7,6,5,5,2]) (six 9 7 7 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x191 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x86
  exact E

private theorem sixPath39x93 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x192 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x107 : ([4,3,2,1]++[3,3]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,2,1]++[3,3]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x193 : Both (rowsShape [6,5,4,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion39x107
  exact E

private theorem sixNode39x194 : Both (rowsShape [6,5,5,5,2,1]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x193 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x62
  exact E

private theorem sixNode39x195 : Both (rowsShape [9,7,6,5,5,1]) (six 9 7 7 7 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x194 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x94 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 8 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x195 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x108 : ([3,3,2,1,1]++[2,2]).Perm [7,5,2] ∨ ConjugateTable ([3,3,2,1,1]++[2,2]) [7,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x196 : Both (rowsShape [7,5,2]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[7,5,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion39x108
  exact E

private theorem sixMotion39x109 : ([7,5,2]++[4,3,3]).Perm [6,6,5,3,2,1,1] ∨ ConjugateTable ([7,5,2]++[4,3,3]) [6,6,5,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x197 : Both (rowsShape [6,6,5,3,2,1,1]) (six 5 5 5 5 3 1) := by
  have E := six_join (w:=[6,6,5,3,2,1,1]) sixNode39x196 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion39x109
  exact E

private theorem sixMotion39x110 : ([6,6,5,3,2,1,1]++[5,5]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,3,2,1,1]++[5,5]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x198 : Both (rowsShape [9,7,6,5,5,2]) (six 9 7 7 7 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x197 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x110
  exact E

private theorem sixPath39x95 : Both (rowsShape (finiteSourceRows 29)) (six 10 8 8 8 4 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x198 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixNode39x199 : Both (rowsShape [9,7,5,5,2,1]) (six 7 6 4 4 4 4) := by
  have E := six_join (w:=[9,7,5,5,2,1]) sixNode39x94 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion39x67
  exact E

private theorem sixPath39x96 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x199 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion39x68
  exact E

private theorem sixNode39x200 : Both (rowsShape [6,5,5,5,2,1]) (six 7 6 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x63 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x201 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x200 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x97 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x202 : Both (rowsShape [6,5,5,5,1,1]) (six 7 6 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x69 sixAtom4_4x3_3_1_1 (by decide) sixMotion39x52
  exact E

private theorem sixNode39x203 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x202 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x98 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x203 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x204 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x105 sixAtom5_2_1x3_2_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x99 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x204 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x205 : Both (rowsShape [6,5,5,1]) (six 5 4 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion39x104
  exact E

private theorem sixNode39x206 : Both (rowsShape [6,5,5,5,5,1]) (six 8 7 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x207 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x100 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x207 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x208 : Both (rowsShape [6,5,5,5,3]) (six 7 6 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,3]) sixNode39x113 ⟨true,sixAtom5_4_1x3_2_2_1_1_1 true⟩ (by decide) sixMotion39x77
  exact E

private theorem sixMotion39x111 : ([6,5,5,5,3]++[5,2,1,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,3]++[5,2,1,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x209 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 7 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x208 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion39x111
  exact E

private theorem sixPath39x101 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 8 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x112 : ([3,3,3,1]++[3,3]).Perm [6,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3]) [6,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x210 : Both (rowsShape [6,5,5]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion39x112
  exact E

private theorem sixMotion39x113 : ([6,5,5]++[5,2,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,5,5]++[5,2,1]) [6,5,5,5,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x211 : Both (rowsShape [6,5,5,5,2,1]) (six 7 6 6 2 2 1) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x210 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion39x113
  exact E

private theorem sixNode39x212 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 8 3 3 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x211 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x102 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x213 : Both (rowsShape [6,5,5,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion39x104
  exact E

private theorem sixNode39x214 : Both (rowsShape [6,5,5,5,5,1]) (six 8 7 7 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x213 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x215 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 8 4 2 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x214 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x103 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x215 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x114 : ([4,3,3]++[4,3,1]).Perm [6,5,5,2] ∨ ConjugateTable ([4,3,3]++[4,3,1]) [6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x216 : Both (rowsShape [6,5,5,2]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[6,5,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion39x114
  exact E

private theorem sixMotion39x115 : ([6,5,5,2]++[5,5]).Perm [6,5,5,5,5,2] ∨ ConjugateTable ([6,5,5,2]++[5,5]) [6,5,5,5,5,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x217 : Both (rowsShape [6,5,5,5,5,2]) (six 8 7 7 3 2 1) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x216 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x115
  exact E

private theorem sixNode39x218 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 8 4 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x217 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x104 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x218 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x116 : ([6,5,5]++[4,4,2]).Perm [6,6,5,5,3,1] ∨ ConjugateTable ([6,5,5]++[4,4,2]) [6,6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x219 : Both (rowsShape [6,6,5,5,3,1]) (six 7 6 6 3 3 1) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode39x210 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion39x116
  exact E

private theorem sixMotion39x117 : ([6,6,5,5,3,1]++[5,2,1]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,5,3,1]++[5,2,1]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x220 : Both (rowsShape [9,7,6,5,5,2]) (six 9 8 8 4 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x219 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion39x117
  exact E

private theorem sixPath39x105 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x220 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixNode39x221 : Both (rowsShape [6,5,5,2]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion39x114
  exact E

private theorem sixNode39x222 : Both (rowsShape [6,5,5,5,5,2]) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x221 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x115
  exact E

private theorem sixNode39x223 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 8 5 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x222 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x106 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x223 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x118 : ([4,3,3]++[4,3,2]).Perm [6,6,5,2] ∨ ConjugateTable ([4,3,3]++[4,3,2]) [6,6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x224 : Both (rowsShape [6,6,5,2]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion39x118
  exact E

private theorem sixNode39x225 : Both (rowsShape [6,6,5,5,5,2]) (six 8 7 7 4 2 1) := by
  have E := six_join (w:=[6,6,5,5,5,2]) sixNode39x224 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x85
  exact E

private theorem sixNode39x226 : Both (rowsShape [9,7,6,5,5,2]) (six 9 8 8 5 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x225 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x86
  exact E

private theorem sixPath39x107 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x226 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x119 : ([6,5,5,1]++[4,4]).Perm [6,5,5,5,3,1] ∨ ConjugateTable ([6,5,5,1]++[4,4]) [6,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x227 : Both (rowsShape [6,5,5,5,3,1]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x213 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x119
  exact E

private theorem sixNode39x228 : Both (rowsShape [9,7,6,5,5,1]) (six 9 8 8 6 1 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x227 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x108 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x228 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x120 : ([4,3,3]++[4,3]).Perm [5,5,5,2] ∨ ConjugateTable ([4,3,3]++[4,3]) [5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x229 : Both (rowsShape [5,5,5,2]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[5,5,5,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion39x120
  exact E

private theorem sixMotion39x121 : ([5,5,5,2]++[4,4]).Perm [6,6,5,5,3] ∨ ConjugateTable ([5,5,5,2]++[4,4]) [6,6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x230 : Both (rowsShape [6,6,5,5,3]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[6,6,5,5,3]) sixNode39x229 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x121
  exact E

private theorem sixMotion39x122 : ([6,6,5,5,3]++[5,2,1,1]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,5,3]++[5,2,1,1]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x231 : Both (rowsShape [9,7,6,5,5,2]) (six 9 8 8 6 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x230 sixAtom5_2_1_1x2_2_2_2_1 (by decide) sixMotion39x122
  exact E

private theorem sixPath39x109 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 7 3 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x231 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x123 : ([6,5,5,2]++[4,4]).Perm [6,6,5,5,3,1] ∨ ConjugateTable ([6,5,5,2]++[4,4]) [6,6,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x232 : Both (rowsShape [6,6,5,5,3,1]) (six 7 6 6 5 1 1) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode39x221 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x123
  exact E

private theorem sixNode39x233 : Both (rowsShape [9,7,6,5,5,2]) (six 9 8 8 7 1 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x232 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x117
  exact E

private theorem sixPath39x110 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 8 2 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x233 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x124 : ([4,3,2,1]++[3,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x234 : Both (rowsShape [6,5,3,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion39x124
  exact E

private theorem sixMotion39x125 : ([6,5,3,1]++[4,4]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,3,1]++[4,4]) [6,5,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x235 : Both (rowsShape [6,5,5,4,2,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode39x234 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x125
  exact E

private theorem sixMotion39x126 : ([6,5,5,4,2,1]++[4,3,1]).Perm [9,7,6,5,3,1] ∨ ConjugateTable ([6,5,5,4,2,1]++[4,3,1]) [9,7,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x236 : Both (rowsShape [9,7,6,5,3,1]) (six 8 7 7 7 1 1) := by
  have E := six_join (w:=[9,7,6,5,3,1]) sixNode39x235 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion39x126
  exact E

private theorem sixMotion39x127 : ([9,7,6,5,3,1]++[5,2,1]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,5,3,1]++[5,2,1]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x111 : Both (rowsShape (finiteSourceRows 29)) (six 10 9 9 9 1 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x236 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x127
  exact E

private theorem sixNode39x237 : Both (rowsShape [9,7,5,5,2,1]) (six 7 7 4 4 4 3) := by
  have E := six_join (w:=[9,7,5,5,2,1]) sixNode39x96 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion39x70
  exact E

private theorem sixPath39x112 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x237 sixAtom6_3_1x3_3_1_1_1_1 (by decide) sixMotion39x68
  exact E

private theorem sixNode39x238 : Both (rowsShape [6,4,4]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion39x105
  exact E

private theorem sixNode39x239 : Both (rowsShape [6,5,5,5,1,1]) (six 7 7 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x238 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x75
  exact E

private theorem sixNode39x240 : Both (rowsShape [9,7,6,5,5,1]) (six 9 9 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x239 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x113 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x240 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x241 : Both (rowsShape [6,5,5,5,5,1]) (six 8 8 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x4_4_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x242 : Both (rowsShape [9,7,6,5,5,1]) (six 9 9 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x241 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x114 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x242 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x243 : Both (rowsShape [6,5,5,5,5,2]) (six 8 8 6 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x119 sixAtom5_5x4_4_2 (by decide) sixMotion39x81
  exact E

private theorem sixNode39x244 : Both (rowsShape [9,7,6,5,5,1]) (six 9 9 7 3 3 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x243 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x115 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 8 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x244 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x245 : Both (rowsShape [6,6,5,5,5,2]) (six 8 8 6 3 3 1) := by
  have E := six_join (w:=[6,6,5,5,5,2]) sixNode39x128 sixAtom5_5x4_4_2 (by decide) sixMotion39x85
  exact E

private theorem sixNode39x246 : Both (rowsShape [9,7,6,5,5,2]) (six 9 9 7 4 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x245 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x86
  exact E

private theorem sixPath39x116 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 8 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x246 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x128 : ([5,5,4]++[5,4]).Perm [5,5,5,5,3] ∨ ConjugateTable ([5,5,4]++[5,4]) [5,5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x247 : Both (rowsShape [5,5,5,5,3]) (six 7 7 6 1 1 1) := by
  have E := six_join (w:=[5,5,5,5,3]) sixNode39x113 sixAtom5_4x3_3_3 (by decide) sixMotion39x128
  exact E

private theorem sixMotion39x129 : ([5,5,5,5,3]++[6,2,1,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([5,5,5,5,3]++[6,2,1,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x248 : Both (rowsShape [9,7,6,5,5,1]) (six 9 9 8 3 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x247 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x129
  exact E

private theorem sixPath39x117 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 9 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x248 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x130 : ([4,3,2]++[3,3]).Perm [5,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3]) [5,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x249 : Both (rowsShape [5,5,4,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,5,4,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion39x130
  exact E

private theorem sixMotion39x131 : ([5,5,4,1]++[5,4]).Perm [6,5,5,5,3] ∨ ConjugateTable ([5,5,4,1]++[5,4]) [6,5,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x250 : Both (rowsShape [6,5,5,5,3]) (six 7 7 7 1 1 1) := by
  have E := six_join (w:=[6,5,5,5,3]) sixNode39x249 sixAtom5_4x3_3_3 (by decide) sixMotion39x131
  exact E

private theorem sixNode39x251 : Both (rowsShape [9,7,6,5,5,1]) (six 9 9 9 2 2 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x250 ⟨true,sixAtom5_2_1_1x2_2_2_1_1_1 true⟩ (by decide) sixMotion39x111
  exact E

private theorem sixPath39x118 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 10 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x251 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x252 : Both (rowsShape [6,6,5,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion39x80
  exact E

private theorem sixNode39x253 : Both (rowsShape [6,5,5,5,5,2]) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x252 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x81
  exact E

private theorem sixNode39x254 : Both (rowsShape [9,7,6,5,5,1]) (six 9 9 9 3 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x253 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x119 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 10 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x254 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x255 : Both (rowsShape [9,7,6,5,5,2]) (six 9 9 9 3 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x250 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x78
  exact E

private theorem sixPath39x120 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 10 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x255 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x132 : ([4,3,2]++[3,2,1]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,2]++[3,2,1]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x256 : Both (rowsShape [6,5,3,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion39x132
  exact E

private theorem sixMotion39x133 : ([6,5,3,1]++[5,5]).Perm [6,5,5,5,3,1] ∨ ConjugateTable ([6,5,3,1]++[5,5]) [6,5,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x257 : Both (rowsShape [6,5,5,5,3,1]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x256 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x133
  exact E

private theorem sixNode39x258 : Both (rowsShape [9,7,6,5,5,1]) (six 9 9 9 4 1 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x257 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x121 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 10 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x258 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x259 : Both (rowsShape [6,6,5,2]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_3_3x3_3_3_1 (by decide) sixMotion39x84
  exact E

private theorem sixNode39x260 : Both (rowsShape [6,6,5,5,5,2]) (six 8 8 8 3 1 1) := by
  have E := six_join (w:=[6,6,5,5,5,2]) sixNode39x259 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x85
  exact E

private theorem sixNode39x261 : Both (rowsShape [9,7,6,5,5,2]) (six 9 9 9 4 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x260 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x86
  exact E

private theorem sixPath39x122 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 10 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x261 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x134 : ([4,3,2]++[3,2,2]).Perm [6,6,3,1] ∨ ConjugateTable ([4,3,2]++[3,2,2]) [6,6,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x262 : Both (rowsShape [6,6,3,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[6,6,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_2_2x2_2_2_1 (by decide) sixMotion39x134
  exact E

private theorem sixMotion39x135 : ([6,6,3,1]++[5,5]).Perm [6,6,5,5,3,1] ∨ ConjugateTable ([6,6,3,1]++[5,5]) [6,6,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x263 : Both (rowsShape [6,6,5,5,3,1]) (six 7 7 7 3 1 1) := by
  have E := six_join (w:=[6,6,5,5,3,1]) sixNode39x262 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x135
  exact E

private theorem sixNode39x264 : Both (rowsShape [9,7,6,5,5,2]) (six 9 9 9 5 1 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x263 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x117
  exact E

private theorem sixPath39x123 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 10 6 2 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x264 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixMotion39x136 : ([6,5,4]++[5,2,1]).Perm [6,5,5,4,2,1] ∨ ConjugateTable ([6,5,4]++[5,2,1]) [6,5,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x265 : Both (rowsShape [6,5,5,4,2,1]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,5,4,2,1]) sixNode39x116 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x136
  exact E

private theorem sixNode39x266 : Both (rowsShape [9,7,6,5,3,1]) (six 8 8 8 5 1 1) := by
  have E := six_join (w:=[9,7,6,5,3,1]) sixNode39x265 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion39x126
  exact E

private theorem sixPath39x124 : Both (rowsShape (finiteSourceRows 29)) (six 10 10 10 7 1 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x266 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x127
  exact E

private theorem sixMotion39x137 : ([4,4,3]++[4,3,1]).Perm [6,5,5,3] ∨ ConjugateTable ([4,4,3]++[4,3,1]) [6,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x267 : Both (rowsShape [6,5,5,3]) (six 6 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_3_1x3_1_1_1_1_1 (by decide) sixMotion39x137
  exact E

private theorem sixMotion39x138 : ([6,5,5,3]++[1]).Perm [6,5,5,3,1] ∨ ConjugateTable ([6,5,5,3]++[1]) [6,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x268 : Both (rowsShape [6,5,5,3,1]) (six 7 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1]) sixNode39x267 sixAtom1x1 (by decide) sixMotion39x138
  exact E

private theorem sixNode39x269 : Both (rowsShape [6,5,5,3,1,1]) (six 8 3 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,3,1,1]) sixNode39x268 sixAtom1x1 (by decide) sixMotion39x8
  exact E

private theorem sixNode39x270 : Both (rowsShape [9,7,6,5,5,1]) (six 10 5 5 5 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x269 sixAtom5_5_2x2_2_2_2_2_2 (by decide) sixMotion39x9
  exact E

private theorem sixPath39x125 : Both (rowsShape (finiteSourceRows 29)) (six 11 6 6 6 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x270 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x139 : ([5,4,2]++[5,4,1]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[5,4,1]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x271 : Both (rowsShape [5,5,4,4,2,1]) (six 7 3 3 3 3 2) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_1x5_1_1_1_1_1 (by decide) sixMotion39x139
  exact E

private theorem sixMotion39x140 : ([5,5,4,4,2,1]++[4,2,1]).Perm [9,7,5,5,2] ∨ ConjugateTable ([5,5,4,4,2,1]++[4,2,1]) [9,7,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x272 : Both (rowsShape [9,7,5,5,2]) (six 9 4 4 4 4 3) := by
  have E := six_join (w:=[9,7,5,5,2]) sixNode39x271 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion39x140
  exact E

private theorem sixPath39x126 : Both (rowsShape (finiteSourceRows 29)) (six 11 6 6 6 6 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x272 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x16
  exact E

private theorem sixNode39x273 : Both (rowsShape [6,5,5,5,2,1]) (six 8 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x63 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x274 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 5 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x273 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x127 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x274 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x275 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x273 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x128 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x275 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x276 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x173 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x129 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x276 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x141 : ([3,3,3,1]++[3]).Perm [5,4,4] ∨ ConjugateTable ([3,3,3,1]++[3]) [5,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x277 : Both (rowsShape [5,4,4]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[5,4,4]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion39x141
  exact E

private theorem sixMotion39x142 : ([5,4,4]++[4,4,1]).Perm [6,5,5,5,1] ∨ ConjugateTable ([5,4,4]++[4,4,1]) [6,5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x278 : Both (rowsShape [6,5,5,5,1]) (six 8 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1]) sixNode39x277 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x142
  exact E

private theorem sixMotion39x143 : ([6,5,5,5,1]++[5,3,2,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,1]++[5,3,2,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x279 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 6 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x278 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x143
  exact E

private theorem sixPath39x130 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 7 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x279 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x280 : Both (rowsShape [6,5,5,5,5,1]) (six 9 5 5 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x175 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x281 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 6 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x280 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x131 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 7 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x281 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x144 : ([5,4,4]++[5,4,1]).Perm [6,5,5,5,2] ∨ ConjugateTable ([5,4,4]++[5,4,1]) [6,5,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x282 : Both (rowsShape [6,5,5,5,2]) (six 8 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode39x277 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x144
  exact E

private theorem sixMotion39x145 : ([6,5,5,5,2]++[5,3,1,1]).Perm [9,7,6,5,5,1] ∨ ConjugateTable ([6,5,5,5,2]++[5,3,1,1]) [9,7,6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x283 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 6 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x282 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x145
  exact E

private theorem sixPath39x132 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 7 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x283 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x284 : Both (rowsShape [6,5,5,5,2]) (six 8 4 4 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode39x277 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x144
  exact E

private theorem sixNode39x285 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 6 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x284 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x145
  exact E

private theorem sixPath39x133 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 7 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x285 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x146 : ([4,3,2]++[3,3,1]).Perm [6,5,4,1] ∨ ConjugateTable ([4,3,2]++[3,3,1]) [6,5,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x286 : Both (rowsShape [6,5,4,1]) (six 6 2 2 2 2 2) := by
  have E := six_join (w:=[6,5,4,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion39x146
  exact E

private theorem sixNode39x287 : Both (rowsShape [6,5,5,5,2,1]) (six 8 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x286 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x62
  exact E

private theorem sixNode39x288 : Both (rowsShape [9,7,6,5,5,1]) (six 10 6 6 6 3 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x287 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x134 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 7 7 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x288 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x147 : ([3,3,2,1,1]++[3]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2,1,1]++[3]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x289 : Both (rowsShape [6,4,3]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion39x147
  exact E

private theorem sixMotion39x148 : ([6,4,3]++[4,1,1]).Perm [6,4,4,3,1,1] ∨ ConjugateTable ([6,4,3]++[4,1,1]) [6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x290 : Both (rowsShape [6,4,4,3,1,1]) (six 7 3 3 3 2 1) := by
  have E := six_join (w:=[6,4,4,3,1,1]) sixNode39x289 sixAtom4_1_1x2_1_1_1_1 (by decide) sixMotion39x148
  exact E

private theorem sixMotion39x149 : ([6,4,4,3,1,1]++[4,4,2]).Perm [9,7,6,5,1,1] ∨ ConjugateTable ([6,4,4,3,1,1]++[4,4,2]) [9,7,6,5,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x291 : Both (rowsShape [9,7,6,5,1,1]) (six 9 5 5 5 3 2) := by
  have E := six_join (w:=[9,7,6,5,1,1]) sixNode39x290 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion39x149
  exact E

private theorem sixMotion39x150 : ([9,7,6,5,1,1]++[5,3,2]).Perm (finiteSourceRows 29) ∨ ConjugateTable ([9,7,6,5,1,1]++[5,3,2]) (finiteSourceRows 29) :=
  by decide +kernel

private theorem sixPath39x135 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 7 7 5 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x291 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x150
  exact E

private theorem sixNode39x292 : Both (rowsShape [9,7,6,5,1,1]) (six 9 5 5 5 4 1) := by
  have E := six_join (w:=[9,7,6,5,1,1]) sixNode39x290 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion39x149
  exact E

private theorem sixPath39x136 : Both (rowsShape (finiteSourceRows 29)) (six 11 7 7 7 6 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x292 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x150
  exact E

private theorem sixNode39x293 : Both (rowsShape [9,7,6,5,5,1]) (six 10 7 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x164 ⟨true,sixAtom5_3_1x3_2_1_1_1_1 true⟩ (by decide) sixMotion39x48
  exact E

private theorem sixPath39x137 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x293 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x294 : Both (rowsShape [6,5,5,5,2,1]) (six 8 5 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x168 sixAtom4_4_1x3_2_1_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x295 : Both (rowsShape [9,7,6,5,5,1]) (six 10 7 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x294 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x138 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x295 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x296 : Both (rowsShape [6,5,5,5,5,1]) (six 9 6 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x297 : Both (rowsShape [9,7,6,5,5,1]) (six 10 7 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x296 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x139 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x297 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x298 : Both (rowsShape [5,4,4]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[5,4,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion39x141
  exact E

private theorem sixNode39x299 : Both (rowsShape [6,5,5,5,2]) (six 8 5 3 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode39x298 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x144
  exact E

private theorem sixNode39x300 : Both (rowsShape [9,7,6,5,5,1]) (six 10 7 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x299 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x145
  exact E

private theorem sixPath39x140 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x300 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x301 : Both (rowsShape [6,5,5,1]) (six 6 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion39x104
  exact E

private theorem sixNode39x302 : Both (rowsShape [6,5,5,5,5,1]) (six 9 6 5 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x301 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x303 : Both (rowsShape [9,7,6,5,5,1]) (six 10 7 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x141 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x303 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x304 : Both (rowsShape [6,5,4]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion39x79
  exact E

private theorem sixNode39x305 : Both (rowsShape [6,5,5,5,2,1]) (six 8 5 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x304 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x306 : Both (rowsShape [9,7,6,5,5,1]) (six 10 7 7 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x305 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x142 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 8 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x306 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x151 : ([6,5,4,1]++[5,4]).Perm [6,5,5,5,3,1] ∨ ConjugateTable ([6,5,4,1]++[5,4]) [6,5,5,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x307 : Both (rowsShape [6,5,5,5,3,1]) (six 8 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x193 sixAtom5_4x3_2_2_2 (by decide) sixMotion39x151
  exact E

private theorem sixNode39x308 : Both (rowsShape [9,7,6,5,5,1]) (six 10 7 7 7 1 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x307 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x143 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 8 8 2 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x308 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x309 : Both (rowsShape [6,5,4,2]) (six 6 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion39x94
  exact E

private theorem sixNode39x310 : Both (rowsShape [6,6,5,5,2,1]) (six 8 5 5 5 1 1) := by
  have E := six_join (w:=[6,6,5,5,2,1]) sixNode39x309 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x95
  exact E

private theorem sixNode39x311 : Both (rowsShape [9,7,6,5,5,2]) (six 10 7 7 7 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x310 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion39x55
  exact E

private theorem sixPath39x144 : Both (rowsShape (finiteSourceRows 29)) (six 11 8 8 8 3 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x311 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixNode39x312 : Both (rowsShape [9,7,6,5,5,1]) (six 10 8 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x164 sixAtom5_3_1x3_3_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x145 : Both (rowsShape (finiteSourceRows 29)) (six 11 9 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x312 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x313 : Both (rowsShape [6,5,5,5,5,1]) (six 9 7 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x5_3_1_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x314 : Both (rowsShape [9,7,6,5,5,1]) (six 10 8 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x313 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x146 : Both (rowsShape (finiteSourceRows 29)) (six 11 9 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x314 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x315 : Both (rowsShape [6,5,5,5,5,1]) (six 9 7 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x175 sixAtom5_5x4_4_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x316 : Both (rowsShape [9,7,6,5,5,1]) (six 10 8 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x315 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x147 : Both (rowsShape (finiteSourceRows 29)) (six 11 9 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x316 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x152 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x317 : Both (rowsShape [4,3,3,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion39x152
  exact E

private theorem sixMotion39x153 : ([4,3,3,1]++[3,3]).Perm [6,5,5,1] ∨ ConjugateTable ([4,3,3,1]++[3,3]) [6,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x318 : Both (rowsShape [6,5,5,1]) (six 6 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,5,1]) sixNode39x317 sixAtom3_3x2_2_2 (by decide) sixMotion39x153
  exact E

private theorem sixNode39x319 : Both (rowsShape [6,5,5,5,5,1]) (six 9 7 7 2 1 1) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x318 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x320 : Both (rowsShape [9,7,6,5,5,1]) (six 10 8 8 3 2 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x319 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x148 : Both (rowsShape (finiteSourceRows 29)) (six 11 9 9 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x320 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x321 : Both (rowsShape [6,5,5,5,1,1]) (six 8 6 6 1 1 1) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x178 sixAtom4_4_1x3_3_3 (by decide) sixMotion39x75
  exact E

private theorem sixNode39x322 : Both (rowsShape [9,7,6,5,5,1]) (six 10 8 8 3 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x321 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x149 : Both (rowsShape (finiteSourceRows 29)) (six 11 9 9 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x322 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x154 : ([4,3,3,1]++[4,3]).Perm [6,5,5,2] ∨ ConjugateTable ([4,3,3,1]++[4,3]) [6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x323 : Both (rowsShape [6,5,5,2]) (six 6 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,5,2]) sixNode39x317 sixAtom4_3x2_2_2_1 (by decide) sixMotion39x154
  exact E

private theorem sixNode39x324 : Both (rowsShape [6,5,5,5,5,2]) (six 9 7 7 3 1 1) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x323 sixAtom5_5x3_3_3_1 (by decide) sixMotion39x115
  exact E

private theorem sixNode39x325 : Both (rowsShape [9,7,6,5,5,1]) (six 10 8 8 4 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x324 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x150 : Both (rowsShape (finiteSourceRows 29)) (six 11 9 9 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x325 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x326 : Both (rowsShape [6,5,5,5,1,1]) (six 8 7 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x69 sixAtom4_4x4_4 (by decide) sixMotion39x52
  exact E

private theorem sixNode39x327 : Both (rowsShape [9,7,6,5,5,1]) (six 10 9 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x326 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x151 : Both (rowsShape (finiteSourceRows 29)) (six 11 10 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x327 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x328 : Both (rowsShape [6,5,5,5,5,1]) (six 9 8 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x4_4_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x329 : Both (rowsShape [9,7,6,5,5,1]) (six 10 9 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x328 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x152 : Both (rowsShape (finiteSourceRows 29)) (six 11 10 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x329 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x155 : ([6,5,5]++[5,3,1]).Perm [6,5,5,5,3,1] ∨ ConjugateTable ([6,5,5]++[5,3,1]) [6,5,5,5,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x330 : Both (rowsShape [6,5,5,5,3,1]) (six 8 7 7 1 1 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x210 sixAtom5_3_1x3_3_3 (by decide) sixMotion39x155
  exact E

private theorem sixNode39x331 : Both (rowsShape [9,7,6,5,5,1]) (six 10 9 9 2 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x330 sixAtom5_2_1x2_2_2_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x153 : Both (rowsShape (finiteSourceRows 29)) (six 11 10 10 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x331 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x156 : ([6,4,4]++[5,4,1]).Perm [6,5,5,5,2,1] ∨ ConjugateTable ([6,4,4]++[5,4,1]) [6,5,5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x332 : Both (rowsShape [6,5,5,5,2,1]) (six 8 8 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x238 sixAtom5_4_1x3_3_1_1_1_1 (by decide) sixMotion39x156
  exact E

private theorem sixNode39x333 : Both (rowsShape [9,7,6,5,5,1]) (six 10 10 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x332 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x154 : Both (rowsShape (finiteSourceRows 29)) (six 11 11 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x333 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x334 : Both (rowsShape [6,5,5,5,5,2]) (six 9 9 7 1 1 1) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x252 sixAtom5_5x4_4_2 (by decide) sixMotion39x81
  exact E

private theorem sixNode39x335 : Both (rowsShape [9,7,6,5,5,1]) (six 10 10 8 2 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x334 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x155 : Both (rowsShape (finiteSourceRows 29)) (six 11 11 9 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x335 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x157 : ([5,4,1]++[4,4,4]).Perm [6,5,5,5,1] ∨ ConjugateTable ([5,4,1]++[4,4,4]) [6,5,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x336 : Both (rowsShape [6,5,5,5,1]) (six 5 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,1]) sixAtom5_4_1x3_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion39x157
  exact E

private theorem sixMotion39x158 : ([6,5,5,5,1]++[5]).Perm [6,5,5,5,5,1] ∨ ConjugateTable ([6,5,5,5,1]++[5]) [6,5,5,5,5,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x337 : Both (rowsShape [6,5,5,5,5,1]) (six 10 4 4 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x336 sixAtom5x5 (by decide) sixMotion39x158
  exact E

private theorem sixNode39x338 : Both (rowsShape [9,7,6,5,5,1]) (six 11 5 5 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x337 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x156 : Both (rowsShape (finiteSourceRows 29)) (six 12 6 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x159 : ([3,3,2,2,1]++[3]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2,2,1]++[3]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x339 : Both (rowsShape [6,5,3]) (six 5 2 2 2 2 1) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom3x3 (by decide) sixMotion39x159
  exact E

private theorem sixMotion39x160 : ([6,5,3]++[5,2,1]).Perm [6,5,5,3,2,1] ∨ ConjugateTable ([6,5,3]++[5,2,1]) [6,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x340 : Both (rowsShape [6,5,5,3,2,1]) (six 8 3 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,3,2,1]) sixNode39x339 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x160
  exact E

private theorem sixNode39x341 : Both (rowsShape [9,7,6,5,5,1]) (six 11 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x340 sixAtom5_5_1x3_2_2_2_1_1 (by decide) sixMotion39x45
  exact E

private theorem sixPath39x157 : Both (rowsShape (finiteSourceRows 29)) (six 12 6 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x341 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x342 : Both (rowsShape [9,7,6,5,5,1]) (six 11 5 5 5 5 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x340 sixAtom5_5_1x3_2_2_2_2 (by decide) sixMotion39x45
  exact E

private theorem sixPath39x158 : Both (rowsShape (finiteSourceRows 29)) (six 12 6 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x342 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x343 : Both (rowsShape [9,7,6,5,5,1]) (six 11 6 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x273 ⟨true,sixAtom5_3_1x3_2_1_1_1_1 true⟩ (by decide) sixMotion39x48
  exact E

private theorem sixPath39x159 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x343 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x344 : Both (rowsShape [6,5,5,5,2,1]) (six 9 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,2,1]) sixNode39x168 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion39x47
  exact E

private theorem sixNode39x345 : Both (rowsShape [9,7,6,5,5,1]) (six 11 6 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x344 sixAtom5_3_1x2_2_2_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x160 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x345 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x346 : Both (rowsShape [6,5,5,5,5,1]) (six 10 5 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x301 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x347 : Both (rowsShape [9,7,6,5,5,1]) (six 11 6 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x346 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x161 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x347 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x348 : Both (rowsShape [5,4,4]) (six 7 2 1 1 1 1) := by
  have E := six_join (w:=[5,4,4]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion39x141
  exact E

private theorem sixNode39x349 : Both (rowsShape [6,5,5,5,2]) (six 9 4 3 3 3 1) := by
  have E := six_join (w:=[6,5,5,5,2]) sixNode39x348 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x144
  exact E

private theorem sixNode39x350 : Both (rowsShape [9,7,6,5,5,1]) (six 11 6 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x349 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x145
  exact E

private theorem sixPath39x162 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x350 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x161 : ([3,3,3,1]++[3]).Perm [3,3,3,3,1] ∨ ConjugateTable ([3,3,3,1]++[3]) [3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x351 : Both (rowsShape [3,3,3,3,1]) (six 6 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3x3 (by decide) sixMotion39x161
  exact E

private theorem sixMotion39x162 : ([3,3,3,3,1]++[1]).Perm [6,4,4] ∨ ConjugateTable ([3,3,3,3,1]++[1]) [6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x352 : Both (rowsShape [6,4,4]) (six 7 2 2 1 1 1) := by
  have E := six_join (w:=[6,4,4]) sixNode39x351 sixAtom1x1 (by decide) sixMotion39x162
  exact E

private theorem sixNode39x353 : Both (rowsShape [6,5,5,5,1,1]) (six 9 4 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x352 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x75
  exact E

private theorem sixNode39x354 : Both (rowsShape [9,7,6,5,5,1]) (six 11 6 6 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x353 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x163 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 7 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x354 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x355 : Both (rowsShape [6,4,4,1]) (six 7 2 2 2 1 1) := by
  have E := six_join (w:=[6,4,4,1]) sixAtom4_3_1_1x4_1_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion39x83
  exact E

private theorem sixNode39x356 : Both (rowsShape [6,5,5,5,1,1]) (six 9 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,5,5,1,1]) sixNode39x355 sixAtom4_4x2_2_2_2 (by decide) sixMotion39x52
  exact E

private theorem sixNode39x357 : Both (rowsShape [9,7,6,5,5,1]) (six 11 6 6 6 2 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x356 ⟨true,sixAtom5_3_2x2_2_2_2_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x164 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 7 7 3 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x357 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x358 : Both (rowsShape [9,7,6,5,5,1]) (six 11 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x356 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion39x53
  exact E

private theorem sixPath39x165 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 7 7 4 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x358 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x359 : Both (rowsShape [6,6,5,2]) (six 6 3 3 3 3 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion39x84
  exact E

private theorem sixNode39x360 : Both (rowsShape [6,6,5,5,5,2]) (six 10 5 5 5 3 1) := by
  have E := six_join (w:=[6,6,5,5,5,2]) sixNode39x359 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x85
  exact E

private theorem sixNode39x361 : Both (rowsShape [9,7,6,5,5,2]) (six 11 6 6 6 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x360 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x86
  exact E

private theorem sixPath39x166 : Both (rowsShape (finiteSourceRows 29)) (six 12 7 7 7 5 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x361 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixNode39x362 : Both (rowsShape [9,7,6,5,5,1]) (six 11 7 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x273 sixAtom5_3_1x3_3_1_1_1 (by decide) sixMotion39x48
  exact E

private theorem sixPath39x167 : Both (rowsShape (finiteSourceRows 29)) (six 12 8 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x362 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x363 : Both (rowsShape [6,5,5,5,5,1]) (six 10 6 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x175 sixAtom5_5x5_3_1_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x364 : Both (rowsShape [9,7,6,5,5,1]) (six 11 7 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x363 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x168 : Both (rowsShape (finiteSourceRows 29)) (six 12 8 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x364 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x365 : Both (rowsShape [6,5,5,5,5,1]) (six 10 6 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x6_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x366 : Both (rowsShape [9,7,6,5,5,1]) (six 11 7 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x365 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x169 : Both (rowsShape (finiteSourceRows 29)) (six 12 8 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x366 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x367 : Both (rowsShape [6,5,5,5,5,1]) (six 10 7 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x5_3_1_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x368 : Both (rowsShape [9,7,6,5,5,1]) (six 11 8 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x367 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x170 : Both (rowsShape (finiteSourceRows 29)) (six 12 9 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x368 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x369 : Both (rowsShape [6,5,5,5,5,1]) (six 10 7 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x301 sixAtom5_5x4_4_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x370 : Both (rowsShape [9,7,6,5,5,1]) (six 11 8 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x369 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x171 : Both (rowsShape (finiteSourceRows 29)) (six 12 9 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x370 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x371 : Both (rowsShape [6,5,5,5,5,1]) (six 10 8 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x6_4 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x372 : Both (rowsShape [9,7,6,5,5,1]) (six 11 9 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x371 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x172 : Both (rowsShape (finiteSourceRows 29)) (six 12 10 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x372 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x373 : Both (rowsShape [9,7,6,5,5,1]) (six 11 10 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x326 ⟨true,sixAtom5_3_2x3_3_1_1_1_1 true⟩ (by decide) sixMotion39x53
  exact E

private theorem sixPath39x173 : Both (rowsShape (finiteSourceRows 29)) (six 12 11 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x373 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x374 : Both (rowsShape [6,5,5,5,3,1]) (six 9 4 3 3 3 3) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x63 sixAtom5_4_1x5_1_1_1_1_1 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x375 : Both (rowsShape [9,7,6,5,5,1]) (six 12 5 4 4 4 4) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x374 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x174 : Both (rowsShape (finiteSourceRows 29)) (six 13 6 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x375 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x376 : Both (rowsShape [6,5,5,5,1]) (six 10 3 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1]) sixNode39x277 sixAtom4_4_1x4_1_1_1_1_1 (by decide) sixMotion39x142
  exact E

private theorem sixNode39x377 : Both (rowsShape [9,7,6,5,5,1]) (six 12 5 5 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x376 ⟨true,sixAtom5_3_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion39x143
  exact E

private theorem sixPath39x175 : Both (rowsShape (finiteSourceRows 29)) (six 13 6 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x377 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x378 : Both (rowsShape [6,5,4]) (six 7 2 2 2 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion39x79
  exact E

private theorem sixNode39x379 : Both (rowsShape [6,5,5,5,3,1]) (six 9 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x378 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x380 : Both (rowsShape [9,7,6,5,5,1]) (six 12 5 5 5 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x379 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x176 : Both (rowsShape (finiteSourceRows 29)) (six 13 6 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x380 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x381 : Both (rowsShape [6,5,5,5,3,1]) (six 9 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x378 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x382 : Both (rowsShape [9,7,6,5,5,1]) (six 12 5 5 5 4 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x381 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x177 : Both (rowsShape (finiteSourceRows 29)) (six 13 6 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x382 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x163 : ([3,3,2,1]++[2]).Perm [5,4,2] ∨ ConjugateTable ([3,3,2,1]++[2]) [5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x383 : Both (rowsShape [5,4,2]) (six 6 1 1 1 1 1) := by
  have E := six_join (w:=[5,4,2]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom2x2 (by decide) sixMotion39x163
  exact E

private theorem sixMotion39x164 : ([5,4,2]++[5,2,1]).Perm [5,5,4,2,2,1] ∨ ConjugateTable ([5,4,2]++[5,2,1]) [5,5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x384 : Both (rowsShape [5,5,4,2,2,1]) (six 9 2 2 2 2 2) := by
  have E := six_join (w:=[5,5,4,2,2,1]) sixNode39x383 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x164
  exact E

private theorem sixNode39x385 : Both (rowsShape [9,7,5,5,3]) (six 11 4 4 4 4 2) := by
  have E := six_join (w:=[9,7,5,5,3]) sixNode39x384 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion39x57
  exact E

private theorem sixPath39x178 : Both (rowsShape (finiteSourceRows 29)) (six 13 6 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x385 sixAtom6_2_1_1x2_2_2_2_2 (by decide) sixMotion39x58
  exact E

private theorem sixNode39x386 : Both (rowsShape [9,7,6,5,5,1]) (six 12 6 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x344 ⟨true,sixAtom5_3_1x3_2_1_1_1_1 true⟩ (by decide) sixMotion39x48
  exact E

private theorem sixPath39x179 : Both (rowsShape (finiteSourceRows 29)) (six 13 7 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x386 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x387 : Both (rowsShape [6,5,5,5,5,1]) (six 11 5 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x7_1_1_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x388 : Both (rowsShape [9,7,6,5,5,1]) (six 12 6 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x387 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x180 : Both (rowsShape (finiteSourceRows 29)) (six 13 7 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x388 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x389 : Both (rowsShape [6,5,5,5,5,1]) (six 11 5 5 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x175 sixAtom5_5x6_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x390 : Both (rowsShape [9,7,6,5,5,1]) (six 12 6 6 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x389 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x181 : Both (rowsShape (finiteSourceRows 29)) (six 13 7 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x390 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x391 : Both (rowsShape [6,6,5,1]) (six 7 3 3 3 1 1) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion39x80
  exact E

private theorem sixNode39x392 : Both (rowsShape [6,5,5,5,5,2]) (six 11 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x391 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x81
  exact E

private theorem sixNode39x393 : Both (rowsShape [9,7,6,5,5,1]) (six 12 6 6 6 2 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x392 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x182 : Both (rowsShape (finiteSourceRows 29)) (six 13 7 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x393 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x394 : Both (rowsShape [6,6,5,2]) (six 7 3 3 3 2 1) := by
  have E := six_join (w:=[6,6,5,2]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom4_3_3x3_2_2_2_1 (by decide) sixMotion39x84
  exact E

private theorem sixNode39x395 : Both (rowsShape [6,6,5,5,5,2]) (six 11 5 5 5 2 1) := by
  have E := six_join (w:=[6,6,5,5,5,2]) sixNode39x394 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x85
  exact E

private theorem sixNode39x396 : Both (rowsShape [9,7,6,5,5,2]) (six 12 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x395 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x86
  exact E

private theorem sixPath39x183 : Both (rowsShape (finiteSourceRows 29)) (six 13 7 7 7 4 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x396 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixNode39x397 : Both (rowsShape [6,5,5,5,5,1]) (six 11 6 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x301 sixAtom5_5x5_3_1_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x398 : Both (rowsShape [9,7,6,5,5,1]) (six 12 7 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x397 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x184 : Both (rowsShape (finiteSourceRows 29)) (six 13 8 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x398 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x399 : Both (rowsShape [6,5,5,5,5,1]) (six 11 6 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x6_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x400 : Both (rowsShape [9,7,6,5,5,1]) (six 12 7 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x399 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x185 : Both (rowsShape (finiteSourceRows 29)) (six 13 8 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x400 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x401 : Both (rowsShape [6,5,5,5,5,1]) (six 11 7 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x175 sixAtom5_5x6_4 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x402 : Both (rowsShape [9,7,6,5,5,1]) (six 12 8 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x401 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x186 : Both (rowsShape (finiteSourceRows 29)) (six 13 9 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x402 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x403 : Both (rowsShape [6,5,5,5,5,1]) (six 11 8 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x6_4 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x404 : Both (rowsShape [9,7,6,5,5,1]) (six 12 9 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x403 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x187 : Both (rowsShape (finiteSourceRows 29)) (six 13 10 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x404 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x405 : Both (rowsShape [6,5,5,5,3,1]) (six 10 4 3 3 3 2) := by
  have E := six_join (w:=[6,5,5,5,3,1]) sixNode39x168 sixAtom5_4_1x5_1_1_1_1_1 (by decide) sixMotion39x49
  exact E

private theorem sixNode39x406 : Both (rowsShape [9,7,6,5,5,1]) (six 13 5 4 4 4 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x405 sixAtom5_2_1x3_1_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x188 : Both (rowsShape (finiteSourceRows 29)) (six 14 6 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x406 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x407 : Both (rowsShape [6,5,5,5,5,1]) (six 12 4 4 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x175 sixAtom5_5x7_1_1_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x408 : Both (rowsShape [9,7,6,5,5,1]) (six 13 5 5 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x407 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x189 : Both (rowsShape (finiteSourceRows 29)) (six 14 6 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x408 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x409 : Both (rowsShape [6,6,5,1]) (six 8 2 2 2 2 2) := by
  have E := six_join (w:=[6,6,5,1]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom3_3_3x4_1_1_1_1_1 (by decide) sixMotion39x80
  exact E

private theorem sixNode39x410 : Both (rowsShape [6,5,5,5,5,2]) (six 12 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,2]) sixNode39x409 sixAtom5_5x4_2_2_2 (by decide) sixMotion39x81
  exact E

private theorem sixNode39x411 : Both (rowsShape [9,7,6,5,5,1]) (six 13 5 5 5 3 2) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x410 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x82
  exact E

private theorem sixPath39x190 : Both (rowsShape (finiteSourceRows 29)) (six 14 6 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x411 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x412 : Both (rowsShape [9,7,6,5,5,1]) (six 13 5 5 5 4 1) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x381 sixAtom5_2_1x4_1_1_1_1 (by decide) sixMotion39x50
  exact E

private theorem sixPath39x191 : Both (rowsShape (finiteSourceRows 29)) (six 14 6 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x412 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixMotion39x165 : ([6,6,5,2]++[5]).Perm [6,6,5,5,2] ∨ ConjugateTable ([6,6,5,2]++[5]) [6,6,5,5,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode39x413 : Both (rowsShape [6,6,5,5,2]) (six 11 3 3 3 3 1) := by
  have E := six_join (w:=[6,6,5,5,2]) sixNode39x359 sixAtom5x5 (by decide) sixMotion39x165
  exact E

private theorem sixMotion39x166 : ([6,6,5,5,2]++[5,3,1,1]).Perm [9,7,6,5,5,2] ∨ ConjugateTable ([6,6,5,5,2]++[5,3,1,1]) [9,7,6,5,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode39x414 : Both (rowsShape [9,7,6,5,5,2]) (six 13 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,6,5,5,2]) sixNode39x413 sixAtom5_3_1_1x2_2_2_2_2 (by decide) sixMotion39x166
  exact E

private theorem sixPath39x192 : Both (rowsShape (finiteSourceRows 29)) (six 14 6 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x414 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion39x42
  exact E

private theorem sixNode39x415 : Both (rowsShape [6,5,5,5,5,1]) (six 12 5 3 3 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x7_1_1_1 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x416 : Both (rowsShape [9,7,6,5,5,1]) (six 13 6 4 4 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x415 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x193 : Both (rowsShape (finiteSourceRows 29)) (six 14 7 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x416 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x417 : Both (rowsShape [6,5,5,5,5,1]) (six 12 5 4 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x301 sixAtom5_5x6_2_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x418 : Both (rowsShape [9,7,6,5,5,1]) (six 13 6 5 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x417 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x194 : Both (rowsShape (finiteSourceRows 29)) (six 14 7 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x418 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x419 : Both (rowsShape [6,5,5,5,5,1]) (six 12 6 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x107 sixAtom5_5x8_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x420 : Both (rowsShape [9,7,6,5,5,1]) (six 13 7 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x419 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x195 : Both (rowsShape (finiteSourceRows 29)) (six 14 8 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x420 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x421 : Both (rowsShape [6,5,5,5,5,1]) (six 12 7 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x301 sixAtom5_5x6_4 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x422 : Both (rowsShape [9,7,6,5,5,1]) (six 13 8 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x421 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x196 : Both (rowsShape (finiteSourceRows 29)) (six 14 9 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x422 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x423 : Both (rowsShape [6,5,5,5,1]) (six 8 5 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,1]) sixNode39x298 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion39x142
  exact E

private theorem sixNode39x424 : Both (rowsShape [6,5,5,5,5,1]) (six 13 5 3 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x423 sixAtom5x5 (by decide) sixMotion39x158
  exact E

private theorem sixNode39x425 : Both (rowsShape [9,7,6,5,5,1]) (six 14 6 4 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x424 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x197 : Both (rowsShape (finiteSourceRows 29)) (six 15 7 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x425 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

private theorem sixNode39x426 : Both (rowsShape [6,5,5,5,5,1]) (six 13 6 2 2 2 2) := by
  have E := six_join (w:=[6,5,5,5,5,1]) sixNode39x205 sixAtom5_5x8_2 (by decide) sixMotion39x72
  exact E

private theorem sixNode39x427 : Both (rowsShape [9,7,6,5,5,1]) (six 14 7 3 3 3 3) := by
  have E := six_join (w:=[9,7,6,5,5,1]) sixNode39x426 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x73
  exact E

private theorem sixPath39x198 : Both (rowsShape (finiteSourceRows 29)) (six 15 8 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 29)) sixNode39x427 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion39x10
  exact E

theorem sixEx39_valid : ∀ x ∈ sixEx39, SixLabel.valid 29 x := by
  simp only [sixEx39,List.forall_mem_cons]
  exact ⟨sixPath39x0,
    sixPath39x1,
    sixPath39x2,
    sixPath39x3,
    sixPath39x4,
    sixPath39x5,
    sixPath39x6,
    sixPath39x7,
    sixPath39x8,
    sixPath39x9,
    sixPath39x10,
    sixPath39x11,
    sixPath39x12,
    sixPath39x13,
    sixPath39x14,
    sixPath39x15,
    sixPath39x16,
    sixPath39x17,
    sixPath39x18,
    sixPath39x19,
    sixPath39x20,
    sixPath39x21,
    sixPath39x22,
    sixPath39x23,
    sixPath39x24,
    sixPath39x25,
    sixPath39x26,
    sixPath39x27,
    sixPath39x28,
    sixPath39x29,
    sixPath39x30,
    sixPath39x31,
    sixPath39x32,
    sixPath39x33,
    sixPath39x34,
    sixPath39x35,
    sixPath39x36,
    sixPath39x37,
    sixPath39x38,
    sixPath39x39,
    sixPath39x40,
    sixPath39x41,
    sixPath39x42,
    sixPath39x43,
    sixPath39x44,
    sixPath39x45,
    sixPath39x46,
    sixPath39x47,
    sixPath39x48,
    sixPath39x49,
    sixPath39x50,
    sixPath39x51,
    sixPath39x52,
    sixPath39x53,
    sixPath39x54,
    sixPath39x55,
    sixPath39x56,
    sixPath39x57,
    sixPath39x58,
    sixPath39x59,
    sixPath39x60,
    sixPath39x61,
    sixPath39x62,
    sixPath39x63,
    sixPath39x64,
    sixPath39x65,
    sixPath39x66,
    sixPath39x67,
    sixPath39x68,
    sixPath39x69,
    sixPath39x70,
    sixPath39x71,
    sixPath39x72,
    sixPath39x73,
    sixPath39x74,
    sixPath39x75,
    sixPath39x76,
    sixPath39x77,
    sixPath39x78,
    sixPath39x79,
    sixPath39x80,
    sixPath39x81,
    sixPath39x82,
    sixPath39x83,
    sixPath39x84,
    sixPath39x85,
    sixPath39x86,
    sixPath39x87,
    sixPath39x88,
    sixPath39x89,
    sixPath39x90,
    sixPath39x91,
    sixPath39x92,
    sixPath39x93,
    sixPath39x94,
    sixPath39x95,
    sixPath39x96,
    sixPath39x97,
    sixPath39x98,
    sixPath39x99,
    sixPath39x100,
    sixPath39x101,
    sixPath39x102,
    sixPath39x103,
    sixPath39x104,
    sixPath39x105,
    sixPath39x106,
    sixPath39x107,
    sixPath39x108,
    sixPath39x109,
    sixPath39x110,
    sixPath39x111,
    sixPath39x112,
    sixPath39x113,
    sixPath39x114,
    sixPath39x115,
    sixPath39x116,
    sixPath39x117,
    sixPath39x118,
    sixPath39x119,
    sixPath39x120,
    sixPath39x121,
    sixPath39x122,
    sixPath39x123,
    sixPath39x124,
    sixPath39x125,
    sixPath39x126,
    sixPath39x127,
    sixPath39x128,
    sixPath39x129,
    sixPath39x130,
    sixPath39x131,
    sixPath39x132,
    sixPath39x133,
    sixPath39x134,
    sixPath39x135,
    sixPath39x136,
    sixPath39x137,
    sixPath39x138,
    sixPath39x139,
    sixPath39x140,
    sixPath39x141,
    sixPath39x142,
    sixPath39x143,
    sixPath39x144,
    sixPath39x145,
    sixPath39x146,
    sixPath39x147,
    sixPath39x148,
    sixPath39x149,
    sixPath39x150,
    sixPath39x151,
    sixPath39x152,
    sixPath39x153,
    sixPath39x154,
    sixPath39x155,
    sixPath39x156,
    sixPath39x157,
    sixPath39x158,
    sixPath39x159,
    sixPath39x160,
    sixPath39x161,
    sixPath39x162,
    sixPath39x163,
    sixPath39x164,
    sixPath39x165,
    sixPath39x166,
    sixPath39x167,
    sixPath39x168,
    sixPath39x169,
    sixPath39x170,
    sixPath39x171,
    sixPath39x172,
    sixPath39x173,
    sixPath39x174,
    sixPath39x175,
    sixPath39x176,
    sixPath39x177,
    sixPath39x178,
    sixPath39x179,
    sixPath39x180,
    sixPath39x181,
    sixPath39x182,
    sixPath39x183,
    sixPath39x184,
    sixPath39x185,
    sixPath39x186,
    sixPath39x187,
    sixPath39x188,
    sixPath39x189,
    sixPath39x190,
    sixPath39x191,
    sixPath39x192,
    sixPath39x193,
    sixPath39x194,
    sixPath39x195,
    sixPath39x196,
    sixPath39x197,
    sixPath39x198,by simp⟩

#print axioms sixEx39_valid
end
end KiwiLean.S0047.FiniteCore
