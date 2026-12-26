import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion30
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixCone0

/-! Explicit six-row paths at degree 33. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion33x0 : ([3,3,2,1]++[3,3,3,2,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3,2,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x0 : Both (rowsShape [9,7,5]) (six 4 4 4 3 3 3) := by
  have E := six_join (w:=[9,7,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3_2_1x2_2_2_2_2_2 (by decide) sixMotion33x0
  exact E

private theorem sixMotion33x1 : ([9,7,5]++[3,2,1]).Perm [9,7,5,3,2,1] ∨ ConjugateTable ([9,7,5]++[3,2,1]) [9,7,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x1 : Both (rowsShape [9,7,5,3,2,1]) (six 5 5 5 4 4 4) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x0 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixMotion33x2 : ([9,7,5,3,2,1]++[3,2,1]).Perm (finiteSourceRows 23) ∨ ConjugateTable ([9,7,5,3,2,1]++[3,2,1]) (finiteSourceRows 23) :=
  by decide +kernel

private theorem sixPath33x0 : Both (rowsShape (finiteSourceRows 23)) (six 6 6 6 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x3 : ([3,3,2,1,1]++[3,3,3,2]).Perm [9,7,5] ∨ ConjugateTable ([3,3,2,1,1]++[3,3,3,2]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x2 : Both (rowsShape [9,7,5]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[9,7,5]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3_3_3_2x2_2_2_2_2_1 (by decide) sixMotion33x3
  exact E

private theorem sixNode33x3 : Both (rowsShape [9,7,5,3,2,1]) (six 5 5 5 5 4 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x1 : Both (rowsShape (finiteSourceRows 23)) (six 6 6 6 6 5 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x4 : ([3,3,2,2,1]++[3,3,3,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,2,2,1]++[3,3,3,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x4 : Both (rowsShape [9,7,5]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[9,7,5]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion33x4
  exact E

private theorem sixNode33x5 : Both (rowsShape [9,7,5,3,2,1]) (six 5 5 5 5 5 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x2 : Both (rowsShape (finiteSourceRows 23)) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x5 : ([3,3,2]++[3,3,1]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,3,1]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x6 : Both (rowsShape [3,3,3,3,2,1]) (six 4 3 2 2 2 2) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_1_1_1_1_1 (by decide) sixMotion33x5
  exact E

private theorem sixMotion33x6 : ([3,3,3,3,2,1]++[3,2,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,3,2,1]++[3,2,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x7 : Both (rowsShape [9,7,5]) (six 5 4 3 3 3 3) := by
  have E := six_join (w:=[9,7,5]) sixNode33x6 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x8 : Both (rowsShape [9,7,5,3,2,1]) (six 6 5 4 4 4 4) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x3 : Both (rowsShape (finiteSourceRows 23)) (six 7 6 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x7 : ([3,3,3,1]++[3,3,2,2,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,2,2,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x9 : Both (rowsShape [9,7,5]) (six 5 4 4 3 3 2) := by
  have E := six_join (w:=[9,7,5]) sixAtom3_3_3_1x3_2_2_1_1_1 ⟨true,sixAtom3_3_2_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion33x7
  exact E

private theorem sixNode33x10 : Both (rowsShape [9,7,5,3,2,1]) (six 6 5 5 4 4 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x9 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x4 : Both (rowsShape (finiteSourceRows 23)) (six 7 6 6 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x10 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x8 : ([3,3,2,1,1]++[1]).Perm [6,3,2] ∨ ConjugateTable ([3,3,2,1,1]++[1]) [6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x11 : Both (rowsShape [6,3,2]) (six 3 2 2 2 1 1) := by
  have E := six_join (w:=[6,3,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion33x8
  exact E

private theorem sixMotion33x9 : ([6,3,2]++[5,4,1]).Perm [6,5,4,3,2,1] ∨ ConjugateTable ([6,3,2]++[5,4,1]) [6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x12 : Both (rowsShape [6,5,4,3,2,1]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[6,5,4,3,2,1]) sixNode33x11 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion33x9
  exact E

private theorem sixMotion33x10 : ([6,5,4,3,2,1]++[3,2,1]).Perm [9,7,5,3,2,1] ∨ ConjugateTable ([6,5,4,3,2,1]++[3,2,1]) [9,7,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x13 : Both (rowsShape [9,7,5,3,2,1]) (six 6 5 5 5 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x10
  exact E

private theorem sixPath33x5 : Both (rowsShape (finiteSourceRows 23)) (six 7 6 6 6 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x13 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x14 : Both (rowsShape [6,5,4,3,2,1]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,1]) sixNode33x11 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion33x9
  exact E

private theorem sixNode33x15 : Both (rowsShape [9,7,5,3,2,1]) (six 6 5 5 5 4 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x10
  exact E

private theorem sixPath33x6 : Both (rowsShape (finiteSourceRows 23)) (six 7 6 6 6 5 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x11 : ([3,3,2,2,1]++[1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,2,1]++[1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x16 : Both (rowsShape [6,4,2]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion33x11
  exact E

private theorem sixMotion33x12 : ([6,4,2]++[5,3,2]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,4,2]++[5,3,2]) [6,5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x17 : Both (rowsShape [6,5,4,3,2,2]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x16 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixMotion33x13 : ([6,5,4,3,2,2]++[3,1,1]).Perm [9,7,5,3,2,1] ∨ ConjugateTable ([6,5,4,3,2,2]++[3,1,1]) [9,7,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x18 : Both (rowsShape [9,7,5,3,2,1]) (six 6 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x17 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x7 : Both (rowsShape (finiteSourceRows 23)) (six 7 6 6 6 6 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x19 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_2_1_1_1 (by decide) sixMotion33x5
  exact E

private theorem sixNode33x20 : Both (rowsShape [9,7,5]) (six 5 5 3 3 3 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x21 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 4 4 4 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x8 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x22 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion33x5
  exact E

private theorem sixNode33x23 : Both (rowsShape [9,7,5]) (six 5 5 4 3 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x22 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x24 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x23 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x9 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x24 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x14 : ([3,3,2]++[3,3,2]).Perm [3,3,3,3,2,2] ∨ ConjugateTable ([3,3,2]++[3,3,2]) [3,3,3,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x25 : Both (rowsShape [3,3,3,3,2,2]) (six 4 4 3 2 2 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_1_1 (by decide) sixMotion33x14
  exact E

private theorem sixMotion33x15 : ([3,3,3,3,2,2]++[3,1,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,3,2,2]++[3,1,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x26 : Both (rowsShape [9,7,5]) (six 5 5 4 3 3 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x25 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x27 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 5 4 4 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x26 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x10 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x28 : Both (rowsShape [3,3,3,3,2,2]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x29 : Both (rowsShape [9,7,5]) (six 5 5 4 4 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x28 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x30 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 5 5 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x11 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x30 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x16 : ([3,3,1,1]++[2,2]).Perm [6,4,2] ∨ ConjugateTable ([3,3,1,1]++[2,2]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x31 : Both (rowsShape [6,4,2]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x16
  exact E

private theorem sixNode33x32 : Both (rowsShape [6,5,4,3,2,2]) (six 5 5 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x31 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixNode33x33 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x32 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x12 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x17 : ([3,3,2]++[3,1,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2]++[3,1,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x34 : Both (rowsShape [6,4,3]) (six 3 3 2 2 2 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x17
  exact E

private theorem sixMotion33x18 : ([6,4,3]++[6,2,2]).Perm [6,6,4,3,2,2] ∨ ConjugateTable ([6,4,3]++[6,2,2]) [6,6,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x35 : Both (rowsShape [6,6,4,3,2,2]) (six 5 5 4 4 4 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x34 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixMotion33x19 : ([6,6,4,3,2,2]++[3,1,1]).Perm [9,7,5,3,2,2] ∨ ConjugateTable ([6,6,4,3,2,2]++[3,1,1]) [9,7,5,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x36 : Both (rowsShape [9,7,5,3,2,2]) (six 6 6 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x35 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixMotion33x20 : ([9,7,5,3,2,2]++[3,1,1]).Perm (finiteSourceRows 23) ∨ ConjugateTable ([9,7,5,3,2,2]++[3,1,1]) (finiteSourceRows 23) :=
  by decide +kernel

private theorem sixPath33x13 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x36 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x21 : ([3,3,2,1]++[3,3]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[3,3]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x37 : Both (rowsShape [3,3,3,3,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion33x21
  exact E

private theorem sixNode33x38 : Both (rowsShape [9,7,5]) (six 5 5 5 2 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x37 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x39 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x38 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x14 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x22 : ([3,3,2,1]++[2,1]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1]++[2,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x40 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion33x22
  exact E

private theorem sixMotion33x23 : ([6,4,2]++[5,3,1]).Perm [6,5,4,3,2,1] ∨ ConjugateTable ([6,4,2]++[5,3,1]) [6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x41 : Both (rowsShape [6,5,4,3,2,1]) (six 5 5 5 3 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,1]) sixNode33x40 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion33x23
  exact E

private theorem sixNode33x42 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 6 4 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x41 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x10
  exact E

private theorem sixPath33x15 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x42 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x43 : Both (rowsShape [6,5,4,3,2,2]) (six 5 5 5 3 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x40 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixNode33x44 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 6 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x43 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x16 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x24 : ([3,3,2,1]++[2,2]).Perm [6,5,2] ∨ ConjugateTable ([3,3,2,1]++[2,2]) [6,5,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x45 : Both (rowsShape [6,5,2]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,2]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x24
  exact E

private theorem sixMotion33x25 : ([6,5,2]++[4,3,1]).Perm [6,5,4,3,2,1] ∨ ConjugateTable ([6,5,2]++[4,3,1]) [6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x46 : Both (rowsShape [6,5,4,3,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,1]) sixNode33x45 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x25
  exact E

private theorem sixNode33x47 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 6 5 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x46 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x10
  exact E

private theorem sixPath33x17 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x47 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x26 : ([4,3,2]++[4,4,1]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x48 : Both (rowsShape [6,5,4,3]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion33x26
  exact E

private theorem sixMotion33x27 : ([6,5,4,3]++[2,2]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,5,4,3]++[2,2]) [6,5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x49 : Both (rowsShape [6,5,4,3,2,2]) (six 5 5 5 4 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x48 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x50 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 6 5 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x49 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x18 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x28 : ([4,3,2]++[4,4,2]).Perm [6,6,4,3] ∨ ConjugateTable ([4,3,2]++[4,4,2]) [6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x51 : Both (rowsShape [6,6,4,3]) (six 4 4 4 3 3 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion33x28
  exact E

private theorem sixMotion33x29 : ([6,6,4,3]++[2,2]).Perm [6,6,4,3,2,2] ∨ ConjugateTable ([6,6,4,3]++[2,2]) [6,6,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x52 : Both (rowsShape [6,6,4,3,2,2]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x51 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x53 : Both (rowsShape [9,7,5,3,2,2]) (six 6 6 6 5 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x52 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x19 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x53 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x30 : ([4,3,2,1]++[4,4]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,2,1]++[4,4]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x54 : Both (rowsShape [6,5,4,3]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion33x30
  exact E

private theorem sixNode33x55 : Both (rowsShape [6,5,4,3,2,2]) (six 5 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x54 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x56 : Both (rowsShape [9,7,5,3,2,1]) (six 6 6 6 6 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x55 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x20 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 7 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x56 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x31 : ([3,3,2,1,1]++[2,2]).Perm [3,3,2,2,2,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[2,2]) [3,3,2,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x57 : Both (rowsShape [3,3,2,2,2,1,1]) (six 3 3 3 3 1 1) := by
  have E := six_join (w:=[3,3,2,2,2,1,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x31
  exact E

private theorem sixMotion33x32 : ([3,3,2,2,2,1,1]++[2,2]).Perm [9,7,2] ∨ ConjugateTable ([3,3,2,2,2,1,1]++[2,2]) [9,7,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x58 : Both (rowsShape [9,7,2]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[9,7,2]) sixNode33x57 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x32
  exact E

private theorem sixMotion33x33 : ([9,7,2]++[5,3,2]).Perm [9,7,5,3,2,2] ∨ ConjugateTable ([9,7,2]++[5,3,2]) [9,7,5,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x59 : Both (rowsShape [9,7,5,3,2,2]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x58 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x33
  exact E

private theorem sixPath33x21 : Both (rowsShape (finiteSourceRows 23)) (six 7 7 7 7 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x59 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x60 : Both (rowsShape [9,7,5]) (six 6 3 3 3 3 3) := by
  have E := six_join (w:=[9,7,5]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3_3_2_1x2_2_2_2_2_2 (by decide) sixMotion33x0
  exact E

private theorem sixNode33x61 : Both (rowsShape [9,7,5,3,2,1]) (six 7 4 4 4 4 4) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x60 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x22 : Both (rowsShape (finiteSourceRows 23)) (six 8 5 5 5 5 5) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x61 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x62 : Both (rowsShape [3,3,3,3,2,1]) (six 5 3 2 2 2 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_1x3_1_1_1_1 (by decide) sixMotion33x5
  exact E

private theorem sixNode33x63 : Both (rowsShape [9,7,5]) (six 6 4 3 3 3 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x64 : Both (rowsShape [9,7,5,3,2,1]) (six 7 5 4 4 4 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x23 : Both (rowsShape (finiteSourceRows 23)) (six 8 6 5 5 5 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x64 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x34 : ([3,3,3,1]++[3,2]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,1]++[3,2]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x65 : Both (rowsShape [3,3,3,3,2,1]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion33x34
  exact E

private theorem sixNode33x66 : Both (rowsShape [9,7,5]) (six 6 4 4 3 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x65 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x67 : Both (rowsShape [9,7,5,3,2,1]) (six 7 5 5 4 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x24 : Both (rowsShape (finiteSourceRows 23)) (six 8 6 6 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x35 : ([3,3,3,1]++[1]).Perm [3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[1]) [3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x68 : Both (rowsShape [3,3,3,1,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion33x35
  exact E

private theorem sixMotion33x36 : ([3,3,3,1,1]++[3,3,2,2]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,1,1]++[3,3,2,2]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x69 : Both (rowsShape [9,7,5]) (six 6 4 4 3 3 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x68 sixAtom3_3_2_2x2_2_2_2_2 (by decide) sixMotion33x36
  exact E

private theorem sixNode33x70 : Both (rowsShape [9,7,5,3,2,1]) (six 7 5 5 4 4 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x69 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x25 : Both (rowsShape (finiteSourceRows 23)) (six 8 6 6 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x70 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x37 : ([3,3,2,1,1]++[2]).Perm [6,4,2] ∨ ConjugateTable ([3,3,2,1,1]++[2]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x71 : Both (rowsShape [6,4,2]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom2x2 (by decide) sixMotion33x37
  exact E

private theorem sixNode33x72 : Both (rowsShape [6,5,4,3,2,1]) (six 6 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,1]) sixNode33x71 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion33x23
  exact E

private theorem sixNode33x73 : Both (rowsShape [9,7,5,3,2,1]) (six 7 5 5 5 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x72 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x10
  exact E

private theorem sixPath33x26 : Both (rowsShape (finiteSourceRows 23)) (six 8 6 6 6 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x73 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x74 : Both (rowsShape [6,5,4,3,2,2]) (six 6 4 4 4 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x71 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixNode33x75 : Both (rowsShape [9,7,5,3,2,1]) (six 7 5 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x74 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x27 : Both (rowsShape (finiteSourceRows 23)) (six 8 6 6 6 5 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x38 : ([6,4,2]++[6,3,2]).Perm [6,6,4,3,2,2] ∨ ConjugateTable ([6,4,2]++[6,3,2]) [6,6,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x76 : Both (rowsShape [6,6,4,3,2,2]) (six 6 4 4 4 4 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x16 sixAtom6_3_2x3_2_2_2_2 (by decide) sixMotion33x38
  exact E

private theorem sixNode33x77 : Both (rowsShape [9,7,5,3,2,2]) (six 7 5 5 5 5 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x76 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x28 : Both (rowsShape (finiteSourceRows 23)) (six 8 6 6 6 6 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x77 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x78 : Both (rowsShape [3,3,3,3,2,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion33x34
  exact E

private theorem sixNode33x79 : Both (rowsShape [9,7,5]) (six 6 5 3 3 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x80 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 4 4 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x29 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x80 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x81 : Both (rowsShape [3,3,3,3,2,2]) (six 5 4 2 2 2 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x3_2_1_1_1 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x82 : Both (rowsShape [9,7,5]) (six 6 5 3 3 3 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x81 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x83 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 4 4 4 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x30 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x83 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x84 : Both (rowsShape [3,3,3,3,2,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion33x21
  exact E

private theorem sixNode33x85 : Both (rowsShape [9,7,5]) (six 6 5 4 2 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x86 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 5 3 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x31 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x86 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x87 : Both (rowsShape [3,3,3,3,2,2]) (six 5 4 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x3_2_2_1 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x88 : Both (rowsShape [9,7,5]) (six 6 5 4 3 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x87 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x89 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 5 4 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x88 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x32 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x90 : Both (rowsShape [6,4,2]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion33x22
  exact E

private theorem sixNode33x91 : Both (rowsShape [6,5,4,3,2,2]) (six 6 5 4 3 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x90 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixNode33x92 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x91 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x33 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x92 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x39 : ([3,3,1,1]++[3,3,3]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,1,1]++[3,3,3]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x93 : Both (rowsShape [3,3,3,3,3,1,1]) (six 5 4 3 3 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_2_2_2 (by decide) sixMotion33x39
  exact E

private theorem sixMotion33x40 : ([3,3,3,3,3,1,1]++[2,2]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,3,3,1,1]++[2,2]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x94 : Both (rowsShape [9,7,5]) (six 6 5 4 4 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x93 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x95 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 5 5 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x94 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x34 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x96 : Both (rowsShape [6,5,4,3]) (six 5 4 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion33x26
  exact E

private theorem sixNode33x97 : Both (rowsShape [6,5,4,3,2,2]) (six 6 5 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x96 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x98 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 5 5 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x97 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x35 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x98 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x99 : Both (rowsShape [6,4,3]) (six 4 3 2 2 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1_1x2_1_1_1 (by decide) sixMotion33x17
  exact E

private theorem sixNode33x100 : Both (rowsShape [6,6,4,3,2,2]) (six 6 5 4 4 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x99 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixNode33x101 : Both (rowsShape [9,7,5,3,2,2]) (six 7 6 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x100 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x36 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 6 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x101 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x41 : ([3,3,2,2]++[3,3]).Perm [3,3,3,3,2,2] ∨ ConjugateTable ([3,3,2,2]++[3,3]) [3,3,3,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x102 : Both (rowsShape [3,3,3,3,2,2]) (six 5 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion33x41
  exact E

private theorem sixNode33x103 : Both (rowsShape [9,7,5]) (six 6 5 5 2 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x102 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x104 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 6 3 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x37 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x42 : ([3,3,3,1]++[3,3,1]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1]++[3,3,1]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x105 : Both (rowsShape [3,3,3,3,3,1,1]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion33x42
  exact E

private theorem sixNode33x106 : Both (rowsShape [9,7,5]) (six 6 5 5 3 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x105 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x107 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 6 4 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x106 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x38 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x43 : ([4,4,2]++[4,3,1]).Perm [6,5,4,3] ∨ ConjugateTable ([4,4,2]++[4,3,1]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x108 : Both (rowsShape [6,5,4,3]) (six 5 4 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion33x43
  exact E

private theorem sixNode33x109 : Both (rowsShape [6,5,4,3,2,2]) (six 6 5 5 3 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x108 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x110 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 6 4 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x109 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x39 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x110 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x44 : ([3,3,3,1]++[2,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,3,1]++[2,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x111 : Both (rowsShape [6,4,3]) (six 4 3 3 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion33x44
  exact E

private theorem sixNode33x112 : Both (rowsShape [6,6,4,3,2,2]) (six 6 5 5 3 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x111 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixNode33x113 : Both (rowsShape [9,7,5,3,2,2]) (six 7 6 6 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x112 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x40 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x113 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x114 : Both (rowsShape [6,5,4,3]) (six 5 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x43
  exact E

private theorem sixNode33x115 : Both (rowsShape [6,5,4,3,2,2]) (six 6 5 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x114 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x116 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 6 5 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x115 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x41 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x45 : ([4,4,2]++[4,3,2]).Perm [6,6,4,3] ∨ ConjugateTable ([4,4,2]++[4,3,2]) [6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x117 : Both (rowsShape [6,6,4,3]) (six 5 4 4 3 2 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_3_2x2_2_2_2_1 (by decide) sixMotion33x45
  exact E

private theorem sixNode33x118 : Both (rowsShape [6,6,4,3,2,2]) (six 6 5 5 4 2 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x117 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x119 : Both (rowsShape [9,7,5,3,2,2]) (six 7 6 6 5 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x118 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x42 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x119 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x46 : ([4,3,2,1]++[3,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x120 : Both (rowsShape [6,5,3,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion33x46
  exact E

private theorem sixMotion33x47 : ([6,5,3,1]++[4,3,1]).Perm [6,5,4,3,3,1,1] ∨ ConjugateTable ([6,5,3,1]++[4,3,1]) [6,5,4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x121 : Both (rowsShape [6,5,4,3,3,1,1]) (six 6 5 5 5 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x120 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixMotion33x48 : ([6,5,4,3,3,1,1]++[2,2]).Perm [9,7,5,3,2,1] ∨ ConjugateTable ([6,5,4,3,3,1,1]++[2,2]) [9,7,5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x122 : Both (rowsShape [9,7,5,3,2,1]) (six 7 6 6 6 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x121 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x43 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 7 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x122 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x49 : ([4,3,2,1]++[3,2]).Perm [4,3,3,2,2,1] ∨ ConjugateTable ([4,3,2,1]++[3,2]) [4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x123 : Both (rowsShape [4,3,3,2,2,1]) (six 4 3 3 3 1 1) := by
  have E := six_join (w:=[4,3,3,2,2,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2x2_1_1_1 (by decide) sixMotion33x49
  exact E

private theorem sixMotion33x50 : ([4,3,3,2,2,1]++[4,4,1]).Perm [9,7,5,3] ∨ ConjugateTable ([4,3,3,2,2,1]++[4,4,1]) [9,7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x124 : Both (rowsShape [9,7,5,3]) (six 6 5 5 5 2 1) := by
  have E := six_join (w:=[9,7,5,3]) sixNode33x123 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion33x50
  exact E

private theorem sixMotion33x51 : ([9,7,5,3]++[2,2]).Perm [9,7,5,3,2,2] ∨ ConjugateTable ([9,7,5,3]++[2,2]) [9,7,5,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x125 : Both (rowsShape [9,7,5,3,2,2]) (six 7 6 6 6 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x124 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x51
  exact E

private theorem sixPath33x44 : Both (rowsShape (finiteSourceRows 23)) (six 8 7 7 7 3 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x125 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x126 : Both (rowsShape [3,3,3,3,2,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion33x34
  exact E

private theorem sixNode33x127 : Both (rowsShape [9,7,5]) (six 6 6 3 2 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x126 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x128 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 4 3 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x45 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x128 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x129 : Both (rowsShape [3,3,3,3,2,2]) (six 5 5 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x3_3_1_1 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x130 : Both (rowsShape [9,7,5]) (six 6 6 3 3 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x129 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x131 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 4 4 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x130 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x46 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x52 : ([3,2,2,1]++[3,1]).Perm [6,4,2] ∨ ConjugateTable ([3,2,2,1]++[3,1]) [6,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x132 : Both (rowsShape [6,4,2]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion33x52
  exact E

private theorem sixNode33x133 : Both (rowsShape [6,5,4,3,2,2]) (six 6 6 3 3 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x132 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixNode33x134 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x133 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x47 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x134 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x135 : Both (rowsShape [3,3,3,3,2,2]) (six 5 5 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x3_3_2 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x136 : Both (rowsShape [9,7,5]) (six 6 6 4 2 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x135 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x137 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 5 3 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x48 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x137 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x138 : Both (rowsShape [3,3,3,3,3,1,1]) (six 5 5 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion33x42
  exact E

private theorem sixNode33x139 : Both (rowsShape [9,7,5]) (six 6 6 4 3 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x138 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x140 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 5 4 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x139 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x49 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x140 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x53 : ([4,3,1]++[4,4,2]).Perm [6,5,4,3] ∨ ConjugateTable ([4,3,1]++[4,4,2]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x141 : Both (rowsShape [6,5,4,3]) (six 5 5 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion33x53
  exact E

private theorem sixNode33x142 : Both (rowsShape [6,5,4,3,2,2]) (six 6 6 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x141 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x143 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 5 4 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x142 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x50 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x144 : Both (rowsShape [6,4,3]) (six 4 4 2 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion33x44
  exact E

private theorem sixNode33x145 : Both (rowsShape [6,6,4,3,2,2]) (six 6 6 4 3 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x144 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixNode33x146 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x145 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x51 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 6 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x146 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x147 : Both (rowsShape [6,5,4,3]) (six 5 5 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion33x30
  exact E

private theorem sixNode33x148 : Both (rowsShape [6,5,4,3,2,2]) (six 6 6 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x147 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x149 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 5 5 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x148 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x52 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x149 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x54 : ([3,3,2]++[3,2,2]).Perm [6,6,3] ∨ ConjugateTable ([3,3,2]++[3,2,2]) [6,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x150 : Both (rowsShape [6,6,3]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[6,6,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion33x54
  exact E

private theorem sixMotion33x55 : ([6,6,3]++[4,2,2]).Perm [6,6,4,3,2,2] ∨ ConjugateTable ([6,6,3]++[4,2,2]) [6,6,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x151 : Both (rowsShape [6,6,4,3,2,2]) (six 6 6 4 4 2 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x150 sixAtom4_2_2x2_2_2_2 (by decide) sixMotion33x55
  exact E

private theorem sixNode33x152 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 5 5 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x151 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x53 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 6 6 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x152 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x153 : Both (rowsShape [3,3,3,3,3,1,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_1_1x2_2_1_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion33x39
  exact E

private theorem sixNode33x154 : Both (rowsShape [9,7,5]) (six 6 6 5 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x153 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x155 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 6 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x154 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x54 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x156 : Both (rowsShape [6,6,4,3]) (six 5 5 4 2 2 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion33x28
  exact E

private theorem sixMotion33x56 : ([6,6,4,3]++[2,1]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,6,4,3]++[2,1]) [6,5,4,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x157 : Both (rowsShape [6,5,4,3,2,2]) (six 6 6 5 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x156 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x158 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 6 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x157 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x55 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 7 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x159 : Both (rowsShape [6,5,4,3]) (six 5 5 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_2x3_3_3_1 (by decide) sixMotion33x53
  exact E

private theorem sixNode33x160 : Both (rowsShape [6,5,4,3,2,2]) (six 6 6 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x159 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x161 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 6 4 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x160 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x56 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 7 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x161 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x162 : Both (rowsShape [6,6,4,3,2,2]) (six 6 6 5 3 2 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x156 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x163 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 6 4 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x162 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x57 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 7 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x163 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x57 : ([3,2,2,1]++[4,3]).Perm [6,5,3,1] ∨ ConjugateTable ([3,2,2,1]++[4,3]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x164 : Both (rowsShape [6,5,3,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom3_2_2_1x2_2_1_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion33x57
  exact E

private theorem sixNode33x165 : Both (rowsShape [6,5,4,3,3,1,1]) (six 6 6 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x164 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x166 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 6 5 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x165 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x58 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 7 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x166 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x167 : Both (rowsShape [6,6,4,3]) (six 5 5 4 3 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x3_3_2_2 (by decide) sixMotion33x28
  exact E

private theorem sixNode33x168 : Both (rowsShape [6,6,4,3,2,2]) (six 6 6 5 4 1 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x167 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x169 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 6 5 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x168 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x59 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 7 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x169 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x58 : ([4,2,1,1]++[4,4]).Perm [4,4,4,2,1,1] ∨ ConjugateTable ([4,2,1,1]++[4,4]) [4,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x170 : Both (rowsShape [4,4,4,2,1,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,2,1,1]) sixAtom4_2_1_1x2_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion33x58
  exact E

private theorem sixMotion33x59 : ([4,4,4,2,1,1]++[3,3,2]).Perm [9,7,5,3] ∨ ConjugateTable ([4,4,4,2,1,1]++[3,3,2]) [9,7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x171 : Both (rowsShape [9,7,5,3]) (six 6 6 5 5 1 1) := by
  have E := six_join (w:=[9,7,5,3]) sixNode33x170 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion33x59
  exact E

private theorem sixNode33x172 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 6 6 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x171 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x51
  exact E

private theorem sixPath33x60 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 7 7 2 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x172 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x60 : ([3,3,2,1]++[3,3,3]).Perm [3,3,3,3,3,2,1] ∨ ConjugateTable ([3,3,2,1]++[3,3,3]) [3,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x173 : Both (rowsShape [3,3,3,3,3,2,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion33x60
  exact E

private theorem sixMotion33x61 : ([3,3,3,3,3,2,1]++[2,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,3,3,2,1]++[2,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x174 : Both (rowsShape [9,7,5]) (six 6 6 6 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x173 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x175 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 7 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x174 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x61 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 8 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x175 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x176 : Both (rowsShape [6,5,4,3]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion33x26
  exact E

private theorem sixNode33x177 : Both (rowsShape [6,5,4,3,2,2]) (six 6 6 6 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x176 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x178 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 7 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x177 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x62 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 8 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x178 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x62 : ([4,3,2]++[4,2,2]).Perm [6,6,3,2] ∨ ConjugateTable ([4,3,2]++[4,2,2]) [6,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x179 : Both (rowsShape [6,6,3,2]) (six 4 4 4 2 2 1) := by
  have E := six_join (w:=[6,6,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion33x62
  exact E

private theorem sixMotion33x63 : ([6,6,3,2]++[4,2]).Perm [6,6,4,3,2,2] ∨ ConjugateTable ([6,6,3,2]++[4,2]) [6,6,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x180 : Both (rowsShape [6,6,4,3,2,2]) (six 6 6 6 2 2 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x179 sixAtom4_2x2_2_2 (by decide) sixMotion33x63
  exact E

private theorem sixNode33x181 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 7 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x180 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x63 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 8 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x181 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x64 : ([4,3,2]++[3,2,1]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,2]++[3,2,1]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x182 : Both (rowsShape [6,5,3,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion33x64
  exact E

private theorem sixNode33x183 : Both (rowsShape [6,5,4,3,3,1,1]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x182 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x184 : Both (rowsShape [9,7,5,3,2,1]) (six 7 7 7 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x183 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x64 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 8 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x184 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x185 : Both (rowsShape [6,6,4,3]) (six 5 5 5 2 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x3_3_3_1 (by decide) sixMotion33x28
  exact E

private theorem sixNode33x186 : Both (rowsShape [6,6,4,3,2,2]) (six 6 6 6 3 1 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x185 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x187 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 7 4 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x186 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x65 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 8 5 3 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x187 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x65 : ([4,2,2,1]++[4,3]).Perm [4,4,3,2,2,1] ∨ ConjugateTable ([4,2,2,1]++[4,3]) [4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x188 : Both (rowsShape [4,4,3,2,2,1]) (six 4 4 4 2 1 1) := by
  have E := six_join (w:=[4,4,3,2,2,1]) sixAtom4_2_2_1x2_2_2_1_1_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion33x65
  exact E

private theorem sixMotion33x66 : ([4,4,3,2,2,1]++[4,3,1]).Perm [9,7,5,3] ∨ ConjugateTable ([4,4,3,2,2,1]++[4,3,1]) [9,7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x189 : Both (rowsShape [9,7,5,3]) (six 6 6 6 4 1 1) := by
  have E := six_join (w:=[9,7,5,3]) sixNode33x188 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x66
  exact E

private theorem sixNode33x190 : Both (rowsShape [9,7,5,3,2,2]) (six 7 7 7 5 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x189 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x51
  exact E

private theorem sixPath33x66 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 8 6 2 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x190 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x67 : ([5,3,2]++[3,3,1]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,2]++[3,3,1]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x191 : Both (rowsShape [6,5,4,1,1]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion33x67
  exact E

private theorem sixMotion33x68 : ([6,5,4,1,1]++[2,2]).Perm [7,5,3,3,2,1] ∨ ConjugateTable ([6,5,4,1,1]++[2,2]) [7,5,3,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x192 : Both (rowsShape [7,5,3,3,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[7,5,3,3,2,1]) sixNode33x191 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x68
  exact E

private theorem sixMotion33x69 : ([7,5,3,3,2,1]++[5,2,1]).Perm [9,7,5,3,3,1,1] ∨ ConjugateTable ([7,5,3,3,2,1]++[5,2,1]) [9,7,5,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x193 : Both (rowsShape [9,7,5,3,3,1,1]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[9,7,5,3,3,1,1]) sixNode33x192 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion33x69
  exact E

private theorem sixMotion33x70 : ([9,7,5,3,3,1,1]++[2,2]).Perm (finiteSourceRows 23) ∨ ConjugateTable ([9,7,5,3,3,1,1]++[2,2]) (finiteSourceRows 23) :=
  by decide +kernel

private theorem sixPath33x67 : Both (rowsShape (finiteSourceRows 23)) (six 8 8 8 7 1 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x193 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x70
  exact E

private theorem sixMotion33x71 : ([3,3,2]++[3,3]).Perm [3,3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3,3]) [3,3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x194 : Both (rowsShape [3,3,3,3,2]) (six 5 3 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion33x71
  exact E

private theorem sixMotion33x72 : ([3,3,3,3,2]++[1]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,3,2]++[1]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x195 : Both (rowsShape [3,3,3,3,2,1]) (six 6 3 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixNode33x194 sixAtom1x1 (by decide) sixMotion33x72
  exact E

private theorem sixNode33x196 : Both (rowsShape [9,7,5]) (six 7 4 3 3 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x195 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x197 : Both (rowsShape [9,7,5,3,2,1]) (six 8 5 4 4 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x196 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x68 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 5 5 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x197 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x198 : Both (rowsShape [3,3,3,3,2,2]) (six 6 3 2 2 2 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x4_1_1_1_1 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x199 : Both (rowsShape [9,7,5]) (six 7 4 3 3 3 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x198 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x200 : Both (rowsShape [9,7,5,3,2,1]) (six 8 5 4 4 4 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x199 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x69 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 5 5 5 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x200 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x201 : Both (rowsShape [3,3,3,3,2,1]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion33x21
  exact E

private theorem sixNode33x202 : Both (rowsShape [9,7,5]) (six 7 4 4 2 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x201 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x203 : Both (rowsShape [9,7,5,3,2,1]) (six 8 5 5 3 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x202 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x70 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 6 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x203 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x204 : Both (rowsShape [3,3,3,3,2,2]) (six 6 3 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion33x41
  exact E

private theorem sixNode33x205 : Both (rowsShape [9,7,5]) (six 7 4 4 3 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x204 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x206 : Both (rowsShape [9,7,5,3,2,1]) (six 8 5 5 4 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x205 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x71 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 6 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x206 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x207 : Both (rowsShape [6,4,2]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion33x22
  exact E

private theorem sixNode33x208 : Both (rowsShape [6,5,4,3,2,2]) (six 7 4 4 3 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x207 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixNode33x209 : Both (rowsShape [9,7,5,3,2,1]) (six 8 5 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x208 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x72 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 6 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x209 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x73 : ([3,3,2,1,1]++[3]).Perm [3,3,3,2,1,1] ∨ ConjugateTable ([3,3,2,1,1]++[3]) [3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x210 : Both (rowsShape [3,3,3,2,1,1]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,2,1,1]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion33x73
  exact E

private theorem sixMotion33x74 : ([3,3,3,2,1,1]++[3,3,2]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,2,1,1]++[3,3,2]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x211 : Both (rowsShape [9,7,5]) (six 7 4 4 4 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x210 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion33x74
  exact E

private theorem sixNode33x212 : Both (rowsShape [9,7,5,3,2,1]) (six 8 5 5 5 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x211 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x73 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 6 6 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x212 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x213 : Both (rowsShape [6,5,4,3]) (six 6 3 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x4_1_1_1_1_1 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion33x26
  exact E

private theorem sixNode33x214 : Both (rowsShape [6,5,4,3,2,2]) (six 7 4 4 4 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x213 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x215 : Both (rowsShape [9,7,5,3,2,1]) (six 8 5 5 5 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x214 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x74 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 6 6 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x215 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x75 : ([3,3,2,1,1]++[3]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2,1,1]++[3]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x216 : Both (rowsShape [6,4,3]) (six 5 2 2 2 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2_1_1x2_2_2_2_1_1 sixAtom3x3 (by decide) sixMotion33x75
  exact E

private theorem sixNode33x217 : Both (rowsShape [6,6,4,3,2,2]) (six 7 4 4 4 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x216 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixNode33x218 : Both (rowsShape [9,7,5,3,2,2]) (six 8 5 5 5 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x217 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x75 : Both (rowsShape (finiteSourceRows 23)) (six 9 6 6 6 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x218 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x219 : Both (rowsShape [3,3,3,3,2,1]) (six 6 4 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion33x34
  exact E

private theorem sixNode33x220 : Both (rowsShape [9,7,5]) (six 7 5 3 2 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x219 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x221 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 4 3 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x220 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x76 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 5 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x221 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x222 : Both (rowsShape [3,3,3,3,2,2]) (six 6 4 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x4_2_1_1 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x223 : Both (rowsShape [9,7,5]) (six 7 5 3 3 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x222 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x224 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 4 4 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x223 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x77 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 5 5 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x224 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x76 : ([3,3,2]++[2,1]).Perm [3,3,2,2,1] ∨ ConjugateTable ([3,3,2]++[2,1]) [3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x225 : Both (rowsShape [3,3,2,2,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,2,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom2_1x2_1 (by decide) sixMotion33x76
  exact E

private theorem sixNode33x226 : Both (rowsShape [6,4,2]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[6,4,2]) sixNode33x225 sixAtom1x1 (by decide) sixMotion33x11
  exact E

private theorem sixNode33x227 : Both (rowsShape [6,5,4,3,2,2]) (six 7 5 3 3 3 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x226 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion33x12
  exact E

private theorem sixNode33x228 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x227 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x78 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 5 5 5 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x228 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x229 : Both (rowsShape [3,3,3,3,2,2]) (six 6 4 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2_2x4_2_1_1_1_1 sixAtom3_3x2_2_2 (by decide) sixMotion33x41
  exact E

private theorem sixNode33x230 : Both (rowsShape [9,7,5]) (six 7 5 4 2 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x229 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x231 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 5 3 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x230 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x79 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 6 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x231 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x232 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 4 3 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion33x42
  exact E

private theorem sixNode33x233 : Both (rowsShape [9,7,5]) (six 7 5 4 3 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x232 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x234 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 5 4 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x233 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x80 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 6 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x234 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x235 : Both (rowsShape [6,5,4,3]) (six 6 4 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_3_1x2_2_2_1_1 (by decide) sixMotion33x43
  exact E

private theorem sixNode33x236 : Both (rowsShape [6,5,4,3,2,2]) (six 7 5 4 3 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x235 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x237 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 5 4 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x236 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x81 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 6 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x237 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x238 : Both (rowsShape [6,4,3]) (six 5 3 2 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion33x44
  exact E

private theorem sixNode33x239 : Both (rowsShape [6,6,4,3,2,2]) (six 7 5 4 3 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x238 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixNode33x240 : Both (rowsShape [9,7,5,3,2,2]) (six 8 6 5 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x239 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x82 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 6 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x240 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x241 : Both (rowsShape [6,5,4,3]) (six 6 4 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x43
  exact E

private theorem sixNode33x242 : Both (rowsShape [6,5,4,3,2,2]) (six 7 5 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x241 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x243 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 5 5 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x242 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x83 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 6 6 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x243 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x77 : ([3,3,3,1,1]++[3,3]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,1,1]++[3,3]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x244 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixNode33x68 sixAtom3_3x2_2_2 (by decide) sixMotion33x77
  exact E

private theorem sixNode33x245 : Both (rowsShape [9,7,5]) (six 7 5 5 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x244 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x246 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 6 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x245 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x84 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 7 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x246 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x247 : Both (rowsShape [6,6,4,3]) (six 6 4 4 2 2 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_3_2x3_2_2_1_1 (by decide) sixMotion33x45
  exact E

private theorem sixNode33x248 : Both (rowsShape [6,5,4,3,2,2]) (six 7 5 5 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x247 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x249 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 6 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x248 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x85 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 7 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x249 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x78 : ([4,4,2]++[1]).Perm [4,4,2,1] ∨ ConjugateTable ([4,4,2]++[1]) [4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x250 : Both (rowsShape [4,4,2,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion33x78
  exact E

private theorem sixMotion33x79 : ([4,4,2,1]++[4,3]).Perm [6,5,4,3] ∨ ConjugateTable ([4,4,2,1]++[4,3]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x251 : Both (rowsShape [6,5,4,3]) (six 6 4 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixNode33x250 sixAtom4_3x2_2_2_1 (by decide) sixMotion33x79
  exact E

private theorem sixNode33x252 : Both (rowsShape [6,5,4,3,2,2]) (six 7 5 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x251 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x253 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 6 4 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x252 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x86 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 7 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x253 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x254 : Both (rowsShape [6,6,4,3,2,2]) (six 7 5 5 3 2 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x247 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x255 : Both (rowsShape [9,7,5,3,2,2]) (six 8 6 6 4 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x254 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x87 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 7 5 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x255 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x80 : ([4,3,3]++[1]).Perm [4,3,3,1] ∨ ConjugateTable ([4,3,3]++[1]) [4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x256 : Both (rowsShape [4,3,3,1]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion33x80
  exact E

private theorem sixMotion33x81 : ([4,3,3,1]++[2,2]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,3,1]++[2,2]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x257 : Both (rowsShape [6,5,3,1]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixNode33x256 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x81
  exact E

private theorem sixNode33x258 : Both (rowsShape [6,5,4,3,3,1,1]) (six 7 5 5 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x257 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x259 : Both (rowsShape [9,7,5,3,2,1]) (six 8 6 6 5 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x258 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x88 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 7 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x259 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x82 : ([4,4,2]++[1]).Perm [4,3,2,2] ∨ ConjugateTable ([4,4,2]++[1]) [4,3,2,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x260 : Both (rowsShape [4,3,2,2]) (six 4 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,2,2]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom1x1 (by decide) sixMotion33x82
  exact E

private theorem sixMotion33x83 : ([4,3,2,2]++[4,4]).Perm [6,6,4,3] ∨ ConjugateTable ([4,3,2,2]++[4,4]) [6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x261 : Both (rowsShape [6,6,4,3]) (six 6 4 4 3 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixNode33x260 sixAtom4_4x2_2_2_2 (by decide) sixMotion33x83
  exact E

private theorem sixNode33x262 : Both (rowsShape [6,6,4,3,2,2]) (six 7 5 5 4 1 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x261 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x263 : Both (rowsShape [9,7,5,3,2,2]) (six 8 6 6 5 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x262 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x89 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 7 6 3 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x263 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x264 : Both (rowsShape [4,4,4,2,1,1]) (six 5 3 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,2,1,1]) sixAtom4_2_1_1x3_1_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion33x58
  exact E

private theorem sixNode33x265 : Both (rowsShape [9,7,5,3]) (six 7 5 5 5 1 1) := by
  have E := six_join (w:=[9,7,5,3]) sixNode33x264 sixAtom3_3_2x2_2_2_2 (by decide) sixMotion33x59
  exact E

private theorem sixNode33x266 : Both (rowsShape [9,7,5,3,2,2]) (six 8 6 6 6 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x265 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x51
  exact E

private theorem sixPath33x90 : Both (rowsShape (finiteSourceRows 23)) (six 9 7 7 7 2 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x266 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x267 : Both (rowsShape [3,3,3,3,2,1]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion33x34
  exact E

private theorem sixNode33x268 : Both (rowsShape [9,7,5]) (six 7 6 2 2 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x267 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x269 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 3 3 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x268 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x91 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x269 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x270 : Both (rowsShape [3,3,3,3,2,2]) (six 6 5 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x4_3_1 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x271 : Both (rowsShape [9,7,5]) (six 7 6 3 2 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x270 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x272 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 4 3 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x271 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x92 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x272 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x273 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 5 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x3_2_1_1 (by decide) sixMotion33x42
  exact E

private theorem sixNode33x274 : Both (rowsShape [9,7,5]) (six 7 6 3 3 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x273 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x275 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 4 4 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x274 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x93 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x275 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x276 : Both (rowsShape [6,5,4,3]) (six 6 5 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_1x3_3_1_1_1 (by decide) sixMotion33x26
  exact E

private theorem sixNode33x277 : Both (rowsShape [6,5,4,3,2,2]) (six 7 6 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x276 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x278 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 4 4 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x277 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x94 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x278 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x84 : ([3,3,2,1]++[3,1]).Perm [6,4,3] ∨ ConjugateTable ([3,3,2,1]++[3,1]) [6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x279 : Both (rowsShape [6,4,3]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion33x84
  exact E

private theorem sixNode33x280 : Both (rowsShape [6,6,4,3,2,2]) (six 7 6 3 3 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x279 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixNode33x281 : Both (rowsShape [9,7,5,3,2,2]) (six 8 7 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x280 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x95 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x281 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x282 : Both (rowsShape [3,3,3,1,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion33x35
  exact E

private theorem sixNode33x283 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 5 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixNode33x282 sixAtom3_3x2_2_2 (by decide) sixMotion33x77
  exact E

private theorem sixNode33x284 : Both (rowsShape [9,7,5]) (six 7 6 4 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x283 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x285 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 5 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x284 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x96 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x285 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x286 : Both (rowsShape [6,6,4,3]) (six 6 5 3 2 2 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_2x3_3_2_1_1 (by decide) sixMotion33x28
  exact E

private theorem sixNode33x287 : Both (rowsShape [6,5,4,3,2,2]) (six 7 6 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x286 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x288 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 5 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x287 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x97 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x288 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x289 : Both (rowsShape [6,5,4,3]) (six 6 5 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_1x3_3_2_1 (by decide) sixMotion33x26
  exact E

private theorem sixNode33x290 : Both (rowsShape [6,5,4,3,2,2]) (six 7 6 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x289 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x291 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 5 4 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x290 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x98 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x291 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x292 : Both (rowsShape [4,3,3,1]) (six 4 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom1x1 (by decide) sixMotion33x80
  exact E

private theorem sixNode33x293 : Both (rowsShape [6,5,3,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixNode33x292 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x81
  exact E

private theorem sixNode33x294 : Both (rowsShape [6,5,4,3,3,1,1]) (six 7 6 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x293 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x295 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 5 5 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x294 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x99 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 6 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x295 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x85 : ([3,3,2]++[3,1]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,2]++[3,1]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x296 : Both (rowsShape [3,3,3,2,1]) (six 4 3 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_1_1 (by decide) sixMotion33x85
  exact E

private theorem sixMotion33x86 : ([3,3,3,2,1]++[3,3]).Perm [3,3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,2,1]++[3,3]) [3,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x297 : Both (rowsShape [3,3,3,3,3,2,1]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixNode33x296 sixAtom3_3x2_2_2 (by decide) sixMotion33x86
  exact E

private theorem sixNode33x298 : Both (rowsShape [9,7,5]) (six 7 6 5 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x297 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x299 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 6 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x298 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x100 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x299 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x300 : Both (rowsShape [6,5,4,3]) (six 6 5 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion33x26
  exact E

private theorem sixNode33x301 : Both (rowsShape [6,5,4,3,2,2]) (six 7 6 5 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x300 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x302 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 6 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x301 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x101 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 7 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x302 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x87 : ([3,3,2,2]++[3,2]).Perm [6,6,3] ∨ ConjugateTable ([3,3,2,2]++[3,2]) [6,6,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x303 : Both (rowsShape [6,6,3]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[6,6,3]) sixAtom3_3_2_2x3_2_2_1_1_1 sixAtom3_2x2_2_1 (by decide) sixMotion33x87
  exact E

private theorem sixNode33x304 : Both (rowsShape [6,6,4,3,2,2]) (six 7 6 5 2 2 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x303 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion33x55
  exact E

private theorem sixNode33x305 : Both (rowsShape [9,7,5,3,2,2]) (six 8 7 6 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x304 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x102 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 7 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x305 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x306 : Both (rowsShape [6,5,3,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom3_2_1x2_2_2 (by decide) sixMotion33x64
  exact E

private theorem sixNode33x307 : Both (rowsShape [6,5,4,3,3,1,1]) (six 7 6 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x306 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x308 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 6 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x307 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x103 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 7 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x308 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x309 : Both (rowsShape [6,6,4,3]) (six 6 5 5 1 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_3_2x3_3_3 (by decide) sixMotion33x45
  exact E

private theorem sixNode33x310 : Both (rowsShape [6,5,4,3,2,2]) (six 7 6 6 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x309 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x311 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 7 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x310 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x104 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 8 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x311 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x88 : ([4,3,3]++[4,4,1,1]).Perm [7,5,5,3] ∨ ConjugateTable ([4,3,3]++[4,4,1,1]) [7,5,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x312 : Both (rowsShape [7,5,5,3]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion33x88
  exact E

private theorem sixMotion33x89 : ([7,5,5,3]++[2,1]).Perm [6,5,4,3,3,1,1] ∨ ConjugateTable ([7,5,5,3]++[2,1]) [6,5,4,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x313 : Both (rowsShape [6,5,4,3,3,1,1]) (six 7 6 6 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x312 sixAtom2_1x1_1_1 (by decide) sixMotion33x89
  exact E

private theorem sixNode33x314 : Both (rowsShape [9,7,5,3,2,1]) (six 8 7 7 3 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x313 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x105 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 8 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x314 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x315 : Both (rowsShape [6,6,4,3,2,2]) (six 7 6 6 2 1 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x309 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x29
  exact E

private theorem sixNode33x316 : Both (rowsShape [9,7,5,3,2,2]) (six 8 7 7 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x315 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x106 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 8 4 3 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x316 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x90 : ([4,3,3]++[4,4,1,1]).Perm [4,4,4,3,3,1,1] ∨ ConjugateTable ([4,3,3]++[4,4,1,1]) [4,4,4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x317 : Both (rowsShape [4,4,4,3,3,1,1]) (six 6 5 5 2 1 1) := by
  have E := six_join (w:=[4,4,4,3,3,1,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion33x90
  exact E

private theorem sixMotion33x91 : ([4,4,4,3,3,1,1]++[2,2]).Perm [9,7,5,3] ∨ ConjugateTable ([4,4,4,3,3,1,1]++[2,2]) [9,7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x318 : Both (rowsShape [9,7,5,3]) (six 7 6 6 3 1 1) := by
  have E := six_join (w:=[9,7,5,3]) sixNode33x317 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x91
  exact E

private theorem sixNode33x319 : Both (rowsShape [9,7,5,3,2,2]) (six 8 7 7 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x318 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x51
  exact E

private theorem sixPath33x107 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 8 5 2 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x319 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x92 : ([3,3,3,1]++[3,3,1]).Perm [7,5,5] ∨ ConjugateTable ([3,3,3,1]++[3,3,1]) [7,5,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x320 : Both (rowsShape [7,5,5]) (six 5 4 4 2 1 1) := by
  have E := six_join (w:=[7,5,5]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion33x92
  exact E

private theorem sixMotion33x93 : ([7,5,5]++[3,3,1,1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,5]++[3,3,1,1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x321 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 6 6 4 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode33x320 sixAtom3_3_1_1x2_2_2_2 (by decide) sixMotion33x93
  exact E

private theorem sixMotion33x94 : ([7,5,5,3,3,1,1]++[2,2]).Perm [9,7,5,3,3,1,1] ∨ ConjugateTable ([7,5,5,3,3,1,1]++[2,2]) [9,7,5,3,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x322 : Both (rowsShape [9,7,5,3,3,1,1]) (six 8 7 7 5 1 1) := by
  have E := six_join (w:=[9,7,5,3,3,1,1]) sixNode33x321 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x94
  exact E

private theorem sixPath33x108 : Both (rowsShape (finiteSourceRows 23)) (six 9 8 8 6 1 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x322 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x70
  exact E

private theorem sixNode33x323 : Both (rowsShape [3,3,3,3,2,2]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x4_4 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x324 : Both (rowsShape [9,7,5]) (six 7 7 2 2 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x323 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x325 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 3 3 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x324 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x109 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x325 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x326 : Both (rowsShape [3,3,3,3,3,1,1]) (six 6 6 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x3_3_1 (by decide) sixMotion33x42
  exact E

private theorem sixNode33x327 : Both (rowsShape [9,7,5]) (six 7 7 3 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x326 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x328 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 4 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x327 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x110 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x328 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x95 : ([3,3,3,1]++[2,2]).Perm [6,5,3] ∨ ConjugateTable ([3,3,3,1]++[2,2]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x329 : Both (rowsShape [6,5,3]) (six 5 5 1 1 1 1) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom2_2x2_2 (by decide) sixMotion33x95
  exact E

private theorem sixMotion33x96 : ([6,5,3]++[4,2,2]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,5,3]++[4,2,2]) [6,5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x330 : Both (rowsShape [6,5,4,3,2,2]) (six 7 7 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x329 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion33x96
  exact E

private theorem sixNode33x331 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 4 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x330 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x111 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x331 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x332 : Both (rowsShape [6,5,4,3]) (six 6 6 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom4_4x3_3_1_1 (by decide) sixMotion33x30
  exact E

private theorem sixNode33x333 : Both (rowsShape [6,5,4,3,2,2]) (six 7 7 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x332 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x334 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 4 4 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x333 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x112 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x334 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x335 : Both (rowsShape [3,3,3,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion33x85
  exact E

private theorem sixNode33x336 : Both (rowsShape [3,3,3,3,3,2,1]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixNode33x335 sixAtom3_3x2_2_2 (by decide) sixMotion33x86
  exact E

private theorem sixNode33x337 : Both (rowsShape [9,7,5]) (six 7 7 4 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x336 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x338 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 5 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x337 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x113 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x338 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x339 : Both (rowsShape [6,5,4,3]) (six 6 6 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4_2x4_4_2 (by decide) sixMotion33x53
  exact E

private theorem sixNode33x340 : Both (rowsShape [6,5,4,3,2,2]) (six 7 7 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x339 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x341 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 5 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x340 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x114 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x341 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x342 : Both (rowsShape [6,6,3]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[6,6,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_2x3_3_1 (by decide) sixMotion33x54
  exact E

private theorem sixNode33x343 : Both (rowsShape [6,6,4,3,2,2]) (six 7 7 4 2 2 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x342 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion33x55
  exact E

private theorem sixNode33x344 : Both (rowsShape [9,7,5,3,2,2]) (six 8 8 5 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x343 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x115 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 6 4 4 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x344 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x97 : ([4,3,3]++[2,2,1]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,3]++[2,2,1]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x345 : Both (rowsShape [6,5,3,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2_2_1x2_2_1 (by decide) sixMotion33x97
  exact E

private theorem sixNode33x346 : Both (rowsShape [6,5,4,3,3,1,1]) (six 7 7 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x345 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x347 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 5 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x346 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x116 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 6 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x347 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x348 : Both (rowsShape [6,6,4,3]) (six 6 6 4 1 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_2x4_4_2 (by decide) sixMotion33x28
  exact E

private theorem sixNode33x349 : Both (rowsShape [6,5,4,3,2,2]) (six 7 7 5 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x348 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x350 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 6 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x349 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x117 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 7 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x350 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x351 : Both (rowsShape [7,5,5,3]) (six 6 6 4 2 1 1) := by
  have E := six_join (w:=[7,5,5,3]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom4_4_1_1x3_3_3_1 (by decide) sixMotion33x88
  exact E

private theorem sixNode33x352 : Both (rowsShape [6,5,4,3,3,1,1]) (six 7 7 5 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x351 sixAtom2_1x1_1_1 (by decide) sixMotion33x89
  exact E

private theorem sixNode33x353 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 6 3 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x352 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x118 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 7 4 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x353 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x98 : ([4,3,1]++[2,1]).Perm [5,3,2,1] ∨ ConjugateTable ([4,3,1]++[2,1]) [5,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x354 : Both (rowsShape [5,3,2,1]) (six 3 3 2 1 1 1) := by
  have E := six_join (w:=[5,3,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion33x98
  exact E

private theorem sixMotion33x99 : ([5,3,2,1]++[3,3]).Perm [6,5,4,1,1] ∨ ConjugateTable ([5,3,2,1]++[3,3]) [6,5,4,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x355 : Both (rowsShape [6,5,4,1,1]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,1,1]) sixNode33x354 sixAtom3_3x2_2_2 (by decide) sixMotion33x99
  exact E

private theorem sixMotion33x100 : ([6,5,4,1,1]++[3,3]).Perm [6,5,4,3,3,1,1] ∨ ConjugateTable ([6,5,4,1,1]++[3,3]) [6,5,4,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x356 : Both (rowsShape [6,5,4,3,3,1,1]) (six 7 7 6 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x355 sixAtom3_3x2_2_2 (by decide) sixMotion33x100
  exact E

private theorem sixNode33x357 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 7 2 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x356 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x119 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 8 3 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x357 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x101 : ([4,2,2]++[4,3,2]).Perm [6,6,3,2] ∨ ConjugateTable ([4,2,2]++[4,3,2]) [6,6,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x358 : Both (rowsShape [6,6,3,2]) (six 5 5 4 1 1 1) := by
  have E := six_join (w:=[6,6,3,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_3_2x3_3_3 (by decide) sixMotion33x101
  exact E

private theorem sixNode33x359 : Both (rowsShape [6,6,4,3,2,2]) (six 7 7 6 1 1 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x358 sixAtom4_2x2_2_2 (by decide) sixMotion33x63
  exact E

private theorem sixNode33x360 : Both (rowsShape [9,7,5,3,2,2]) (six 8 8 7 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x359 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x120 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 8 3 3 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x360 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x102 : ([4,3,2]++[4,4,1]).Perm [4,4,4,3,2,1] ∨ ConjugateTable ([4,3,2]++[4,4,1]) [4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x361 : Both (rowsShape [4,4,4,3,2,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[4,4,4,3,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_1x3_3_3 (by decide) sixMotion33x102
  exact E

private theorem sixMotion33x103 : ([4,4,4,3,2,1]++[3,2,1]).Perm [9,7,5,3] ∨ ConjugateTable ([4,4,4,3,2,1]++[3,2,1]) [9,7,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x362 : Both (rowsShape [9,7,5,3]) (six 7 7 7 1 1 1) := by
  have E := six_join (w:=[9,7,5,3]) sixNode33x361 sixAtom3_2_1x2_2_2 (by decide) sixMotion33x103
  exact E

private theorem sixMotion33x104 : ([9,7,5,3]++[2,1]).Perm [9,7,5,3,2,1] ∨ ConjugateTable ([9,7,5,3]++[2,1]) [9,7,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x363 : Both (rowsShape [9,7,5,3,2,1]) (six 8 8 8 1 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x362 sixAtom2_1x1_1_1 (by decide) sixMotion33x104
  exact E

private theorem sixPath33x121 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 9 2 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x363 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x364 : Both (rowsShape [9,7,5,3,2,2]) (six 8 8 8 2 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x362 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x51
  exact E

private theorem sixPath33x122 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 9 3 2 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x364 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixMotion33x105 : ([4,3,1,1]++[3,3,3]).Perm [7,5,5,1] ∨ ConjugateTable ([4,3,1,1]++[3,3,3]) [7,5,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x365 : Both (rowsShape [7,5,5,1]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,5,5,1]) sixAtom4_3_1_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion33x105
  exact E

private theorem sixMotion33x106 : ([7,5,5,1]++[3,3,1]).Perm [7,5,5,3,3,1,1] ∨ ConjugateTable ([7,5,5,1]++[3,3,1]) [7,5,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x366 : Both (rowsShape [7,5,5,3,3,1,1]) (six 7 7 7 2 1 1) := by
  have E := six_join (w:=[7,5,5,3,3,1,1]) sixNode33x365 sixAtom3_3_1x2_2_2_1 (by decide) sixMotion33x106
  exact E

private theorem sixNode33x367 : Both (rowsShape [9,7,5,3,3,1,1]) (six 8 8 8 3 1 1) := by
  have E := six_join (w:=[9,7,5,3,3,1,1]) sixNode33x366 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x94
  exact E

private theorem sixPath33x123 : Both (rowsShape (finiteSourceRows 23)) (six 9 9 9 4 1 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x367 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x70
  exact E

private theorem sixMotion33x107 : ([3,3,2]++[3]).Perm [3,3,3,2] ∨ ConjugateTable ([3,3,2]++[3]) [3,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x368 : Both (rowsShape [3,3,3,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion33x107
  exact E

private theorem sixMotion33x108 : ([3,3,3,2]++[3,1]).Perm [3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,2]++[3,1]) [3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x369 : Both (rowsShape [3,3,3,3,2,1]) (six 7 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,1]) sixNode33x368 sixAtom3_1x2_2 (by decide) sixMotion33x108
  exact E

private theorem sixNode33x370 : Both (rowsShape [9,7,5]) (six 8 5 2 2 2 2) := by
  have E := six_join (w:=[9,7,5]) sixNode33x369 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x6
  exact E

private theorem sixNode33x371 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 3 3 3 3) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x370 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x124 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 4 4 4 4) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x371 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x109 : ([3,3,3,2]++[3,2]).Perm [3,3,3,3,2,2] ∨ ConjugateTable ([3,3,3,2]++[3,2]) [3,3,3,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x372 : Both (rowsShape [3,3,3,3,2,2]) (six 7 4 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixNode33x368 sixAtom3_2x2_2_1 (by decide) sixMotion33x109
  exact E

private theorem sixNode33x373 : Both (rowsShape [9,7,5]) (six 8 5 3 2 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x372 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x374 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 4 3 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x373 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x125 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 5 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x374 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x110 : ([3,3,3,1]++[3,3]).Perm [3,3,3,3,3,1] ∨ ConjugateTable ([3,3,3,1]++[3,3]) [3,3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x375 : Both (rowsShape [3,3,3,3,3,1]) (six 6 4 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3x3_1_1_1 (by decide) sixMotion33x110
  exact E

private theorem sixMotion33x111 : ([3,3,3,3,3,1]++[1]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,3,3,1]++[1]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x376 : Both (rowsShape [3,3,3,3,3,1,1]) (six 7 4 2 2 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixNode33x375 sixAtom1x1 (by decide) sixMotion33x111
  exact E

private theorem sixNode33x377 : Both (rowsShape [9,7,5]) (six 8 5 3 3 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x376 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x378 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 4 4 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x377 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x126 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 5 5 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x378 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x112 : ([3,3,2]++[3]).Perm [4,4,3] ∨ ConjugateTable ([3,3,2]++[3]) [4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x379 : Both (rowsShape [4,4,3]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3x3 (by decide) sixMotion33x112
  exact E

private theorem sixMotion33x113 : ([4,4,3]++[4,2,1]).Perm [6,5,4,3] ∨ ConjugateTable ([4,4,3]++[4,2,1]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x380 : Both (rowsShape [6,5,4,3]) (six 7 4 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,3]) sixNode33x379 sixAtom4_2_1x2_2_1_1_1 (by decide) sixMotion33x113
  exact E

private theorem sixNode33x381 : Both (rowsShape [6,5,4,3,2,2]) (six 8 5 3 3 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x380 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x382 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 4 4 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x381 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x127 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 5 5 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x382 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x383 : Both (rowsShape [6,4,3]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[6,4,3]) sixAtom3_3_2_1x4_1_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion33x84
  exact E

private theorem sixNode33x384 : Both (rowsShape [6,6,4,3,2,2]) (six 8 5 3 3 3 1) := by
  have E := six_join (w:=[6,6,4,3,2,2]) sixNode33x383 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion33x18
  exact E

private theorem sixNode33x385 : Both (rowsShape [9,7,5,3,2,2]) (six 9 6 4 4 4 1) := by
  have E := six_join (w:=[9,7,5,3,2,2]) sixNode33x384 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x19
  exact E

private theorem sixPath33x128 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 5 5 5 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x385 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x20
  exact E

private theorem sixNode33x386 : Both (rowsShape [3,3,3,1,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,1,1]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion33x35
  exact E

private theorem sixNode33x387 : Both (rowsShape [3,3,3,3,3,1,1]) (six 7 4 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixNode33x386 sixAtom3_3x2_2_2 (by decide) sixMotion33x77
  exact E

private theorem sixNode33x388 : Both (rowsShape [9,7,5]) (six 8 5 4 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x387 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x389 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 5 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x388 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x129 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 6 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x389 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x114 : ([4,4,3]++[4,2,2]).Perm [6,6,4,3] ∨ ConjugateTable ([4,4,3]++[4,2,2]) [6,6,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x390 : Both (rowsShape [6,6,4,3]) (six 7 4 3 2 2 1) := by
  have E := six_join (w:=[6,6,4,3]) sixNode33x379 sixAtom4_2_2x2_2_2_1_1 (by decide) sixMotion33x114
  exact E

private theorem sixNode33x391 : Both (rowsShape [6,5,4,3,2,2]) (six 8 5 4 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x390 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x392 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 5 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x391 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x130 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 6 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x392 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x393 : Both (rowsShape [4,4,2,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,4,2,1]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion33x78
  exact E

private theorem sixNode33x394 : Both (rowsShape [6,5,4,3]) (six 7 4 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixNode33x393 sixAtom4_3x2_2_2_1 (by decide) sixMotion33x79
  exact E

private theorem sixNode33x395 : Both (rowsShape [6,5,4,3,2,2]) (six 8 5 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x394 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x396 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 5 4 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x395 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x131 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 6 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x396 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x397 : Both (rowsShape [4,3,3,1]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,1]) sixAtom4_3_3x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion33x80
  exact E

private theorem sixNode33x398 : Both (rowsShape [6,5,3,1]) (six 6 3 2 2 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixNode33x397 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x81
  exact E

private theorem sixNode33x399 : Both (rowsShape [6,5,4,3,3,1,1]) (six 8 5 4 4 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x398 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x400 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 5 5 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x399 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x132 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 6 6 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x400 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x115 : ([3,3,3,1]++[2]).Perm [3,3,3,2,1] ∨ ConjugateTable ([3,3,3,1]++[2]) [3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x401 : Both (rowsShape [3,3,3,2,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_3_1x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion33x115
  exact E

private theorem sixNode33x402 : Both (rowsShape [3,3,3,3,3,2,1]) (six 7 4 4 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixNode33x401 sixAtom3_3x2_2_2 (by decide) sixMotion33x86
  exact E

private theorem sixNode33x403 : Both (rowsShape [9,7,5]) (six 8 5 5 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x402 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x404 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 6 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x403 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x133 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 7 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x404 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x116 : ([4,3,3]++[2]).Perm [4,4,3,1] ∨ ConjugateTable ([4,3,3]++[2]) [4,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x405 : Both (rowsShape [4,4,3,1]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion33x116
  exact E

private theorem sixMotion33x117 : ([4,4,3,1]++[4,2]).Perm [6,5,4,3] ∨ ConjugateTable ([4,4,3,1]++[4,2]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x406 : Both (rowsShape [6,5,4,3]) (six 7 4 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixNode33x405 sixAtom4_2x2_2_2 (by decide) sixMotion33x117
  exact E

private theorem sixNode33x407 : Both (rowsShape [6,5,4,3,2,2]) (six 8 5 5 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x406 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x408 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 6 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x407 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x134 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 7 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x408 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x118 : ([4,3,3]++[2]).Perm [4,3,3,2] ∨ ConjugateTable ([4,3,3]++[2]) [4,3,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x409 : Both (rowsShape [4,3,3,2]) (six 5 2 2 1 1 1) := by
  have E := six_join (w:=[4,3,3,2]) sixAtom4_3_3x3_2_2_1_1_1 sixAtom2x2 (by decide) sixMotion33x118
  exact E

private theorem sixMotion33x119 : ([4,3,3,2]++[2,1]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,3,2]++[2,1]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x410 : Both (rowsShape [6,5,3,1]) (six 6 3 3 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixNode33x409 sixAtom2_1x1_1_1 (by decide) sixMotion33x119
  exact E

private theorem sixNode33x411 : Both (rowsShape [6,5,4,3,3,1,1]) (six 8 5 5 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x410 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x412 : Both (rowsShape [9,7,5,3,2,1]) (six 9 6 6 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x411 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x135 : Both (rowsShape (finiteSourceRows 23)) (six 10 7 7 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x412 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x413 : Both (rowsShape [3,3,3,3,2,2]) (six 7 5 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2x5_3 (by decide) sixMotion33x14
  exact E

private theorem sixNode33x414 : Both (rowsShape [9,7,5]) (six 8 6 2 2 2 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x413 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x15
  exact E

private theorem sixNode33x415 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 3 3 3 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x414 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x136 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 4 4 4 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x415 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x416 : Both (rowsShape [3,3,3,3,3,1,1]) (six 7 5 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x4_2_1_1_1_1 sixAtom3_3_1x3_3_1 (by decide) sixMotion33x42
  exact E

private theorem sixNode33x417 : Both (rowsShape [9,7,5]) (six 8 6 3 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x416 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x418 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 4 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x417 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x137 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 5 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x418 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x419 : Both (rowsShape [6,6,4,3]) (six 7 5 2 2 2 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_3_2x3_3_1_1_1 (by decide) sixMotion33x45
  exact E

private theorem sixNode33x420 : Both (rowsShape [6,5,4,3,2,2]) (six 8 6 3 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x419 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x421 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 4 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x420 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x138 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 5 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x421 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x422 : Both (rowsShape [6,5,4,3]) (six 7 5 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_3_1x3_3_1_1 (by decide) sixMotion33x43
  exact E

private theorem sixNode33x423 : Both (rowsShape [6,5,4,3,2,2]) (six 8 6 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x422 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x424 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 4 4 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x423 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x139 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 5 5 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x424 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x425 : Both (rowsShape [3,3,3,2,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion33x115
  exact E

private theorem sixNode33x426 : Both (rowsShape [3,3,3,3,3,2,1]) (six 7 5 3 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixNode33x425 sixAtom3_3x2_2_2 (by decide) sixMotion33x86
  exact E

private theorem sixNode33x427 : Both (rowsShape [9,7,5]) (six 8 6 4 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x426 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x428 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 5 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x427 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x140 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 6 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x428 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x429 : Both (rowsShape [4,4,3,1]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,3,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion33x116
  exact E

private theorem sixNode33x430 : Both (rowsShape [6,5,4,3]) (six 7 5 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixNode33x429 sixAtom4_2x2_2_2 (by decide) sixMotion33x117
  exact E

private theorem sixNode33x431 : Both (rowsShape [6,5,4,3,2,2]) (six 8 6 4 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x430 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x432 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 5 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x431 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x141 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 6 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x432 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x433 : Both (rowsShape [4,3,3,2]) (six 5 3 1 1 1 1) := by
  have E := six_join (w:=[4,3,3,2]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom2x2 (by decide) sixMotion33x118
  exact E

private theorem sixNode33x434 : Both (rowsShape [6,5,3,1]) (six 6 4 2 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixNode33x433 sixAtom2_1x1_1_1 (by decide) sixMotion33x119
  exact E

private theorem sixNode33x435 : Both (rowsShape [6,5,4,3,3,1,1]) (six 8 6 4 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x434 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x436 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 5 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x435 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x142 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 6 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x436 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x437 : Both (rowsShape [6,6,4,3]) (six 7 5 4 1 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_3_2x3_3_3 (by decide) sixMotion33x45
  exact E

private theorem sixNode33x438 : Both (rowsShape [6,5,4,3,2,2]) (six 8 6 5 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x437 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x439 : Both (rowsShape [9,7,5,3,2,1]) (six 9 7 6 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x438 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x143 : Both (rowsShape (finiteSourceRows 23)) (six 10 8 7 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x439 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x440 : Both (rowsShape [3,3,3,3,3,1,1]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_1x4_3 (by decide) sixMotion33x42
  exact E

private theorem sixNode33x441 : Both (rowsShape [9,7,5]) (six 8 7 2 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x440 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x442 : Both (rowsShape [9,7,5,3,2,1]) (six 9 8 3 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x441 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x144 : Both (rowsShape (finiteSourceRows 23)) (six 10 9 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x442 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x120 : ([3,3,3,1]++[3,2]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,1]++[3,2]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x443 : Both (rowsShape [6,5,4]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion33x120
  exact E

private theorem sixMotion33x121 : ([6,5,4]++[3,2,2]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,5,4]++[3,2,2]) [6,5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x444 : Both (rowsShape [6,5,4,3,2,2]) (six 8 7 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x443 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion33x121
  exact E

private theorem sixNode33x445 : Both (rowsShape [9,7,5,3,2,1]) (six 9 8 3 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x444 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x145 : Both (rowsShape (finiteSourceRows 23)) (six 10 9 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x445 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x446 : Both (rowsShape [3,3,3,3,3,2,1]) (six 7 6 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixAtom3_3_2_1x3_2_1_1_1_1 sixAtom3_3_3x4_4_1 (by decide) sixMotion33x60
  exact E

private theorem sixNode33x447 : Both (rowsShape [9,7,5]) (six 8 7 3 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x446 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x448 : Both (rowsShape [9,7,5,3,2,1]) (six 9 8 4 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x447 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x146 : Both (rowsShape (finiteSourceRows 23)) (six 10 9 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x448 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x449 : Both (rowsShape [6,5,4,3]) (six 7 6 2 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_1x4_4_1 (by decide) sixMotion33x26
  exact E

private theorem sixNode33x450 : Both (rowsShape [6,5,4,3,2,2]) (six 8 7 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x449 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x451 : Both (rowsShape [9,7,5,3,2,1]) (six 9 8 4 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x450 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x147 : Both (rowsShape (finiteSourceRows 23)) (six 10 9 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x451 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x452 : Both (rowsShape [6,5,3,1]) (six 6 5 1 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixNode33x292 sixAtom2_2x2_2 (by decide) sixMotion33x81
  exact E

private theorem sixNode33x453 : Both (rowsShape [6,5,4,3,3,1,1]) (six 8 7 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x452 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x454 : Both (rowsShape [9,7,5,3,2,1]) (six 9 8 4 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x453 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x148 : Both (rowsShape (finiteSourceRows 23)) (six 10 9 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x454 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x455 : Both (rowsShape [6,6,4,3]) (six 7 6 3 1 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_2x4_4_2 (by decide) sixMotion33x28
  exact E

private theorem sixNode33x456 : Both (rowsShape [6,5,4,3,2,2]) (six 8 7 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x455 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x457 : Both (rowsShape [9,7,5,3,2,1]) (six 9 8 5 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x456 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x149 : Both (rowsShape (finiteSourceRows 23)) (six 10 9 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x457 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x122 : ([3,3,3,1]++[3,3,2]).Perm [3,3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,1]++[3,3,2]) [3,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x458 : Both (rowsShape [3,3,3,3,3,2,1]) (six 7 7 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3_3_2x4_4 (by decide) sixMotion33x122
  exact E

private theorem sixNode33x459 : Both (rowsShape [9,7,5]) (six 8 8 2 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x458 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x460 : Both (rowsShape [9,7,5,3,2,1]) (six 9 9 3 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x459 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x150 : Both (rowsShape (finiteSourceRows 23)) (six 10 10 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x460 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x461 : Both (rowsShape [6,5,4,3]) (six 7 7 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_3_2_1x3_3_1_1_1_1 sixAtom4_4x4_4 (by decide) sixMotion33x30
  exact E

private theorem sixNode33x462 : Both (rowsShape [6,5,4,3,2,2]) (six 8 8 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x461 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x463 : Both (rowsShape [9,7,5,3,2,1]) (six 9 9 3 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x462 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x151 : Both (rowsShape (finiteSourceRows 23)) (six 10 10 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x463 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x123 : ([4,2,2]++[4,3,1]).Perm [6,5,3,2] ∨ ConjugateTable ([4,2,2]++[4,3,1]) [6,5,3,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x464 : Both (rowsShape [6,5,3,2]) (six 6 6 1 1 1 1) := by
  have E := six_join (w:=[6,5,3,2]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom4_3_1x4_4 (by decide) sixMotion33x123
  exact E

private theorem sixMotion33x124 : ([6,5,3,2]++[4,2]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,5,3,2]++[4,2]) [6,5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x465 : Both (rowsShape [6,5,4,3,2,2]) (six 8 8 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x464 sixAtom4_2x2_2_2 (by decide) sixMotion33x124
  exact E

private theorem sixNode33x466 : Both (rowsShape [9,7,5,3,2,1]) (six 9 9 4 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x465 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x152 : Both (rowsShape (finiteSourceRows 23)) (six 10 10 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x466 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x125 : ([3,3,2,1]++[3,3,3]).Perm [7,6,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3]) [7,6,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x467 : Both (rowsShape [7,6,5]) (six 5 5 5 1 1 1) := by
  have E := six_join (w:=[7,6,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3x3_3_3 (by decide) sixMotion33x125
  exact E

private theorem sixMotion33x126 : ([7,6,5]++[3,3]).Perm [5,5,5,3,3,2,1] ∨ ConjugateTable ([7,6,5]++[3,3]) [5,5,5,3,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x468 : Both (rowsShape [5,5,5,3,3,2,1]) (six 7 7 7 1 1 1) := by
  have E := six_join (w:=[5,5,5,3,3,2,1]) sixNode33x467 sixAtom3_3x2_2_2 (by decide) sixMotion33x126
  exact E

private theorem sixMotion33x127 : ([5,5,5,3,3,2,1]++[2,1]).Perm [9,7,5,3,3] ∨ ConjugateTable ([5,5,5,3,3,2,1]++[2,1]) [9,7,5,3,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x469 : Both (rowsShape [9,7,5,3,3]) (six 8 8 8 1 1 1) := by
  have E := six_join (w:=[9,7,5,3,3]) sixNode33x468 sixAtom2_1x1_1_1 (by decide) sixMotion33x127
  exact E

private theorem sixMotion33x128 : ([9,7,5,3,3]++[2,1]).Perm [9,7,5,3,3,2,1] ∨ ConjugateTable ([9,7,5,3,3]++[2,1]) [9,7,5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x470 : Both (rowsShape [9,7,5,3,3,2,1]) (six 9 9 9 1 1 1) := by
  have E := six_join (w:=[9,7,5,3,3,2,1]) sixNode33x469 sixAtom2_1x1_1_1 (by decide) sixMotion33x128
  exact E

private theorem sixMotion33x129 : ([9,7,5,3,3,2,1]++[2,1]).Perm (finiteSourceRows 23) ∨ ConjugateTable ([9,7,5,3,3,2,1]++[2,1]) (finiteSourceRows 23) :=
  by decide +kernel

private theorem sixPath33x153 : Both (rowsShape (finiteSourceRows 23)) (six 10 10 10 1 1 1) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x470 sixAtom2_1x1_1_1 (by decide) sixMotion33x129
  exact E

private theorem sixMotion33x130 : ([3,3,3,1]++[3]).Perm [3,3,3,3,1] ∨ ConjugateTable ([3,3,3,1]++[3]) [3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x471 : Both (rowsShape [3,3,3,3,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,1]) sixAtom3_3_3_1x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion33x130
  exact E

private theorem sixMotion33x131 : ([3,3,3,3,1]++[3,1]).Perm [3,3,3,3,3,1,1] ∨ ConjugateTable ([3,3,3,3,1]++[3,1]) [3,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x472 : Both (rowsShape [3,3,3,3,3,1,1]) (six 8 5 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,1,1]) sixNode33x471 sixAtom3_1x2_2 (by decide) sixMotion33x131
  exact E

private theorem sixNode33x473 : Both (rowsShape [9,7,5]) (six 9 6 2 2 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x472 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x40
  exact E

private theorem sixNode33x474 : Both (rowsShape [9,7,5,3,2,1]) (six 10 7 3 3 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x473 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x154 : Both (rowsShape (finiteSourceRows 23)) (six 11 8 4 4 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x474 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x132 : ([3,3,3,2]++[3,1]).Perm [6,5,4] ∨ ConjugateTable ([3,3,3,2]++[3,1]) [6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x475 : Both (rowsShape [6,5,4]) (six 7 4 1 1 1 1) := by
  have E := six_join (w:=[6,5,4]) sixNode33x368 sixAtom3_1x2_2 (by decide) sixMotion33x132
  exact E

private theorem sixNode33x476 : Both (rowsShape [6,5,4,3,2,2]) (six 9 6 2 2 2 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x475 sixAtom3_2_2x2_2_1_1_1 (by decide) sixMotion33x121
  exact E

private theorem sixNode33x477 : Both (rowsShape [9,7,5,3,2,1]) (six 10 7 3 3 3 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x476 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x155 : Both (rowsShape (finiteSourceRows 23)) (six 11 8 4 4 4 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x477 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x133 : ([3,3,3,3,1]++[3,2]).Perm [3,3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,3,1]++[3,2]) [3,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x478 : Both (rowsShape [3,3,3,3,3,2,1]) (six 8 5 2 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixNode33x471 sixAtom3_2x2_2_1 (by decide) sixMotion33x133
  exact E

private theorem sixNode33x479 : Both (rowsShape [9,7,5]) (six 9 6 3 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x478 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x480 : Both (rowsShape [9,7,5,3,2,1]) (six 10 7 4 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x479 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x156 : Both (rowsShape (finiteSourceRows 23)) (six 11 8 5 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x480 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x134 : ([4,3,3]++[3]).Perm [4,4,4,1] ∨ ConjugateTable ([4,3,3]++[3]) [4,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x481 : Both (rowsShape [4,4,4,1]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[4,4,4,1]) sixAtom4_3_3x3_3_1_1_1_1 sixAtom3x3 (by decide) sixMotion33x134
  exact E

private theorem sixMotion33x135 : ([4,4,4,1]++[3,2]).Perm [6,5,4,3] ∨ ConjugateTable ([4,4,4,1]++[3,2]) [6,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x482 : Both (rowsShape [6,5,4,3]) (six 8 5 2 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixNode33x481 sixAtom3_2x2_2_1 (by decide) sixMotion33x135
  exact E

private theorem sixNode33x483 : Both (rowsShape [6,5,4,3,2,2]) (six 9 6 3 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x482 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x484 : Both (rowsShape [9,7,5,3,2,1]) (six 10 7 4 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x483 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x157 : Both (rowsShape (finiteSourceRows 23)) (six 11 8 5 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x484 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x485 : Both (rowsShape [4,3,2,2]) (six 5 2 1 1 1 1) := by
  have E := six_join (w:=[4,3,2,2]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom1x1 (by decide) sixMotion33x82
  exact E

private theorem sixMotion33x136 : ([4,3,2,2]++[3,1]).Perm [6,5,3,1] ∨ ConjugateTable ([4,3,2,2]++[3,1]) [6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x486 : Both (rowsShape [6,5,3,1]) (six 7 4 1 1 1 1) := by
  have E := six_join (w:=[6,5,3,1]) sixNode33x485 sixAtom3_1x2_2 (by decide) sixMotion33x136
  exact E

private theorem sixNode33x487 : Both (rowsShape [6,5,4,3,3,1,1]) (six 9 6 3 3 1 1) := by
  have E := six_join (w:=[6,5,4,3,3,1,1]) sixNode33x486 sixAtom4_3_1x2_2_2_2 (by decide) sixMotion33x47
  exact E

private theorem sixNode33x488 : Both (rowsShape [9,7,5,3,2,1]) (six 10 7 4 4 1 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x487 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x48
  exact E

private theorem sixPath33x158 : Both (rowsShape (finiteSourceRows 23)) (six 11 8 5 5 2 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x488 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x489 : Both (rowsShape [6,6,4,3]) (six 8 5 3 1 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixNode33x379 sixAtom4_2_2x3_3_2 (by decide) sixMotion33x114
  exact E

private theorem sixNode33x490 : Both (rowsShape [6,5,4,3,2,2]) (six 9 6 4 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x489 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x491 : Both (rowsShape [9,7,5,3,2,1]) (six 10 7 5 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x490 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x159 : Both (rowsShape (finiteSourceRows 23)) (six 11 8 6 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x491 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x492 : Both (rowsShape [3,3,3,3,2]) (six 6 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3x4_2 (by decide) sixMotion33x71
  exact E

private theorem sixMotion33x137 : ([3,3,3,3,2]++[3,1]).Perm [3,3,3,3,3,2,1] ∨ ConjugateTable ([3,3,3,3,2]++[3,1]) [3,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x493 : Both (rowsShape [3,3,3,3,3,2,1]) (six 8 6 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,3,2,1]) sixNode33x492 sixAtom3_1x2_2 (by decide) sixMotion33x137
  exact E

private theorem sixNode33x494 : Both (rowsShape [9,7,5]) (six 9 7 2 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x493 sixAtom2_1x1_1_1 (by decide) sixMotion33x61
  exact E

private theorem sixNode33x495 : Both (rowsShape [9,7,5,3,2,1]) (six 10 8 3 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x494 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x160 : Both (rowsShape (finiteSourceRows 23)) (six 11 9 4 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x495 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x496 : Both (rowsShape [6,5,4,3]) (six 8 6 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,3]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_3_1x4_4 (by decide) sixMotion33x43
  exact E

private theorem sixNode33x497 : Both (rowsShape [6,5,4,3,2,2]) (six 9 7 2 2 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x496 sixAtom2_2x1_1_1_1 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x498 : Both (rowsShape [9,7,5,3,2,1]) (six 10 8 3 3 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x497 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x161 : Both (rowsShape (finiteSourceRows 23)) (six 11 9 4 4 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x498 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x499 : Both (rowsShape [6,6,4,3]) (six 8 6 2 1 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixAtom4_4_2x4_2_1_1_1_1 sixAtom4_3_2x4_4_1 (by decide) sixMotion33x45
  exact E

private theorem sixNode33x500 : Both (rowsShape [6,5,4,3,2,2]) (six 9 7 3 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x499 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x501 : Both (rowsShape [9,7,5,3,2,1]) (six 10 8 4 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x500 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x162 : Both (rowsShape (finiteSourceRows 23)) (six 11 9 5 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x501 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x138 : ([3,3,2]++[3,2]).Perm [3,3,3,2,2] ∨ ConjugateTable ([3,3,2]++[3,2]) [3,3,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x502 : Both (rowsShape [3,3,3,2,2]) (six 5 4 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x3_2 (by decide) sixMotion33x138
  exact E

private theorem sixMotion33x139 : ([3,3,3,2,2]++[3,1]).Perm [3,3,3,3,2,2,1] ∨ ConjugateTable ([3,3,3,2,2]++[3,1]) [3,3,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x503 : Both (rowsShape [3,3,3,3,2,2,1]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2,1]) sixNode33x502 sixAtom3_1x2_2 (by decide) sixMotion33x139
  exact E

private theorem sixMotion33x140 : ([3,3,3,3,2,2,1]++[3,1]).Perm [9,7,5] ∨ ConjugateTable ([3,3,3,3,2,2,1]++[3,1]) [9,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x504 : Both (rowsShape [9,7,5]) (six 9 8 1 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x503 sixAtom3_1x2_2 (by decide) sixMotion33x140
  exact E

private theorem sixNode33x505 : Both (rowsShape [9,7,5,3,2,1]) (six 10 9 2 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x504 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x163 : Both (rowsShape (finiteSourceRows 23)) (six 11 10 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x505 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixMotion33x141 : ([4,3,2]++[4,3,1]).Perm [6,5,4,2] ∨ ConjugateTable ([4,3,2]++[4,3,1]) [6,5,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode33x506 : Both (rowsShape [6,5,4,2]) (six 7 6 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,2]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_3_1x4_4 (by decide) sixMotion33x141
  exact E

private theorem sixMotion33x142 : ([6,5,4,2]++[3,2]).Perm [6,5,4,3,2,2] ∨ ConjugateTable ([6,5,4,2]++[3,2]) [6,5,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode33x507 : Both (rowsShape [6,5,4,3,2,2]) (six 9 8 2 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x506 sixAtom3_2x2_2_1 (by decide) sixMotion33x142
  exact E

private theorem sixNode33x508 : Both (rowsShape [9,7,5,3,2,1]) (six 10 9 3 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x507 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x164 : Both (rowsShape (finiteSourceRows 23)) (six 11 10 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x508 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x509 : Both (rowsShape [6,5,4,3,2,2]) (six 9 9 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x461 sixAtom2_2x2_2 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x510 : Both (rowsShape [9,7,5,3,2,1]) (six 10 10 2 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x509 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x165 : Both (rowsShape (finiteSourceRows 23)) (six 11 11 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x510 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x511 : Both (rowsShape [3,3,3,2,2]) (six 6 3 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,2,2]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2x4_1 (by decide) sixMotion33x138
  exact E

private theorem sixNode33x512 : Both (rowsShape [3,3,3,3,2,2,1]) (six 8 5 1 1 1 1) := by
  have E := six_join (w:=[3,3,3,3,2,2,1]) sixNode33x511 sixAtom3_1x2_2 (by decide) sixMotion33x139
  exact E

private theorem sixNode33x513 : Both (rowsShape [9,7,5]) (six 10 7 1 1 1 1) := by
  have E := six_join (w:=[9,7,5]) sixNode33x512 sixAtom3_1x2_2 (by decide) sixMotion33x140
  exact E

private theorem sixNode33x514 : Both (rowsShape [9,7,5,3,2,1]) (six 11 8 2 2 2 2) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x513 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x1
  exact E

private theorem sixPath33x166 : Both (rowsShape (finiteSourceRows 23)) (six 12 9 3 3 3 3) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x514 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x515 : Both (rowsShape [6,6,4,3]) (six 9 6 1 1 1 1) := by
  have E := six_join (w:=[6,6,4,3]) sixNode33x379 sixAtom4_2_2x4_4 (by decide) sixMotion33x114
  exact E

private theorem sixNode33x516 : Both (rowsShape [6,5,4,3,2,2]) (six 10 7 2 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x515 sixAtom2_1x1_1_1 (by decide) sixMotion33x56
  exact E

private theorem sixNode33x517 : Both (rowsShape [9,7,5,3,2,1]) (six 11 8 3 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x516 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x167 : Both (rowsShape (finiteSourceRows 23)) (six 12 9 4 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x517 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

private theorem sixNode33x518 : Both (rowsShape [6,5,4,3,2,2]) (six 10 8 1 1 1 1) := by
  have E := six_join (w:=[6,5,4,3,2,2]) sixNode33x496 sixAtom2_2x2_2 (by decide) sixMotion33x27
  exact E

private theorem sixNode33x519 : Both (rowsShape [9,7,5,3,2,1]) (six 11 9 2 2 2 1) := by
  have E := six_join (w:=[9,7,5,3,2,1]) sixNode33x518 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion33x13
  exact E

private theorem sixPath33x168 : Both (rowsShape (finiteSourceRows 23)) (six 12 10 3 3 3 2) := by
  have E := six_join (w:=(finiteSourceRows 23)) sixNode33x519 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion33x2
  exact E

theorem sixEx33_valid : ∀ x ∈ sixEx33, SixLabel.valid 23 x := by
  simp only [sixEx33,List.forall_mem_cons]
  exact ⟨sixPath33x0,
    sixPath33x1,
    sixPath33x2,
    sixPath33x3,
    sixPath33x4,
    sixPath33x5,
    sixPath33x6,
    sixPath33x7,
    sixPath33x8,
    sixPath33x9,
    sixPath33x10,
    sixPath33x11,
    sixPath33x12,
    sixPath33x13,
    sixPath33x14,
    sixPath33x15,
    sixPath33x16,
    sixPath33x17,
    sixPath33x18,
    sixPath33x19,
    sixPath33x20,
    sixPath33x21,
    sixPath33x22,
    sixPath33x23,
    sixPath33x24,
    sixPath33x25,
    sixPath33x26,
    sixPath33x27,
    sixPath33x28,
    sixPath33x29,
    sixPath33x30,
    sixPath33x31,
    sixPath33x32,
    sixPath33x33,
    sixPath33x34,
    sixPath33x35,
    sixPath33x36,
    sixPath33x37,
    sixPath33x38,
    sixPath33x39,
    sixPath33x40,
    sixPath33x41,
    sixPath33x42,
    sixPath33x43,
    sixPath33x44,
    sixPath33x45,
    sixPath33x46,
    sixPath33x47,
    sixPath33x48,
    sixPath33x49,
    sixPath33x50,
    sixPath33x51,
    sixPath33x52,
    sixPath33x53,
    sixPath33x54,
    sixPath33x55,
    sixPath33x56,
    sixPath33x57,
    sixPath33x58,
    sixPath33x59,
    sixPath33x60,
    sixPath33x61,
    sixPath33x62,
    sixPath33x63,
    sixPath33x64,
    sixPath33x65,
    sixPath33x66,
    sixPath33x67,
    sixPath33x68,
    sixPath33x69,
    sixPath33x70,
    sixPath33x71,
    sixPath33x72,
    sixPath33x73,
    sixPath33x74,
    sixPath33x75,
    sixPath33x76,
    sixPath33x77,
    sixPath33x78,
    sixPath33x79,
    sixPath33x80,
    sixPath33x81,
    sixPath33x82,
    sixPath33x83,
    sixPath33x84,
    sixPath33x85,
    sixPath33x86,
    sixPath33x87,
    sixPath33x88,
    sixPath33x89,
    sixPath33x90,
    sixPath33x91,
    sixPath33x92,
    sixPath33x93,
    sixPath33x94,
    sixPath33x95,
    sixPath33x96,
    sixPath33x97,
    sixPath33x98,
    sixPath33x99,
    sixPath33x100,
    sixPath33x101,
    sixPath33x102,
    sixPath33x103,
    sixPath33x104,
    sixPath33x105,
    sixPath33x106,
    sixPath33x107,
    sixPath33x108,
    sixPath33x109,
    sixPath33x110,
    sixPath33x111,
    sixPath33x112,
    sixPath33x113,
    sixPath33x114,
    sixPath33x115,
    sixPath33x116,
    sixPath33x117,
    sixPath33x118,
    sixPath33x119,
    sixPath33x120,
    sixPath33x121,
    sixPath33x122,
    sixPath33x123,
    sixPath33x124,
    sixPath33x125,
    sixPath33x126,
    sixPath33x127,
    sixPath33x128,
    sixPath33x129,
    sixPath33x130,
    sixPath33x131,
    sixPath33x132,
    sixPath33x133,
    sixPath33x134,
    sixPath33x135,
    sixPath33x136,
    sixPath33x137,
    sixPath33x138,
    sixPath33x139,
    sixPath33x140,
    sixPath33x141,
    sixPath33x142,
    sixPath33x143,
    sixPath33x144,
    sixPath33x145,
    sixPath33x146,
    sixPath33x147,
    sixPath33x148,
    sixPath33x149,
    sixPath33x150,
    sixPath33x151,
    sixPath33x152,
    sixPath33x153,
    sixPath33x154,
    sixPath33x155,
    sixPath33x156,
    sixPath33x157,
    sixPath33x158,
    sixPath33x159,
    sixPath33x160,
    sixPath33x161,
    sixPath33x162,
    sixPath33x163,
    sixPath33x164,
    sixPath33x165,
    sixPath33x166,
    sixPath33x167,
    sixPath33x168,by simp⟩

#print axioms sixEx33_valid
end
end KiwiLean.S0047.FiniteCore
