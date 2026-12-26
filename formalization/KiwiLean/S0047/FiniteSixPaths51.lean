import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion50
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Low
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixAtoms46Middle
import KiwiLean.S0047.FiniteSixAtoms50Low
import KiwiLean.S0047.FiniteSixAtoms50Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 51. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion51x0 : ([4,3,2]++[4,4,4]).Perm [4,4,4,4,3,2] ∨ ConjugateTable ([4,3,2]++[4,4,4]) [4,4,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x0 : Both (rowsShape [4,4,4,4,3,2]) (six 4 4 4 3 3 3) := by
  have E := six_join (w:=[4,4,4,4,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x0
  exact E

private theorem sixMotion51x1 : ([4,4,4,4,3,2]++[4,4,2,1,1]).Perm [11,9,7,6] ∨ ConjugateTable ([4,4,4,4,3,2]++[4,4,2,1,1]) [11,9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x1 : Both (rowsShape [11,9,7,6]) (six 6 6 6 5 5 5) := by
  have E := six_join (w:=[11,9,7,6]) sixNode51x0 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x1
  exact E

private theorem sixMotion51x2 : ([11,9,7,6]++[5,4,2,1]).Perm [11,9,7,6,5,4,2,1] ∨ ConjugateTable ([11,9,7,6]++[5,4,2,1]) [11,9,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x2 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 8 8 8 7 7 7) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x2
  exact E

private theorem sixMotion51x3 : ([11,9,7,6,5,4,2,1]++[3,2,1]).Perm (finiteSourceRows 41) ∨ ConjugateTable ([11,9,7,6,5,4,2,1]++[3,2,1]) (finiteSourceRows 41) :=
  by decide +kernel

private theorem sixPath51x0 : Both (rowsShape (finiteSourceRows 41)) (six 9 9 9 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x4 : ([4,2,2,1,1]++[4,4,3]).Perm [4,4,4,3,2,2,1,1] ∨ ConjugateTable ([4,2,2,1,1]++[4,4,3]) [4,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x3 : Both (rowsShape [4,4,4,3,2,2,1,1]) (six 4 4 4 4 3 2) := by
  have E := six_join (w:=[4,4,4,3,2,2,1,1]) sixAtom4_2_2_1_1x2_2_2_2_1_1 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x4
  exact E

private theorem sixMotion51x5 : ([4,4,4,3,2,2,1,1]++[4,4,4]).Perm [11,9,7,6] ∨ ConjugateTable ([4,4,4,3,2,2,1,1]++[4,4,4]) [11,9,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x4 : Both (rowsShape [11,9,7,6]) (six 6 6 6 6 5 4) := by
  have E := six_join (w:=[11,9,7,6]) sixNode51x3 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x5
  exact E

private theorem sixNode51x5 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 8 8 8 8 7 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x4 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x2
  exact E

private theorem sixPath51x1 : Both (rowsShape (finiteSourceRows 41)) (six 9 9 9 9 8 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x5 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x6 : ([4,4,2,1]++[4,3,2,1]).Perm [4,4,4,3,2,2,1,1] ∨ ConjugateTable ([4,4,2,1]++[4,3,2,1]) [4,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x6 : Both (rowsShape [4,4,4,3,2,2,1,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,3,2,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_3_2_1x2_2_2_2_2 (by decide) sixMotion51x6
  exact E

private theorem sixNode51x7 : Both (rowsShape [11,9,7,6]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[11,9,7,6]) sixNode51x6 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x5
  exact E

private theorem sixNode51x8 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 8 8 8 8 8 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x7 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x2
  exact E

private theorem sixPath51x2 : Both (rowsShape (finiteSourceRows 41)) (six 9 9 9 9 9 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x9 : Both (rowsShape [4,4,4,4,3,2]) (six 5 4 3 3 3 3) := by
  have E := six_join (w:=[4,4,4,4,3,2]) sixAtom4_3_2x3_2_1_1_1_1 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x0
  exact E

private theorem sixNode51x10 : Both (rowsShape [11,9,7,6]) (six 7 6 5 5 5 5) := by
  have E := six_join (w:=[11,9,7,6]) sixNode51x9 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x1
  exact E

private theorem sixNode51x11 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 8 7 7 7 7) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x10 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x2
  exact E

private theorem sixPath51x3 : Both (rowsShape (finiteSourceRows 41)) (six 10 9 8 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x7 : ([5,4,3]++[2,1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,3]++[2,1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x12 : Both (rowsShape [5,4,3,2,1]) (six 4 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x7
  exact E

private theorem sixMotion51x8 : ([5,4,3,2,1]++[4,4,4]).Perm [8,7,6,5,1] ∨ ConjugateTable ([5,4,3,2,1]++[4,4,4]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x13 : Both (rowsShape [8,7,6,5,1]) (six 6 5 5 4 4 3) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x12 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x8
  exact E

private theorem sixMotion51x9 : ([8,7,6,5,1]++[6,4,2]).Perm [8,7,6,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,5,1]++[6,4,2]) [8,7,6,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x14 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 7 7 6 6 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x13 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixMotion51x10 : ([8,7,6,6,5,4,2,1]++[3,2,1]).Perm [11,9,7,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,5,4,2,1]++[3,2,1]) [11,9,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x15 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 8 8 7 7 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x14 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x4 : Both (rowsShape (finiteSourceRows 41)) (six 10 9 9 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x15 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x11 : ([4,4,3]++[4,4,2]).Perm [4,4,4,4,3,2] ∨ ConjugateTable ([4,4,3]++[4,4,2]) [4,4,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x16 : Both (rowsShape [4,4,4,4,3,2]) (six 5 4 4 4 2 2) := by
  have E := six_join (w:=[4,4,4,4,3,2]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_4_2x2_2_2_2_1_1 (by decide) sixMotion51x11
  exact E

private theorem sixNode51x17 : Both (rowsShape [11,9,7,6]) (six 7 6 6 6 4 4) := by
  have E := six_join (w:=[11,9,7,6]) sixNode51x16 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x1
  exact E

private theorem sixNode51x18 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 8 8 8 6 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x17 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x2
  exact E

private theorem sixPath51x5 : Both (rowsShape (finiteSourceRows 41)) (six 10 9 9 9 7 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x18 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x19 : Both (rowsShape [4,4,4,4,3,2]) (six 5 4 4 4 3 1) := by
  have E := six_join (w:=[4,4,4,4,3,2]) sixAtom4_4_3x3_2_2_2_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion51x11
  exact E

private theorem sixNode51x20 : Both (rowsShape [11,9,7,6]) (six 7 6 6 6 5 3) := by
  have E := six_join (w:=[11,9,7,6]) sixNode51x19 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x1
  exact E

private theorem sixNode51x21 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 8 8 8 7 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x20 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x2
  exact E

private theorem sixPath51x6 : Both (rowsShape (finiteSourceRows 41)) (six 10 9 9 9 8 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x21 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x12 : ([4,4,2,1]++[1]).Perm [4,4,2,1,1] ∨ ConjugateTable ([4,4,2,1]++[1]) [4,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x22 : Both (rowsShape [4,4,2,1,1]) (six 3 2 2 2 2 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom1x1 (by decide) sixMotion51x12
  exact E

private theorem sixMotion51x13 : ([4,4,2,1,1]++[4,4,3]).Perm [4,4,4,4,3,2,1,1] ∨ ConjugateTable ([4,4,2,1,1]++[4,4,3]) [4,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x23 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 5 4 4 4 4 2) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode51x22 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x13
  exact E

private theorem sixMotion51x14 : ([4,4,4,4,3,2,1,1]++[5,4,2]).Perm [11,9,7,6,1] ∨ ConjugateTable ([4,4,4,4,3,2,1,1]++[5,4,2]) [11,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x24 : Both (rowsShape [11,9,7,6,1]) (six 7 6 6 6 6 3) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode51x23 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x14
  exact E

private theorem sixMotion51x15 : ([11,9,7,6,1]++[5,4,2]).Perm [11,9,7,6,5,4,2,1] ∨ ConjugateTable ([11,9,7,6,1]++[5,4,2]) [11,9,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x25 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 8 8 8 8 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x24 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x15
  exact E

private theorem sixPath51x7 : Both (rowsShape (finiteSourceRows 41)) (six 10 9 9 9 9 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x25 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x16 : ([5,4,2]++[3,1]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,2]++[3,1]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x26 : Both (rowsShape [5,4,3,2,1]) (six 4 4 2 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom3_1x2_2 (by decide) sixMotion51x16
  exact E

private theorem sixNode51x27 : Both (rowsShape [8,7,6,5,1]) (six 6 6 4 4 4 3) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x26 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x8
  exact E

private theorem sixNode51x28 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 6 6 6 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x27 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x29 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 7 7 7 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x8 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 8 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x17 : ([4,4,4]++[2,1]).Perm [4,4,4,2,1] ∨ ConjugateTable ([4,4,4]++[2,1]) [4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x30 : Both (rowsShape [4,4,4,2,1]) (six 4 4 3 2 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x17
  exact E

private theorem sixMotion51x18 : ([4,4,4,2,1]++[4,4,4]).Perm [8,7,6,6] ∨ ConjugateTable ([4,4,4,2,1]++[4,4,4]) [8,7,6,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x31 : Both (rowsShape [8,7,6,6]) (six 6 6 5 4 3 3) := by
  have E := six_join (w:=[8,7,6,6]) sixNode51x30 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x18
  exact E

private theorem sixMotion51x19 : ([8,7,6,6]++[5,4,2,1]).Perm [8,7,6,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6]++[5,4,2,1]) [8,7,6,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x32 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 7 6 5 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x31 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x19
  exact E

private theorem sixNode51x33 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 8 7 6 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x32 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x9 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 9 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x33 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x34 : Both (rowsShape [4,4,4,4,3,2]) (six 5 5 4 3 3 1) := by
  have E := six_join (w:=[4,4,4,4,3,2]) sixAtom4_4_3x3_3_2_1_1_1 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion51x11
  exact E

private theorem sixNode51x35 : Both (rowsShape [11,9,7,6]) (six 7 7 6 5 5 3) := by
  have E := six_join (w:=[11,9,7,6]) sixNode51x34 ⟨true,sixAtom4_4_2_1_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x1
  exact E

private theorem sixNode51x36 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 8 7 7 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x35 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x2
  exact E

private theorem sixPath51x10 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 9 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x36 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x20 : ([4,3,1]++[4,4]).Perm [4,4,4,3,1] ∨ ConjugateTable ([4,3,1]++[4,4]) [4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x37 : Both (rowsShape [4,4,4,3,1]) (six 4 4 3 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x20
  exact E

private theorem sixMotion51x21 : ([4,4,4,3,1]++[5,4,2]).Perm [8,7,6,5,1] ∨ ConjugateTable ([4,4,4,3,1]++[5,4,2]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x38 : Both (rowsShape [8,7,6,5,1]) (six 6 6 5 5 3 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x37 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x21
  exact E

private theorem sixNode51x39 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 7 7 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x38 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x40 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 8 8 6 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x39 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x11 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 9 9 7 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x40 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x22 : ([4,3,1]++[2,2]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,1]++[2,2]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x41 : Both (rowsShape [5,4,2,1]) (six 3 3 2 2 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_1x2_2_1_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion51x22
  exact E

private theorem sixMotion51x23 : ([5,4,2,1]++[4,4,2,1]).Perm [5,4,4,4,2,2,1,1] ∨ ConjugateTable ([5,4,2,1]++[4,4,2,1]) [5,4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x42 : Both (rowsShape [5,4,4,4,2,2,1,1]) (six 5 5 4 4 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,2,1,1]) sixNode51x41 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x23
  exact E

private theorem sixMotion51x24 : ([5,4,4,4,2,2,1,1]++[4,4,3]).Perm [11,9,7,6,1] ∨ ConjugateTable ([5,4,4,4,2,2,1,1]++[4,4,3]) [11,9,7,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x43 : Both (rowsShape [11,9,7,6,1]) (six 7 7 6 6 5 3) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode51x42 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x24
  exact E

private theorem sixNode51x44 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 8 8 7 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x43 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x15
  exact E

private theorem sixPath51x12 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 9 9 8 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x44 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x25 : ([3,3,2]++[3,3,2,1,1]).Perm [3,3,3,3,2,2,1,1] ∨ ConjugateTable ([3,3,2]++[3,3,2,1,1]) [3,3,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x45 : Both (rowsShape [3,3,3,3,2,2,1,1]) (six 4 4 3 3 3 1) := by
  have E := six_join (w:=[3,3,3,3,2,2,1,1]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_3_2_1_1x2_2_2_2_2 (by decide) sixMotion51x25
  exact E

private theorem sixMotion51x26 : ([3,3,3,3,2,2,1,1]++[4,4,3]).Perm [11,9,7,2] ∨ ConjugateTable ([3,3,3,3,2,2,1,1]++[4,4,3]) [11,9,7,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x46 : Both (rowsShape [11,9,7,2]) (six 6 6 5 5 5 2) := by
  have E := six_join (w:=[11,9,7,2]) sixNode51x45 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x26
  exact E

private theorem sixMotion51x27 : ([11,9,7,2]++[6,3,1,1]).Perm [11,9,7,6,3,2,1,1] ∨ ConjugateTable ([11,9,7,2]++[6,3,1,1]) [11,9,7,6,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x47 : Both (rowsShape [11,9,7,6,3,2,1,1]) (six 8 8 7 7 7 3) := by
  have E := six_join (w:=[11,9,7,6,3,2,1,1]) sixNode51x46 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x27
  exact E

private theorem sixMotion51x28 : ([11,9,7,6,3,2,1,1]++[5,4,2]).Perm (finiteSourceRows 41) ∨ ConjugateTable ([11,9,7,6,3,2,1,1]++[5,4,2]) (finiteSourceRows 41) :=
  by decide +kernel

private theorem sixPath51x13 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 9 9 9 4) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x47 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x28
  exact E

private theorem sixNode51x48 : Both (rowsShape [5,4,3,2,1]) (six 4 4 4 1 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_3x3_3_3_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x7
  exact E

private theorem sixNode51x49 : Both (rowsShape [8,7,6,5,1]) (six 6 6 6 3 3 3) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x48 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x8
  exact E

private theorem sixNode51x50 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 8 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x49 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x51 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x50 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x14 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x51 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x29 : ([5,4,2]++[4,3]).Perm [5,4,4,3,2] ∨ ConjugateTable ([5,4,2]++[4,3]) [5,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x52 : Both (rowsShape [5,4,4,3,2]) (six 4 4 4 3 2 1) := by
  have E := six_join (w:=[5,4,4,3,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3x2_2_2_1 (by decide) sixMotion51x29
  exact E

private theorem sixMotion51x30 : ([5,4,4,3,2]++[4,4,1]).Perm [8,7,6,5,1] ∨ ConjugateTable ([5,4,4,3,2]++[4,4,1]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x53 : Both (rowsShape [8,7,6,5,1]) (six 6 6 6 4 3 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x52 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion51x30
  exact E

private theorem sixNode51x54 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 8 6 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x53 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x55 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 7 6 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x54 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x15 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 8 7 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x55 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x31 : ([4,3,2]++[2,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,3,2]++[2,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x56 : Both (rowsShape [5,4,2,1]) (six 3 3 3 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x31
  exact E

private theorem sixNode51x57 : Both (rowsShape [5,4,4,4,2,2,1,1]) (six 5 5 5 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,2,1,1]) sixNode51x56 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x23
  exact E

private theorem sixNode51x58 : Both (rowsShape [11,9,7,6,1]) (six 7 7 7 5 5 3) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode51x57 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x24
  exact E

private theorem sixNode51x59 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 7 7 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x58 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x15
  exact E

private theorem sixPath51x16 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x59 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x32 : ([4,3,2]++[4,4]).Perm [4,4,4,3,2] ∨ ConjugateTable ([4,3,2]++[4,4]) [4,4,4,3,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x60 : Both (rowsShape [4,4,4,3,2]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[4,4,4,3,2]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x32
  exact E

private theorem sixMotion51x33 : ([4,4,4,3,2]++[5,4,1]).Perm [8,7,6,5,1] ∨ ConjugateTable ([4,4,4,3,2]++[5,4,1]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x61 : Both (rowsShape [8,7,6,5,1]) (six 6 6 6 5 2 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x60 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion51x33
  exact E

private theorem sixNode51x62 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 8 7 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x61 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x63 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 8 5 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x62 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x17 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x63 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x34 : ([5,4,2]++[4,4,1]).Perm [5,4,4,4,2,1] ∨ ConjugateTable ([5,4,2]++[4,4,1]) [5,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x64 : Both (rowsShape [5,4,4,4,2,1]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion51x34
  exact E

private theorem sixMotion51x35 : ([5,4,4,4,2,1]++[4,4]).Perm [8,7,6,6,1] ∨ ConjugateTable ([5,4,4,4,2,1]++[4,4]) [8,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x65 : Both (rowsShape [8,7,6,6,1]) (six 6 6 6 5 3 2) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode51x64 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x35
  exact E

private theorem sixMotion51x36 : ([8,7,6,6,1]++[5,4,2]).Perm [8,7,6,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,1]++[5,4,2]) [8,7,6,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x66 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 8 7 5 3) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x65 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x36
  exact E

private theorem sixNode51x67 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 8 6 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x66 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x18 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 9 7 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x67 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x37 : ([5,3,2]++[2,1]).Perm [5,4,2,1,1] ∨ ConjugateTable ([5,3,2]++[2,1]) [5,4,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x68 : Both (rowsShape [5,4,2,1,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,2,1,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x37
  exact E

private theorem sixMotion51x38 : ([5,4,2,1,1]++[4,4,2]).Perm [5,4,4,4,2,2,1,1] ∨ ConjugateTable ([5,4,2,1,1]++[4,4,2]) [5,4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x69 : Both (rowsShape [5,4,4,4,2,2,1,1]) (six 5 5 5 4 3 1) := by
  have E := six_join (w:=[5,4,4,4,2,2,1,1]) sixNode51x68 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion51x38
  exact E

private theorem sixNode51x70 : Both (rowsShape [11,9,7,6,1]) (six 7 7 7 6 5 2) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode51x69 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x24
  exact E

private theorem sixNode51x71 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 8 7 3) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x70 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x15
  exact E

private theorem sixPath51x19 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 9 8 4) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x71 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x39 : ([5,4,2]++[2,1]).Perm [5,4,2,2,1] ∨ ConjugateTable ([5,4,2]++[2,1]) [5,4,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x72 : Both (rowsShape [5,4,2,2,1]) (six 3 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,2,2,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x39
  exact E

private theorem sixMotion51x40 : ([5,4,2,2,1]++[5,4,1]).Perm [8,6,4,4,2] ∨ ConjugateTable ([5,4,2,2,1]++[5,4,1]) [8,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x73 : Both (rowsShape [8,6,4,4,2]) (six 5 5 5 4 4 1) := by
  have E := six_join (w:=[8,6,4,4,2]) sixNode51x72 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x40
  exact E

private theorem sixMotion51x41 : ([8,6,4,4,2]++[5,4,1]).Perm [8,7,6,6,3,2,1,1] ∨ ConjugateTable ([8,6,4,4,2]++[5,4,1]) [8,7,6,6,3,2,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x74 : Both (rowsShape [8,7,6,6,3,2,1,1]) (six 7 7 7 6 6 1) := by
  have E := six_join (w:=[8,7,6,6,3,2,1,1]) sixNode51x73 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x41
  exact E

private theorem sixMotion51x42 : ([8,7,6,6,3,2,1,1]++[5,4,2]).Perm [11,9,7,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,3,2,1,1]++[5,4,2]) [11,9,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x75 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 8 8 2) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x74 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x42
  exact E

private theorem sixPath51x20 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 9 9 3) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x75 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x43 : ([5,4,2]++[4,4]).Perm [5,4,4,4,2] ∨ ConjugateTable ([5,4,2]++[4,4]) [5,4,4,4,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x76 : Both (rowsShape [5,4,4,4,2]) (six 4 4 4 4 2 1) := by
  have E := six_join (w:=[5,4,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x43
  exact E

private theorem sixMotion51x44 : ([5,4,4,4,2]++[5,4,1]).Perm [8,7,6,6,2] ∨ ConjugateTable ([5,4,4,4,2]++[5,4,1]) [8,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x77 : Both (rowsShape [8,7,6,6,2]) (six 6 6 6 6 3 2) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode51x76 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion51x44
  exact E

private theorem sixMotion51x45 : ([8,7,6,6,2]++[5,4,1]).Perm [8,7,6,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,2]++[5,4,1]) [8,7,6,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x78 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 8 8 4 3) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x77 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion51x45
  exact E

private theorem sixNode51x79 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 9 5 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x78 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x21 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 10 6 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x79 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x46 : ([5,4,4,4,2]++[4,4,1]).Perm [8,7,6,6,1] ∨ ConjugateTable ([5,4,4,4,2]++[4,4,1]) [8,7,6,6,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x80 : Both (rowsShape [8,7,6,6,1]) (six 6 6 6 6 3 1) := by
  have E := six_join (w:=[8,7,6,6,1]) sixNode51x76 sixAtom4_4_1x2_2_2_2_1 (by decide) sixMotion51x46
  exact E

private theorem sixNode51x81 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 8 8 5 2) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x80 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x36
  exact E

private theorem sixNode51x82 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 9 6 3) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x81 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x22 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 10 7 4) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x82 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x83 : Both (rowsShape [8,7,6,6,2]) (six 6 6 6 6 4 1) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode51x76 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x44
  exact E

private theorem sixNode51x84 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 8 8 8 8 6 1) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x83 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x45
  exact E

private theorem sixNode51x85 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 9 7 2) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x84 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x23 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 10 8 3) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x85 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x47 : ([5,4,2]++[2,2]).Perm [5,4,2,2,2] ∨ ConjugateTable ([5,4,2]++[2,2]) [5,4,2,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x86 : Both (rowsShape [5,4,2,2,2]) (six 3 3 3 3 2 1) := by
  have E := six_join (w:=[5,4,2,2,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion51x47
  exact E

private theorem sixMotion51x48 : ([5,4,2,2,2]++[5,4,1]).Perm [8,7,4,4,2] ∨ ConjugateTable ([5,4,2,2,2]++[5,4,1]) [8,7,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x87 : Both (rowsShape [8,7,4,4,2]) (six 5 5 5 5 4 1) := by
  have E := six_join (w:=[8,7,4,4,2]) sixNode51x86 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x48
  exact E

private theorem sixMotion51x49 : ([8,7,4,4,2]++[5,4,1]).Perm [8,7,6,6,3,2,2,1] ∨ ConjugateTable ([8,7,4,4,2]++[5,4,1]) [8,7,6,6,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x88 : Both (rowsShape [8,7,6,6,3,2,2,1]) (six 7 7 7 7 6 1) := by
  have E := six_join (w:=[8,7,6,6,3,2,2,1]) sixNode51x87 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x49
  exact E

private theorem sixMotion51x50 : ([8,7,6,6,3,2,2,1]++[5,4,1]).Perm [11,9,7,6,5,4,2,1] ∨ ConjugateTable ([8,7,6,6,3,2,2,1]++[5,4,1]) [11,9,7,6,5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x89 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 9 9 9 9 8 1) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x88 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x50
  exact E

private theorem sixPath51x24 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 10 9 2) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x89 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x51 : ([4,3,3,1]++[4,3,3]).Perm [4,4,3,3,3,3,1] ∨ ConjugateTable ([4,3,3,1]++[4,3,3]) [4,4,3,3,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x90 : Both (rowsShape [4,4,3,3,3,3,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,3,3,3,3,1]) sixAtom4_3_3_1x2_2_2_2_2_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion51x51
  exact E

private theorem sixMotion51x52 : ([4,4,3,3,3,3,1]++[5,2,2,1]).Perm [11,9,7,3,1] ∨ ConjugateTable ([4,4,3,3,3,3,1]++[5,2,2,1]) [11,9,7,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x91 : Both (rowsShape [11,9,7,3,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[11,9,7,3,1]) sixNode51x90 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion51x52
  exact E

private theorem sixMotion51x53 : ([11,9,7,3,1]++[6,2,2]).Perm [11,9,7,6,3,2,2,1] ∨ ConjugateTable ([11,9,7,3,1]++[6,2,2]) [11,9,7,6,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x92 : Both (rowsShape [11,9,7,6,3,2,2,1]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[11,9,7,6,3,2,2,1]) sixNode51x91 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion51x53
  exact E

private theorem sixMotion51x54 : ([11,9,7,6,3,2,2,1]++[5,4,1]).Perm (finiteSourceRows 41) ∨ ConjugateTable ([11,9,7,6,3,2,2,1]++[5,4,1]) (finiteSourceRows 41) :=
  by decide +kernel

private theorem sixPath51x25 : Both (rowsShape (finiteSourceRows 41)) (six 10 10 10 10 10 1) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x92 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x54
  exact E

private theorem sixMotion51x55 : ([5,4,2,1]++[3]).Perm [5,4,3,2,1] ∨ ConjugateTable ([5,4,2,1]++[3]) [5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x93 : Both (rowsShape [5,4,3,2,1]) (six 5 2 2 2 2 2) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_2_1x2_2_2_2_2_2 sixAtom3x3 (by decide) sixMotion51x55
  exact E

private theorem sixNode51x94 : Both (rowsShape [8,7,6,5,1]) (six 7 4 4 4 4 4) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x93 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x8
  exact E

private theorem sixNode51x95 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 6 6 6 6 6) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x94 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x96 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 7 7 7 7 7) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x95 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x26 : Both (rowsShape (finiteSourceRows 41)) (six 11 8 8 8 8 8) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x96 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x97 : Both (rowsShape [5,4,3,2,1]) (six 5 3 2 2 2 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom2_1x2_1 (by decide) sixMotion51x7
  exact E

private theorem sixNode51x98 : Both (rowsShape [8,7,6,5,1]) (six 7 5 4 4 4 3) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x97 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x8
  exact E

private theorem sixNode51x99 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 7 6 6 6 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x98 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x100 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 8 7 7 7 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x99 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x27 : Both (rowsShape (finiteSourceRows 41)) (six 11 9 8 8 8 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x100 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x101 : Both (rowsShape [5,4,3,2,1]) (six 5 3 3 2 1 1) := by
  have E := six_join (w:=[5,4,3,2,1]) sixAtom5_4_3x4_2_2_2_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x7
  exact E

private theorem sixNode51x102 : Both (rowsShape [8,7,6,5,1]) (six 7 5 5 4 3 3) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x101 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x8
  exact E

private theorem sixNode51x103 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 7 7 6 5 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x102 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x104 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 8 8 7 6 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x103 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x28 : Both (rowsShape (finiteSourceRows 41)) (six 11 9 9 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x104 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x56 : ([5,4,3]++[3,1]).Perm [5,4,4,2,1] ∨ ConjugateTable ([5,4,3]++[3,1]) [5,4,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x105 : Both (rowsShape [5,4,4,2,1]) (six 5 3 3 2 2 1) := by
  have E := six_join (w:=[5,4,4,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom3_1x2_1_1 (by decide) sixMotion51x56
  exact E

private theorem sixMotion51x57 : ([5,4,4,2,1]++[4,4,3]).Perm [8,7,6,5,1] ∨ ConjugateTable ([5,4,4,2,1]++[4,4,3]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x106 : Both (rowsShape [8,7,6,5,1]) (six 7 5 5 4 4 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x105 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x57
  exact E

private theorem sixNode51x107 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 7 7 6 6 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x106 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x108 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 8 8 7 7 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x107 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x29 : Both (rowsShape (finiteSourceRows 41)) (six 11 9 9 8 8 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x108 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x58 : ([5,4,3]++[4,2,1]).Perm [5,4,4,3,2,1] ∨ ConjugateTable ([5,4,3]++[4,2,1]) [5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x109 : Both (rowsShape [5,4,4,3,2,1]) (six 5 3 3 3 3 2) := by
  have E := six_join (w:=[5,4,4,3,2,1]) sixAtom5_4_3x3_2_2_2_2_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion51x58
  exact E

private theorem sixMotion51x59 : ([5,4,4,3,2,1]++[4,4]).Perm [8,7,6,5,1] ∨ ConjugateTable ([5,4,4,3,2,1]++[4,4]) [8,7,6,5,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x110 : Both (rowsShape [8,7,6,5,1]) (six 7 5 5 5 3 2) := by
  have E := six_join (w:=[8,7,6,5,1]) sixNode51x109 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x59
  exact E

private theorem sixNode51x111 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 7 7 7 5 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x110 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion51x9
  exact E

private theorem sixNode51x112 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 8 8 8 6 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x111 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x30 : Both (rowsShape (finiteSourceRows 41)) (six 11 9 9 9 7 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x112 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x113 : Both (rowsShape [4,4,2,1,1]) (six 4 2 2 2 1 1) := by
  have E := six_join (w:=[4,4,2,1,1]) sixAtom4_4_2_1x3_2_2_2_1_1 sixAtom1x1 (by decide) sixMotion51x12
  exact E

private theorem sixNode51x114 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 6 4 4 4 3 2) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode51x113 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x13
  exact E

private theorem sixNode51x115 : Both (rowsShape [11,9,7,6,1]) (six 8 6 6 6 5 3) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode51x114 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x14
  exact E

private theorem sixNode51x116 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 8 8 8 7 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x115 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x15
  exact E

private theorem sixPath51x31 : Both (rowsShape (finiteSourceRows 41)) (six 11 9 9 9 8 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x116 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x60 : ([4,4,2,1]++[4,4,3]).Perm [4,4,4,4,3,2,1] ∨ ConjugateTable ([4,4,2,1]++[4,4,3]) [4,4,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x117 : Both (rowsShape [4,4,4,4,3,2,1]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1]) sixAtom4_4_2_1x2_2_2_2_2_1 sixAtom4_4_3x3_2_2_2_2 (by decide) sixMotion51x60
  exact E

private theorem sixMotion51x61 : ([4,4,4,4,3,2,1]++[1]).Perm [4,4,4,4,3,2,1,1] ∨ ConjugateTable ([4,4,4,4,3,2,1]++[1]) [4,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x118 : Both (rowsShape [4,4,4,4,3,2,1,1]) (six 6 4 4 4 4 1) := by
  have E := six_join (w:=[4,4,4,4,3,2,1,1]) sixNode51x117 sixAtom1x1 (by decide) sixMotion51x61
  exact E

private theorem sixNode51x119 : Both (rowsShape [11,9,7,6,1]) (six 8 6 6 6 6 2) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode51x118 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x14
  exact E

private theorem sixNode51x120 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 8 8 8 8 3) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x119 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x15
  exact E

private theorem sixPath51x32 : Both (rowsShape (finiteSourceRows 41)) (six 11 9 9 9 9 4) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x120 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x121 : Both (rowsShape [4,4,4,2,1]) (six 5 4 2 2 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom2_1x2_1 (by decide) sixMotion51x17
  exact E

private theorem sixNode51x122 : Both (rowsShape [8,7,6,6]) (six 7 6 4 4 3 3) := by
  have E := six_join (w:=[8,7,6,6]) sixNode51x121 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x18
  exact E

private theorem sixNode51x123 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 8 6 6 5 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x122 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x19
  exact E

private theorem sixNode51x124 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 9 7 7 6 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x123 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x33 : Both (rowsShape (finiteSourceRows 41)) (six 11 10 8 8 7 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x124 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x125 : Both (rowsShape [4,4,4,2,1]) (six 5 4 3 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_4x4_3_2_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x17
  exact E

private theorem sixNode51x126 : Both (rowsShape [8,7,6,6]) (six 7 6 5 3 3 3) := by
  have E := six_join (w:=[8,7,6,6]) sixNode51x125 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x18
  exact E

private theorem sixNode51x127 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 8 7 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x126 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x19
  exact E

private theorem sixNode51x128 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 9 8 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x127 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x34 : Both (rowsShape (finiteSourceRows 41)) (six 11 10 9 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x128 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x62 : ([4,4,4]++[4,2,1]).Perm [4,4,4,4,2,1] ∨ ConjugateTable ([4,4,4]++[4,2,1]) [4,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x129 : Both (rowsShape [4,4,4,4,2,1]) (six 5 4 3 3 2 2) := by
  have E := six_join (w:=[4,4,4,4,2,1]) sixAtom4_4_4x3_3_2_2_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion51x62
  exact E

private theorem sixMotion51x63 : ([4,4,4,4,2,1]++[4,4]).Perm [8,7,6,6] ∨ ConjugateTable ([4,4,4,4,2,1]++[4,4]) [8,7,6,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x130 : Both (rowsShape [8,7,6,6]) (six 7 6 5 5 2 2) := by
  have E := six_join (w:=[8,7,6,6]) sixNode51x129 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x63
  exact E

private theorem sixNode51x131 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 8 7 7 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x130 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x19
  exact E

private theorem sixNode51x132 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 9 8 8 5 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x131 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x35 : Both (rowsShape (finiteSourceRows 41)) (six 11 10 9 9 6 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x132 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x64 : ([4,4,2]++[4,4,1]).Perm [4,4,4,4,2,1] ∨ ConjugateTable ([4,4,2]++[4,4,1]) [4,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x133 : Both (rowsShape [4,4,4,4,2,1]) (six 5 4 4 2 2 2) := by
  have E := six_join (w:=[4,4,4,4,2,1]) sixAtom4_4_2x3_2_2_1_1_1 sixAtom4_4_1x2_2_2_1_1_1 (by decide) sixMotion51x64
  exact E

private theorem sixNode51x134 : Both (rowsShape [8,7,6,6]) (six 7 6 6 4 2 2) := by
  have E := six_join (w:=[8,7,6,6]) sixNode51x133 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x63
  exact E

private theorem sixNode51x135 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 8 8 6 4 4) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x134 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x19
  exact E

private theorem sixNode51x136 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 9 9 7 5 5) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x135 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x36 : Both (rowsShape (finiteSourceRows 41)) (six 11 10 10 8 6 6) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x136 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x65 : ([5,3,2]++[4,2,1]).Perm [5,4,3,2,2,1] ∨ ConjugateTable ([5,3,2]++[4,2,1]) [5,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x137 : Both (rowsShape [5,4,3,2,2,1]) (six 4 3 3 3 2 2) := by
  have E := six_join (w:=[5,4,3,2,2,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_2_1x2_1_1_1_1_1 (by decide) sixMotion51x65
  exact E

private theorem sixMotion51x66 : ([5,4,3,2,2,1]++[4,4]).Perm [5,4,4,4,3,2,2,1] ∨ ConjugateTable ([5,4,3,2,2,1]++[4,4]) [5,4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x138 : Both (rowsShape [5,4,4,4,3,2,2,1]) (six 6 5 5 5 2 2) := by
  have E := six_join (w:=[5,4,4,4,3,2,2,1]) sixNode51x137 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x66
  exact E

private theorem sixMotion51x67 : ([5,4,4,4,3,2,2,1]++[5,4,1]).Perm [11,9,7,6,2] ∨ ConjugateTable ([5,4,4,4,3,2,2,1]++[5,4,1]) [11,9,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x139 : Both (rowsShape [11,9,7,6,2]) (six 8 7 7 7 3 3) := by
  have E := six_join (w:=[11,9,7,6,2]) sixNode51x138 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion51x67
  exact E

private theorem sixMotion51x68 : ([11,9,7,6,2]++[5,4,1]).Perm [11,9,7,6,5,4,2,1] ∨ ConjugateTable ([11,9,7,6,2]++[5,4,1]) [11,9,7,6,5,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x140 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 9 9 9 4 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x139 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion51x68
  exact E

private theorem sixPath51x37 : Both (rowsShape (finiteSourceRows 41)) (six 11 10 10 10 5 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x140 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x141 : Both (rowsShape [4,4,4,2,1]) (six 5 5 2 1 1 1) := by
  have E := six_join (w:=[4,4,4,2,1]) sixAtom4_4_4x4_4_1_1_1_1 sixAtom2_1x1_1_1 (by decide) sixMotion51x17
  exact E

private theorem sixNode51x142 : Both (rowsShape [8,7,6,6]) (six 7 7 4 3 3 3) := by
  have E := six_join (w:=[8,7,6,6]) sixNode51x141 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion51x18
  exact E

private theorem sixNode51x143 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 9 6 5 5 5) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x142 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion51x19
  exact E

private theorem sixNode51x144 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 7 6 6 6) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x143 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x38 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 8 7 7 7) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x144 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x69 : ([4,2,2]++[3,1]).Perm [5,4,2,1] ∨ ConjugateTable ([4,2,2]++[3,1]) [5,4,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x145 : Both (rowsShape [5,4,2,1]) (six 4 4 1 1 1 1) := by
  have E := six_join (w:=[5,4,2,1]) sixAtom4_2_2x2_2_1_1_1_1 sixAtom3_1x2_2 (by decide) sixMotion51x69
  exact E

private theorem sixNode51x146 : Both (rowsShape [5,4,4,4,2,2,1,1]) (six 6 6 3 3 3 2) := by
  have E := six_join (w:=[5,4,4,4,2,2,1,1]) sixNode51x145 ⟨true,sixAtom4_4_2_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x23
  exact E

private theorem sixNode51x147 : Both (rowsShape [11,9,7,6,1]) (six 8 8 5 5 5 3) := by
  have E := six_join (w:=[11,9,7,6,1]) sixNode51x146 sixAtom4_4_3x2_2_2_2_2_1 (by decide) sixMotion51x24
  exact E

private theorem sixNode51x148 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 7 7 7 4) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x147 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion51x15
  exact E

private theorem sixPath51x39 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 8 8 8 5) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x148 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x70 : ([5,4,3,2,1]++[4,4,2]).Perm [5,4,4,4,3,2,2,1] ∨ ConjugateTable ([5,4,3,2,1]++[4,4,2]) [5,4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x149 : Both (rowsShape [5,4,4,4,3,2,2,1]) (six 6 6 4 4 4 1) := by
  have E := six_join (w:=[5,4,4,4,3,2,2,1]) sixNode51x26 sixAtom4_4_2x2_2_2_2_2 (by decide) sixMotion51x70
  exact E

private theorem sixNode51x150 : Both (rowsShape [11,9,7,6,2]) (six 8 8 6 6 6 1) := by
  have E := six_join (w:=[11,9,7,6,2]) sixNode51x149 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x67
  exact E

private theorem sixNode51x151 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 8 8 8 1) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x150 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x68
  exact E

private theorem sixPath51x40 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 9 9 9 2) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x151 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x71 : ([4,3,2]++[2,2]).Perm [5,5,2,1] ∨ ConjugateTable ([4,3,2]++[2,2]) [5,5,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x152 : Both (rowsShape [5,5,2,1]) (six 3 3 3 2 1 1) := by
  have E := six_join (w:=[5,5,2,1]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom2_2x1_1_1_1 (by decide) sixMotion51x71
  exact E

private theorem sixMotion51x72 : ([5,5,2,1]++[4,4]).Perm [5,5,4,4,2,1] ∨ ConjugateTable ([5,5,2,1]++[4,4]) [5,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x153 : Both (rowsShape [5,5,4,4,2,1]) (six 5 5 5 4 1 1) := by
  have E := six_join (w:=[5,5,4,4,2,1]) sixNode51x152 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x72
  exact E

private theorem sixMotion51x73 : ([5,5,4,4,2,1]++[4,4]).Perm [8,7,6,6,2] ∨ ConjugateTable ([5,5,4,4,2,1]++[4,4]) [8,7,6,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x154 : Both (rowsShape [8,7,6,6,2]) (six 7 7 7 6 1 1) := by
  have E := six_join (w:=[8,7,6,6,2]) sixNode51x153 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x73
  exact E

private theorem sixNode51x155 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 9 9 8 2 2) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x154 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion51x45
  exact E

private theorem sixNode51x156 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 10 9 3 3) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x155 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x41 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 11 10 4 4) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x156 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x157 : Both (rowsShape [8,7,6,6,5,4,2,1]) (six 9 9 9 8 3 1) := by
  have E := six_join (w:=[8,7,6,6,5,4,2,1]) sixNode51x154 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x45
  exact E

private theorem sixNode51x158 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 10 9 4 2) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x157 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x10
  exact E

private theorem sixPath51x42 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 11 10 5 3) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x158 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x74 : ([4,3,2]++[4,4]).Perm [5,5,4,3] ∨ ConjugateTable ([4,3,2]++[4,4]) [5,5,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x159 : Both (rowsShape [5,5,4,3]) (six 4 4 4 3 1 1) := by
  have E := six_join (w:=[5,5,4,3]) sixAtom4_3_2x2_2_2_1_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x74
  exact E

private theorem sixMotion51x75 : ([5,5,4,3]++[4,4]).Perm [5,5,4,4,4,3] ∨ ConjugateTable ([5,5,4,3]++[4,4]) [5,5,4,4,4,3] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x160 : Both (rowsShape [5,5,4,4,4,3]) (six 6 6 6 5 1 1) := by
  have E := six_join (w:=[5,5,4,4,4,3]) sixNode51x159 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x75
  exact E

private theorem sixMotion51x76 : ([5,5,4,4,4,3]++[4,2,2,1,1]).Perm [11,9,7,6,2] ∨ ConjugateTable ([5,5,4,4,4,3]++[4,2,2,1,1]) [11,9,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x161 : Both (rowsShape [11,9,7,6,2]) (six 8 8 8 7 3 1) := by
  have E := six_join (w:=[11,9,7,6,2]) sixNode51x160 sixAtom4_2_2_1_1x2_2_2_2_2 (by decide) sixMotion51x76
  exact E

private theorem sixNode51x162 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 10 9 5 1) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x161 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x68
  exact E

private theorem sixPath51x43 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 11 10 6 2) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x162 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x77 : ([5,5,4,3]++[5,3,1]).Perm [5,5,5,4,3,3,1] ∨ ConjugateTable ([5,5,4,3]++[5,3,1]) [5,5,5,4,3,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x163 : Both (rowsShape [5,5,5,4,3,3,1]) (six 6 6 6 5 2 1) := by
  have E := six_join (w:=[5,5,5,4,3,3,1]) sixNode51x159 sixAtom5_3_1x2_2_2_2_1 (by decide) sixMotion51x77
  exact E

private theorem sixMotion51x78 : ([5,5,5,4,3,3,1]++[5,2,2,1]).Perm [11,9,7,5,4] ∨ ConjugateTable ([5,5,5,4,3,3,1]++[5,2,2,1]) [11,9,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x164 : Both (rowsShape [11,9,7,5,4]) (six 8 8 8 7 4 1) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode51x163 sixAtom5_2_2_1x2_2_2_2_2 (by decide) sixMotion51x78
  exact E

private theorem sixMotion51x79 : ([11,9,7,5,4]++[6,2,2]).Perm [11,9,7,6,5,4,2,2] ∨ ConjugateTable ([11,9,7,5,4]++[6,2,2]) [11,9,7,6,5,4,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x165 : Both (rowsShape [11,9,7,6,5,4,2,2]) (six 10 10 10 9 6 1) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,2]) sixNode51x164 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion51x79
  exact E

private theorem sixMotion51x80 : ([11,9,7,6,5,4,2,2]++[3,1,1]).Perm (finiteSourceRows 41) ∨ ConjugateTable ([11,9,7,6,5,4,2,2]++[3,1,1]) (finiteSourceRows 41) :=
  by decide +kernel

private theorem sixPath51x44 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 11 10 7 1) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x165 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion51x80
  exact E

private theorem sixMotion51x81 : ([5,3,2]++[4,4]).Perm [5,5,4,3,1] ∨ ConjugateTable ([5,3,2]++[4,4]) [5,5,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x166 : Both (rowsShape [5,5,4,3,1]) (six 4 4 4 4 1 1) := by
  have E := six_join (w:=[5,5,4,3,1]) sixAtom5_3_2x2_2_2_2_1_1 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x81
  exact E

private theorem sixMotion51x82 : ([5,5,4,3,1]++[4,4]).Perm [5,5,4,4,4,3,1] ∨ ConjugateTable ([5,5,4,3,1]++[4,4]) [5,5,4,4,4,3,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x167 : Both (rowsShape [5,5,4,4,4,3,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[5,5,4,4,4,3,1]) sixNode51x166 sixAtom4_4x2_2_2_2 (by decide) sixMotion51x82
  exact E

private theorem sixMotion51x83 : ([5,5,4,4,4,3,1]++[4,2,2,1]).Perm [11,9,7,6,2] ∨ ConjugateTable ([5,5,4,4,4,3,1]++[4,2,2,1]) [11,9,7,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x168 : Both (rowsShape [11,9,7,6,2]) (six 8 8 8 8 2 1) := by
  have E := six_join (w:=[11,9,7,6,2]) sixNode51x167 sixAtom4_2_2_1x2_2_2_2_1 (by decide) sixMotion51x83
  exact E

private theorem sixNode51x169 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 10 10 3 2) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x168 sixAtom5_4_1x2_2_2_2_1_1 (by decide) sixMotion51x68
  exact E

private theorem sixPath51x45 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 11 11 4 3) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x169 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixNode51x170 : Both (rowsShape [11,9,7,6,5,4,2,1]) (six 10 10 10 10 4 1) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,1]) sixNode51x168 sixAtom5_4_1x2_2_2_2_2 (by decide) sixMotion51x68
  exact E

private theorem sixPath51x46 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 11 11 5 2) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x170 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion51x3
  exact E

private theorem sixMotion51x84 : ([5,5,4,3,1]++[5,2,1]).Perm [5,5,5,4,3,2,1,1] ∨ ConjugateTable ([5,5,4,3,1]++[5,2,1]) [5,5,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode51x171 : Both (rowsShape [5,5,5,4,3,2,1,1]) (six 6 6 6 6 1 1) := by
  have E := six_join (w:=[5,5,5,4,3,2,1,1]) sixNode51x166 sixAtom5_2_1x2_2_2_2 (by decide) sixMotion51x84
  exact E

private theorem sixMotion51x85 : ([5,5,5,4,3,2,1,1]++[5,3,2]).Perm [11,9,7,5,4] ∨ ConjugateTable ([5,5,5,4,3,2,1,1]++[5,3,2]) [11,9,7,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode51x172 : Both (rowsShape [11,9,7,5,4]) (six 8 8 8 8 3 1) := by
  have E := six_join (w:=[11,9,7,5,4]) sixNode51x171 sixAtom5_3_2x2_2_2_2_2 (by decide) sixMotion51x85
  exact E

private theorem sixNode51x173 : Both (rowsShape [11,9,7,6,5,4,2,2]) (six 10 10 10 10 5 1) := by
  have E := six_join (w:=[11,9,7,6,5,4,2,2]) sixNode51x172 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion51x79
  exact E

private theorem sixPath51x47 : Both (rowsShape (finiteSourceRows 41)) (six 11 11 11 11 6 1) := by
  have E := six_join (w:=(finiteSourceRows 41)) sixNode51x173 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion51x80
  exact E

theorem sixEx51_valid : ∀ x ∈ sixEx51, SixLabel.valid 41 x := by
  simp only [sixEx51,List.forall_mem_cons]
  exact ⟨sixPath51x0,
    sixPath51x1,
    sixPath51x2,
    sixPath51x3,
    sixPath51x4,
    sixPath51x5,
    sixPath51x6,
    sixPath51x7,
    sixPath51x8,
    sixPath51x9,
    sixPath51x10,
    sixPath51x11,
    sixPath51x12,
    sixPath51x13,
    sixPath51x14,
    sixPath51x15,
    sixPath51x16,
    sixPath51x17,
    sixPath51x18,
    sixPath51x19,
    sixPath51x20,
    sixPath51x21,
    sixPath51x22,
    sixPath51x23,
    sixPath51x24,
    sixPath51x25,
    sixPath51x26,
    sixPath51x27,
    sixPath51x28,
    sixPath51x29,
    sixPath51x30,
    sixPath51x31,
    sixPath51x32,
    sixPath51x33,
    sixPath51x34,
    sixPath51x35,
    sixPath51x36,
    sixPath51x37,
    sixPath51x38,
    sixPath51x39,
    sixPath51x40,
    sixPath51x41,
    sixPath51x42,
    sixPath51x43,
    sixPath51x44,
    sixPath51x45,
    sixPath51x46,
    sixPath51x47,by simp⟩

#print axioms sixEx51_valid
end
end KiwiLean.S0047.FiniteCore
