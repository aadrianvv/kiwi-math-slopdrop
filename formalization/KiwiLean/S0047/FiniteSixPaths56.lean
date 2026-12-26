import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion56
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Low
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixAtoms37Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 56. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion56x0 : ([3,3,2]++[3,2,1]).Perm [6,5,3] ∨ ConjugateTable ([3,3,2]++[3,2,1]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x0 : Both (rowsShape [6,5,3]) (six 3 3 2 2 2 2) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_2x2_2_1_1_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x0
  exact E

private theorem sixMotion56x1 : ([6,5,3]++[5,4,3]).Perm [6,6,6,4,3,1] ∨ ConjugateTable ([6,5,3]++[5,4,3]) [6,6,6,4,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x1 : Both (rowsShape [6,6,6,4,3,1]) (six 5 5 4 4 4 4) := by
  have E := six_join (w:=[6,6,6,4,3,1]) sixNode56x0 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion56x1
  exact E

private theorem sixMotion56x2 : ([6,6,6,4,3,1]++[6,4,2]).Perm [6,6,6,6,4,4,3,2,1] ∨ ConjugateTable ([6,6,6,4,3,1]++[6,4,2]) [6,6,6,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x2 : Both (rowsShape [6,6,6,6,4,4,3,2,1]) (six 7 7 6 6 6 6) := by
  have E := six_join (w:=[6,6,6,6,4,4,3,2,1]) sixNode56x1 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion56x2
  exact E

private theorem sixMotion56x3 : ([6,6,6,6,4,4,3,2,1]++[3,2,1]).Perm [12,10,8,6,4,4] ∨ ConjugateTable ([6,6,6,6,4,4,3,2,1]++[3,2,1]) [12,10,8,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x3 : Both (rowsShape [12,10,8,6,4,4]) (six 8 8 7 7 7 7) := by
  have E := six_join (w:=[12,10,8,6,4,4]) sixNode56x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x3
  exact E

private theorem sixMotion56x4 : ([12,10,8,6,4,4]++[3,2,1]).Perm [12,10,8,6,4,4,3,2,1] ∨ ConjugateTable ([12,10,8,6,4,4]++[3,2,1]) [12,10,8,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x4 : Both (rowsShape [12,10,8,6,4,4,3,2,1]) (six 9 9 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,6,4,4,3,2,1]) sixNode56x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x4
  exact E

private theorem sixMotion56x5 : ([12,10,8,6,4,4,3,2,1]++[3,2,1]).Perm (finiteSourceRows 46) ∨ ConjugateTable ([12,10,8,6,4,4,3,2,1]++[3,2,1]) (finiteSourceRows 46) :=
  by decide +kernel

private theorem sixPath56x0 : Both (rowsShape (finiteSourceRows 46)) (six 10 10 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 46)) sixNode56x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x5
  exact E

private theorem sixMotion56x6 : ([3,3,2,1]++[3,3,3,2]).Perm [8,7,5] ∨ ConjugateTable ([3,3,2,1]++[3,3,3,2]) [8,7,5] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x5 : Both (rowsShape [8,7,5]) (six 4 4 4 3 3 2) := by
  have E := six_join (w:=[8,7,5]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3_2x2_2_2_2_2_1 (by decide) sixMotion56x6
  exact E

private theorem sixMotion56x7 : ([8,7,5]++[4,4,4]).Perm [6,6,6,6,3,2,2,1] ∨ ConjugateTable ([8,7,5]++[4,4,4]) [6,6,6,6,3,2,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x6 : Both (rowsShape [6,6,6,6,3,2,2,1]) (six 6 6 6 5 5 4) := by
  have E := six_join (w:=[6,6,6,6,3,2,2,1]) sixNode56x5 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion56x7
  exact E

private theorem sixMotion56x8 : ([6,6,6,6,3,2,2,1]++[4,4,3,1]).Perm [12,10,8,6,4,4] ∨ ConjugateTable ([6,6,6,6,3,2,2,1]++[4,4,3,1]) [12,10,8,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x7 : Both (rowsShape [12,10,8,6,4,4]) (six 8 8 8 7 7 6) := by
  have E := six_join (w:=[12,10,8,6,4,4]) sixNode56x6 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion56x8
  exact E

private theorem sixNode56x8 : Both (rowsShape [12,10,8,6,4,4,3,2,1]) (six 9 9 9 8 8 7) := by
  have E := six_join (w:=[12,10,8,6,4,4,3,2,1]) sixNode56x7 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x4
  exact E

private theorem sixPath56x1 : Both (rowsShape (finiteSourceRows 46)) (six 10 10 10 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 46)) sixNode56x8 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x5
  exact E

private theorem sixMotion56x9 : ([5,4,2]++[5,4,2]).Perm [6,6,4,4,2] ∨ ConjugateTable ([5,4,2]++[5,4,2]) [6,6,4,4,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x9 : Both (rowsShape [6,6,4,4,2]) (six 4 4 4 4 4 2) := by
  have E := six_join (w:=[6,6,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 ⟨true,sixAtom5_4_2x2_2_2_2_2_1 true⟩ (by decide) sixMotion56x9
  exact E

private theorem sixMotion56x10 : ([6,6,4,4,2]++[6,3,2]).Perm [6,6,6,4,4,3,2,2] ∨ ConjugateTable ([6,6,4,4,2]++[6,3,2]) [6,6,6,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x10 : Both (rowsShape [6,6,6,4,4,3,2,2]) (six 6 6 6 6 6 3) := by
  have E := six_join (w:=[6,6,6,4,4,3,2,2]) sixNode56x9 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion56x10
  exact E

private theorem sixMotion56x11 : ([6,6,6,4,4,3,2,2]++[6,3,1,1]).Perm [12,10,8,6,4,4] ∨ ConjugateTable ([6,6,6,4,4,3,2,2]++[6,3,1,1]) [12,10,8,6,4,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x11 : Both (rowsShape [12,10,8,6,4,4]) (six 8 8 8 8 8 4) := by
  have E := six_join (w:=[12,10,8,6,4,4]) sixNode56x10 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion56x11
  exact E

private theorem sixNode56x12 : Both (rowsShape [12,10,8,6,4,4,3,2,1]) (six 9 9 9 9 9 5) := by
  have E := six_join (w:=[12,10,8,6,4,4,3,2,1]) sixNode56x11 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x4
  exact E

private theorem sixPath56x2 : Both (rowsShape (finiteSourceRows 46)) (six 10 10 10 10 10 6) := by
  have E := six_join (w:=(finiteSourceRows 46)) sixNode56x12 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x5
  exact E

private theorem sixMotion56x12 : ([5,3,3,1]++[2]).Perm [5,3,3,2,1] ∨ ConjugateTable ([5,3,3,1]++[2]) [5,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x13 : Both (rowsShape [5,3,3,2,1]) (six 4 2 2 2 2 2) := by
  have E := six_join (w:=[5,3,3,2,1]) sixAtom5_3_3_1x2_2_2_2_2_2Both sixAtom2x2 (by decide) sixMotion56x12
  exact E

private theorem sixMotion56x13 : ([5,3,3,2,1]++[4,4,4]).Perm [5,4,4,4,3,3,2,1] ∨ ConjugateTable ([5,3,3,2,1]++[4,4,4]) [5,4,4,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x14 : Both (rowsShape [5,4,4,4,3,3,2,1]) (six 6 4 4 4 4 4) := by
  have E := six_join (w:=[5,4,4,4,3,3,2,1]) sixNode56x13 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion56x13
  exact E

private theorem sixMotion56x14 : ([5,4,4,4,3,3,2,1]++[5,4,2,1]).Perm [12,10,8,6,2] ∨ ConjugateTable ([5,4,4,4,3,3,2,1]++[5,4,2,1]) [12,10,8,6,2] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x15 : Both (rowsShape [12,10,8,6,2]) (six 8 6 6 6 6 6) := by
  have E := six_join (w:=[12,10,8,6,2]) sixNode56x14 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion56x14
  exact E

private theorem sixMotion56x15 : ([12,10,8,6,2]++[4,4,3,1]).Perm [12,10,8,6,4,4,3,2,1] ∨ ConjugateTable ([12,10,8,6,2]++[4,4,3,1]) [12,10,8,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x16 : Both (rowsShape [12,10,8,6,4,4,3,2,1]) (six 10 8 8 8 8 8) := by
  have E := six_join (w:=[12,10,8,6,4,4,3,2,1]) sixNode56x15 sixAtom4_4_3_1x2_2_2_2_2_2 (by decide) sixMotion56x15
  exact E

private theorem sixPath56x3 : Both (rowsShape (finiteSourceRows 46)) (six 11 9 9 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 46)) sixNode56x16 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x5
  exact E

private theorem sixNode56x17 : Both (rowsShape [6,6,4,4,2]) (six 5 4 4 4 4 1) := by
  have E := six_join (w:=[6,6,4,4,2]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom5_4_2x3_2_2_2_2 (by decide) sixMotion56x9
  exact E

private theorem sixNode56x18 : Both (rowsShape [6,6,6,4,4,3,2,2]) (six 7 6 6 6 6 2) := by
  have E := six_join (w:=[6,6,6,4,4,3,2,2]) sixNode56x17 sixAtom6_3_2x2_2_2_2_2_1 (by decide) sixMotion56x10
  exact E

private theorem sixNode56x19 : Both (rowsShape [12,10,8,6,4,4]) (six 9 8 8 8 8 3) := by
  have E := six_join (w:=[12,10,8,6,4,4]) sixNode56x18 ⟨true,sixAtom6_3_1_1x2_2_2_2_2_1 true⟩ (by decide) sixMotion56x11
  exact E

private theorem sixNode56x20 : Both (rowsShape [12,10,8,6,4,4,3,2,1]) (six 10 9 9 9 9 4) := by
  have E := six_join (w:=[12,10,8,6,4,4,3,2,1]) sixNode56x19 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x4
  exact E

private theorem sixPath56x4 : Both (rowsShape (finiteSourceRows 46)) (six 11 10 10 10 10 5) := by
  have E := six_join (w:=(finiteSourceRows 46)) sixNode56x20 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x5
  exact E

private theorem sixMotion56x16 : ([5,4,2]++[4,3,3]).Perm [6,6,5,3,1] ∨ ConjugateTable ([5,4,2]++[4,3,3]) [6,6,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x21 : Both (rowsShape [6,6,5,3,1]) (six 4 4 4 4 4 1) := by
  have E := six_join (w:=[6,6,5,3,1]) sixAtom5_4_2x2_2_2_2_2_1 sixAtom4_3_3x2_2_2_2_2 (by decide) sixMotion56x16
  exact E

private theorem sixMotion56x17 : ([6,6,5,3,1]++[3,3,3,1]).Perm [6,6,5,3,3,3,3,1,1] ∨ ConjugateTable ([6,6,5,3,1]++[3,3,3,1]) [6,6,5,3,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x22 : Both (rowsShape [6,6,5,3,3,3,3,1,1]) (six 6 6 6 6 6 1) := by
  have E := six_join (w:=[6,6,5,3,3,3,3,1,1]) sixNode56x21 sixAtom3_3_3_1x2_2_2_2_2 (by decide) sixMotion56x17
  exact E

private theorem sixMotion56x18 : ([6,6,5,3,3,3,3,1,1]++[6,2,2]).Perm [12,10,8,4,4,3] ∨ ConjugateTable ([6,6,5,3,3,3,3,1,1]++[6,2,2]) [12,10,8,4,4,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x23 : Both (rowsShape [12,10,8,4,4,3]) (six 8 8 8 8 8 1) := by
  have E := six_join (w:=[12,10,8,4,4,3]) sixNode56x22 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion56x18
  exact E

private theorem sixMotion56x19 : ([12,10,8,4,4,3]++[6,2,2]).Perm [12,10,8,6,4,4,3,2,2] ∨ ConjugateTable ([12,10,8,4,4,3]++[6,2,2]) [12,10,8,6,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

private theorem sixNode56x24 : Both (rowsShape [12,10,8,6,4,4,3,2,2]) (six 10 10 10 10 10 1) := by
  have E := six_join (w:=[12,10,8,6,4,4,3,2,2]) sixNode56x23 sixAtom6_2_2x2_2_2_2_2 (by decide) sixMotion56x19
  exact E

private theorem sixMotion56x20 : ([12,10,8,6,4,4,3,2,2]++[3,1,1]).Perm (finiteSourceRows 46) ∨ ConjugateTable ([12,10,8,6,4,4,3,2,2]++[3,1,1]) (finiteSourceRows 46) :=
  by decide +kernel

private theorem sixPath56x5 : Both (rowsShape (finiteSourceRows 46)) (six 11 11 11 11 11 1) := by
  have E := six_join (w:=(finiteSourceRows 46)) sixNode56x24 sixAtom3_1_1x1_1_1_1_1 (by decide) sixMotion56x20
  exact E

private theorem sixMotion56x21 : ([3,3,3,2,1]++[2]).Perm [6,5,3] ∨ ConjugateTable ([3,3,3,2,1]++[2]) [6,5,3] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode56x25 : Both (rowsShape [6,5,3]) (six 5 2 2 2 2 1) := by
  have E := six_join (w:=[6,5,3]) sixAtom3_3_3_2_1x3_2_2_2_2_1 sixAtom2x2 (by decide) sixMotion56x21
  exact E

private theorem sixNode56x26 : Both (rowsShape [6,6,6,4,3,1]) (six 7 4 4 4 4 3) := by
  have E := six_join (w:=[6,6,6,4,3,1]) sixNode56x25 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion56x1
  exact E

private theorem sixNode56x27 : Both (rowsShape [6,6,6,6,4,4,3,2,1]) (six 9 6 6 6 6 5) := by
  have E := six_join (w:=[6,6,6,6,4,4,3,2,1]) sixNode56x26 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion56x2
  exact E

private theorem sixNode56x28 : Both (rowsShape [12,10,8,6,4,4]) (six 10 7 7 7 7 6) := by
  have E := six_join (w:=[12,10,8,6,4,4]) sixNode56x27 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x3
  exact E

private theorem sixNode56x29 : Both (rowsShape [12,10,8,6,4,4,3,2,1]) (six 11 8 8 8 8 7) := by
  have E := six_join (w:=[12,10,8,6,4,4,3,2,1]) sixNode56x28 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x4
  exact E

private theorem sixPath56x6 : Both (rowsShape (finiteSourceRows 46)) (six 12 9 9 9 9 8) := by
  have E := six_join (w:=(finiteSourceRows 46)) sixNode56x29 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion56x5
  exact E

theorem sixEx56_valid : ∀ x ∈ sixEx56, SixLabel.valid 46 x := by
  simp only [sixEx56,List.forall_mem_cons]
  exact ⟨sixPath56x0,
    sixPath56x1,
    sixPath56x2,
    sixPath56x3,
    sixPath56x4,
    sixPath56x5,
    sixPath56x6,by simp⟩

#print axioms sixEx56_valid
end
end KiwiLean.S0047.FiniteCore
