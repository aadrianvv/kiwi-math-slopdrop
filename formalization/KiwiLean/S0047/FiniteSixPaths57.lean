import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion56
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms40Middle
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone2

/-! Explicit six-row paths at degree 57. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion57x0 : ([3,3,2,1]++[3,3,3,3]).Perm [8,7,6] ∨ ConjugateTable ([3,3,2,1]++[3,3,3,3]) [8,7,6] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode57x0 : Both (rowsShape [8,7,6]) (six 4 4 4 3 3 3) := by
  have E := six_join (w:=[8,7,6]) sixAtom3_3_2_1x2_2_2_1_1_1 sixAtom3_3_3_3x2_2_2_2_2_2 (by decide) sixMotion57x0
  exact E

private theorem sixMotion57x1 : ([8,7,6]++[4,4,4]).Perm [6,6,6,6,3,3,2,1] ∨ ConjugateTable ([8,7,6]++[4,4,4]) [6,6,6,6,3,3,2,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode57x1 : Both (rowsShape [6,6,6,6,3,3,2,1]) (six 6 6 6 5 5 5) := by
  have E := six_join (w:=[6,6,6,6,3,3,2,1]) sixNode57x0 sixAtom4_4_4x2_2_2_2_2_2 (by decide) sixMotion57x1
  exact E

private theorem sixMotion57x2 : ([6,6,6,6,3,3,2,1]++[5,4,2,1]).Perm [12,10,8,6,5,4] ∨ ConjugateTable ([6,6,6,6,3,3,2,1]++[5,4,2,1]) [12,10,8,6,5,4] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode57x2 : Both (rowsShape [12,10,8,6,5,4]) (six 8 8 8 7 7 7) := by
  have E := six_join (w:=[12,10,8,6,5,4]) sixNode57x1 ⟨true,sixAtom5_4_2_1x2_2_2_2_2_2 true⟩ (by decide) sixMotion57x2
  exact E

private theorem sixMotion57x3 : ([12,10,8,6,5,4]++[3,2,1]).Perm [12,10,8,6,5,4,3,2,1] ∨ ConjugateTable ([12,10,8,6,5,4]++[3,2,1]) [12,10,8,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode57x3 : Both (rowsShape [12,10,8,6,5,4,3,2,1]) (six 9 9 9 8 8 8) := by
  have E := six_join (w:=[12,10,8,6,5,4,3,2,1]) sixNode57x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion57x3
  exact E

private theorem sixMotion57x4 : ([12,10,8,6,5,4,3,2,1]++[3,2,1]).Perm (finiteSourceRows 47) ∨ ConjugateTable ([12,10,8,6,5,4,3,2,1]++[3,2,1]) (finiteSourceRows 47) :=
  by decide +kernel

private theorem sixPath57x0 : Both (rowsShape (finiteSourceRows 47)) (six 10 10 10 9 9 9) := by
  have E := six_join (w:=(finiteSourceRows 47)) sixNode57x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion57x4
  exact E

theorem sixEx57_valid : ∀ x ∈ sixEx57, SixLabel.valid 47 x := by
  simp only [sixEx57,List.forall_mem_cons]
  exact ⟨sixPath57x0,by simp⟩

#print axioms sixEx57_valid
end
end KiwiLean.S0047.FiniteCore
