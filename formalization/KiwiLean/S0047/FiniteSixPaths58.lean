import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteSixRegion56
import KiwiLean.S0047.FiniteSixAtoms26Low
import KiwiLean.S0047.FiniteSixAtoms26Middle
import KiwiLean.S0047.FiniteSixAtoms30Middle
import KiwiLean.S0047.FiniteSixCone0

/-! Explicit six-row paths at degree 58. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem sixMotion58x0 : ([4,3,2,1]++[3,2,1]).Perm [7,5,3,1] ∨ ConjugateTable ([4,3,2,1]++[3,2,1]) [7,5,3,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode58x0 : Both (rowsShape [7,5,3,1]) (six 3 3 3 3 2 2) := by
  have E := six_join (w:=[7,5,3,1]) sixAtom4_3_2_1x2_2_2_2_1_1 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion58x0
  exact E

private theorem sixMotion58x1 : ([7,5,3,1]++[5,4,3]).Perm [7,6,6,4,3,1,1] ∨ ConjugateTable ([7,5,3,1]++[5,4,3]) [7,6,6,4,3,1,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode58x1 : Both (rowsShape [7,6,6,4,3,1,1]) (six 5 5 5 5 4 4) := by
  have E := six_join (w:=[7,6,6,4,3,1,1]) sixNode58x0 sixAtom5_4_3x2_2_2_2_2_2 (by decide) sixMotion58x1
  exact E

private theorem sixMotion58x2 : ([7,6,6,4,3,1,1]++[6,4,2]).Perm [7,6,6,6,4,4,3,2,1,1] ∨ ConjugateTable ([7,6,6,4,3,1,1]++[6,4,2]) [7,6,6,6,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode58x2 : Both (rowsShape [7,6,6,6,4,4,3,2,1,1]) (six 7 7 7 7 6 6) := by
  have E := six_join (w:=[7,6,6,6,4,4,3,2,1,1]) sixNode58x1 sixAtom6_4_2x2_2_2_2_2_2 (by decide) sixMotion58x2
  exact E

private theorem sixMotion58x3 : ([7,6,6,6,4,4,3,2,1,1]++[3,2,1]).Perm [13,10,8,6,4,4,1] ∨ ConjugateTable ([7,6,6,6,4,4,3,2,1,1]++[3,2,1]) [13,10,8,6,4,4,1] :=
  Or.inr (short_turn (by decide +kernel))

private theorem sixNode58x3 : Both (rowsShape [13,10,8,6,4,4,1]) (six 8 8 8 8 7 7) := by
  have E := six_join (w:=[13,10,8,6,4,4,1]) sixNode58x2 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion58x3
  exact E

private theorem sixMotion58x4 : ([13,10,8,6,4,4,1]++[3,2,1]).Perm [13,10,8,6,4,4,3,2,1,1] ∨ ConjugateTable ([13,10,8,6,4,4,1]++[3,2,1]) [13,10,8,6,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem sixNode58x4 : Both (rowsShape [13,10,8,6,4,4,3,2,1,1]) (six 9 9 9 9 8 8) := by
  have E := six_join (w:=[13,10,8,6,4,4,3,2,1,1]) sixNode58x3 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion58x4
  exact E

private theorem sixMotion58x5 : ([13,10,8,6,4,4,3,2,1,1]++[3,2,1]).Perm (finiteSourceRows 48) ∨ ConjugateTable ([13,10,8,6,4,4,3,2,1,1]++[3,2,1]) (finiteSourceRows 48) :=
  by decide +kernel

private theorem sixPath58x0 : Both (rowsShape (finiteSourceRows 48)) (six 10 10 10 10 9 9) := by
  have E := six_join (w:=(finiteSourceRows 48)) sixNode58x4 sixAtom3_2_1x1_1_1_1_1_1 (by decide) sixMotion58x5
  exact E

theorem sixEx58_valid : ∀ x ∈ sixEx58, SixLabel.valid 48 x := by
  simp only [sixEx58,List.forall_mem_cons]
  exact ⟨sixPath58x0,by simp⟩

#print axioms sixEx58_valid
end
end KiwiLean.S0047.FiniteCore
