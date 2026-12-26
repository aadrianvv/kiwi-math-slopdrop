import KiwiLean.S0047.FiniteThirtyEight
import KiwiLean.S0047.FiniteDoubleLow
import KiwiLean.S0047.FiniteDoubleTall
import KiwiLean.S0047.FiniteDoubleHigh
import KiwiLean.S0047.FiniteDoubleTip
import KiwiLean.S0047.FiniteDoubleAnchor
/-! The finite witness at degree 40 is the index-eight staircase with
two extra arm cells and their transposes. -/
namespace KiwiLean.S0047.FiniteCore.Eight.Two
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source_two : finiteSource 30 = enlarged 8 0 3 (by decide) (by decide) := by
  let β := enlarged 8 0 3 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 8 0 3 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 10 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 30).rowLens = finiteSourceRows 30 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 30, 0 < i)
  change finiteSource 30 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 30).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 8 0 3 from funext col]
  rfl

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_40 {μ : YoungDiagram} (t : Tableau 40 μ) (H : Carve μ 2) :
    Both (finiteSource 30) μ := by
  have F : candidate 8 0 2 = finiteSource 30 :=
    (candidate_eq_enlarged 8 0 2 (by decide)).trans source_two.symm
  have C : (candidate 8 0 2).card = 40 := by rw [F];exact finiteSource_card 30
  rw [←F]
  obtain ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩ := H
  exact anchor_flip (r:=2) flip_two rfl (by decide) du dp (canonicalTableau _ C) t L
    target reg clear v rows base limit

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_40 {μ : YoungDiagram} (t : Tableau 40 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 24) :
    Both (finiteSource 30) μ := by
  have area : μ.card = 40 := by simpa using (Fintype.card_congr t).symm
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 24 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 24 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 24 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 24 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 4
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=30) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩
  have fit : 5 ≤ μ.rowLen 0 := by omega

  have thin : μ.rowLen 0 ≤ μ.rowLen 1+1 := by
    rw [show stripGap 24 = 2 by decide +kernel] at bound
    omega
  by_cases side : μ.colLen 1 = 2 ∧ μ.colLen 0 = 7
  · exact tip t side.1 h side.2.le
  by_cases small : rowPrefix μ 4 ≤ 19
  · exact low area h fit thin small
  by_cases excess : 24 ≤ μ.colLen 0+μ.colLen 1 ∨ 10 ≤ μ.colLen 2
  · exact tall area fit thin excess
  exact realize_40 t (high area h fit thin (by omega) (by omega) (by omega) (by omega))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_40_optimal (a : Tableau 40 (finiteSource 30)) : OptimalSplitSource a := by
  refine strip_step 24 (degree_38_optimal _) ?_ a
  intro b μ t req height bound
  have H := narrow_40 t req height bound
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_40_optimal
end
end KiwiLean.S0047.FiniteCore.Eight.Two
