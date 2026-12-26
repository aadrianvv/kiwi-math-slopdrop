import KiwiLean.S0047.FiniteFiftyOne
import KiwiLean.S0047.FiniteFourNineLow
import KiwiLean.S0047.FiniteFourNineTall
import KiwiLean.S0047.FiniteFourNineHigh
import KiwiLean.S0047.FiniteFourNineShift
/-! The finite witness at degree 53 is the index-nine staircase with
four extra arm cells and their transposes. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source_four : finiteSource 43 = enlarged 9 1 3 (by decide) (by decide) := by
  let β := enlarged 9 1 3 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 9 1 3 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 12 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 43).rowLens = finiteSourceRows 43 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 43, 0 < i)
  change finiteSource 43 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 43).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 9 1 3 from funext col]
  rfl

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_53 {μ : YoungDiagram} (t : Tableau 53 μ) (H : Carve μ 4 ∨ TwinCarve μ ∨ TripleCarve μ) :
    Both (finiteSource 43) μ := by
  have F : candidate 9 1 2 = finiteSource 43 :=
    (candidate_eq_enlarged 9 1 2 (by decide)).trans source_four.symm
  have C : (candidate 9 1 2).card = 53 := by rw [F];exact finiteSource_card 43
  rw [←F]
  rcases H with ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩ |
    ⟨d,f,g,L,v,du,dp,fg,target,reg,clear,rows,base,limit,path⟩ |
    ⟨L,v,target,reg,clear,rows,base,limit⟩
  · exact anchor_twin (r:=4) rfl (by decide) du dp (canonicalTableau _ C) t L
      target reg clear v rows base limit
  · exact twins fg du dp (canonicalTableau _ C) t L target reg clear v rows base limit path
  exact triples (canonicalTableau _ C) t L target reg clear v rows base limit

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_53 {μ : YoungDiagram} (t : Tableau 53 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 37) :
    Both (finiteSource 43) μ := by
  have area : μ.card = 53 := by simpa using (Fintype.card_congr t).symm
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 37 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 37 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 37 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 37 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 4
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=43) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩
  have fit : 5 ≤ μ.rowLen 0 := by omega

  have thin : μ.rowLen 0 ≤ μ.rowLen 1+1 := by
    rw [show stripGap 37 = 2 by decide +kernel] at bound
    omega
  by_cases small : rowPrefix μ 4 ≤ 19
  · exact low area h fit thin small
  by_cases excess : 34 ≤ μ.colLen 0+μ.colLen 1 ∨ 13 ≤ μ.colLen 2
  · exact tall area fit thin excess
  by_cases shift : μ.rowLen 3+2 ≤ μ.rowLen 2
  · have := μ.rowLen_anti 0 1 (by decide)
    have := μ.rowLen_anti 1 2 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
    exact three_shift area (by omega) (by omega) shift
  by_cases gap : μ.rowLen 2+4 ≤ μ.rowLen 1
  · have := μ.rowLen_anti 2 3 (by decide)
    have := μ.rowLen_anti 0 1 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
    exact two_shift area (by omega) (by omega) gap
  exact realize_53 t (high area h fit thin (by omega) (by omega) (by omega) (by omega) (by omega))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_53_optimal (a : Tableau 53 (finiteSource 43)) : OptimalSplitSource a := by
  refine strip_step 37 (degree_51_optimal _) ?_ a
  intro b μ t req height bound
  have H := narrow_53 t req height bound
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_53_optimal
end
end KiwiLean.S0047.FiniteCore.Nine.Four
