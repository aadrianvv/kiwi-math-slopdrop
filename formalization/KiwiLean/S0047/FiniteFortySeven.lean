import KiwiLean.S0047.FiniteNineBand
import KiwiLean.S0047.FiniteNineHigh
import KiwiLean.S0047.FiniteNineTall
import KiwiLean.S0047.FiniteNineLow
import KiwiLean.S0047.FiniteTwistResidual

/-! The finite witness at degree 47 is the index-nine staircase with
one extra arm cell and its transpose. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source : finiteSource 37 = enlarged 9 0 2 (by decide) (by decide) := by
  let β := enlarged 9 0 2 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 9 0 2 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 10 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 37).rowLens = finiteSourceRows 37 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 37, 0 < i)
  change finiteSource 37 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 37).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 9 0 2 from funext col]
  rfl

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_47 {μ : YoungDiagram} (t : Tableau 47 μ) (H : Carve μ 1) :
    Both (finiteSource 37) μ := by
  have F : candidate 9 0 1 = finiteSource 37 :=
    (candidate_eq_enlarged 9 0 1 (by decide)).trans source.symm
  have C : (candidate 9 0 1).card = 47 := by rw [F];exact finiteSource_card 37
  rw [←F]
  obtain ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩ := H
  exact anchor (r:=1) le_rfl rfl (by decide) du dp (canonicalTableau _ C) t L
    target reg clear v rows base limit

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem all_tall {μ : YoungDiagram} (t : Tableau 47 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) : Both (finiteSource 37) μ := by
  have area : μ.card = 47 := by simpa using (Fintype.card_congr t).symm
  by_cases wide : max 2 (μ.rowLen 1)+2 ≤ μ.rowLen 0
  · have size : μ.card = (finiteSource 37).card := area.trans (finiteSource_card 37).symm
    rw [source] at size ⊢
    exact enlarged_all_wide (m:=9) (b:=0) (s:=2) (by decide) (by decide)
      (by decide) μ size (by omega) (by omega)
      (Or.inl (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)))
  have bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 31 := by
    rw [show stripGap 31 = 8 by decide +kernel]
    omega
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 31 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 31 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 31 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 31 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 5
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=37) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩
  have fit : 6 ≤ μ.rowLen 0 := by omega
  have thin : μ.rowLen 0 ≤ μ.rowLen 1+1 := by omega
  by_cases small : rowPrefix μ 4 ≤ 21
  · exact low area h fit thin small
  by_cases excess : 28 ≤ μ.colLen 0+μ.colLen 1 ∨ 13 ≤ μ.colLen 2
  · exact tall area fit thin excess
  exact realize_47 t (high area h fit thin (by omega) (by omega) (by omega))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_47_optimal (a : Tableau 47 (finiteSource 37)) : OptimalSplitSource a := by
  apply (optimal_iff_double_required (by decide) a (finiteSource_self_conjugate 37)).mpr
  intro μ t req
  by_cases low : μ.colLen 0 ≤ 2
  · obtain ⟨yes,no⟩ := finite_two_row_actual 37 (by decide) a t low
    refine ⟨yes,no.mpr ?_⟩
    have pos : 0 < μ.colLen 0 := by
      by_contra! h
      have z := rowPrefix_eq_card μ (k:=0) (by omega)
      simp [rowPrefix] at z
      have size : μ.card = 47 := by simpa using (Fintype.card_congr t).symm
      omega
    unfold ExteriorRequired at req
    omega
  have H := all_tall t req (by omega)
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_47_optimal
end
end KiwiLean.S0047.FiniteCore.Nine
