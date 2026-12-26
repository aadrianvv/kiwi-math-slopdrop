import KiwiLean.S0047.FiniteEightBand
import KiwiLean.S0047.FiniteEightHigh
import KiwiLean.S0047.FiniteEightTall
import KiwiLean.S0047.FiniteEightLow
import KiwiLean.S0047.FiniteTwistResidual

/-! The finite witness at degree 38 is the index-eight staircase with
one extra arm cell and its transpose. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source : finiteSource 28 = enlarged 8 0 2 (by decide) (by decide) := by
  let β := enlarged 8 0 2 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 8 0 2 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 9 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 28).rowLens = finiteSourceRows 28 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 28, 0 < i)
  change finiteSource 28 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 28).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 8 0 2 from funext col]
  rfl

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_38 {μ : YoungDiagram} (t : Tableau 38 μ) (H : Carve μ 1) :
    Both (finiteSource 28) μ := by
  have F : candidate 8 0 1 = finiteSource 28 :=
    (candidate_eq_enlarged 8 0 1 (by decide)).trans source.symm
  have C : (candidate 8 0 1).card = 38 := by rw [F];exact finiteSource_card 28
  rw [←F]
  obtain ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩ := H
  exact anchor (r:=1) le_rfl rfl (by decide) du dp (canonicalTableau _ C) t L
    target reg clear v rows base limit

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem all_tall {μ : YoungDiagram} (t : Tableau 38 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) : Both (finiteSource 28) μ := by
  have area : μ.card = 38 := by simpa using (Fintype.card_congr t).symm
  by_cases wide : max 2 (μ.rowLen 1)+2 ≤ μ.rowLen 0
  · have size : μ.card = (finiteSource 28).card := area.trans (finiteSource_card 28).symm
    rw [source] at size ⊢
    exact enlarged_all_wide (m:=8) (b:=0) (s:=2) (by decide) (by decide)
      (by decide) μ size (by omega) (by omega)
      (Or.inl (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)))
  have bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 22 := by
    rw [show stripGap 22 = 8 by decide +kernel]
    omega
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 22 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 22 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 22 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 22 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 4
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=28) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩
  have fit : 5 ≤ μ.rowLen 0 := by omega
  have thin : μ.rowLen 0 ≤ μ.rowLen 1+1 := by omega
  by_cases small : rowPrefix μ 4 ≤ 19
  · exact low area h fit thin small
  by_cases excess : 24 ≤ μ.colLen 0+μ.colLen 1 ∨ 10 ≤ μ.colLen 2
  · exact tall area fit thin excess
  have := μ.colLen_anti 0 1 (by decide)
  exact realize_38 t (high area h fit thin (by omega) (by omega) (by omega))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_38_optimal (a : Tableau 38 (finiteSource 28)) : OptimalSplitSource a := by
  apply (optimal_iff_double_required (by decide) a (finiteSource_self_conjugate 28)).mpr
  intro μ t req
  by_cases low : μ.colLen 0 ≤ 2
  · obtain ⟨yes,no⟩ := finite_two_row_actual 28 (by decide) a t low
    refine ⟨yes,no.mpr ?_⟩
    have pos : 0 < μ.colLen 0 := by
      by_contra! h
      have z := rowPrefix_eq_card μ (k:=0) (by omega)
      simp [rowPrefix] at z
      have size : μ.card = 38 := by simpa using (Fintype.card_congr t).symm
      omega
    unfold ExteriorRequired at req
    omega
  have H := all_tall t req (by omega)
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_38_optimal
end
end KiwiLean.S0047.FiniteCore.Eight
