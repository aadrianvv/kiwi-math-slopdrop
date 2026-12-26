import KiwiLean.S0047.FiniteFortySeven
import KiwiLean.S0047.FiniteNineThreeTall
import KiwiLean.S0047.FiniteNineThreeHigh
import KiwiLean.S0047.FiniteNineThreeLow
import KiwiLean.S0047.FiniteNineTwins
import KiwiLean.S0047.FiniteNineTips
import KiwiLean.S0047.FiniteNineThreeShift
import KiwiLean.S0047.FiniteNineShort

/-! The finite witness at degree 51 is the index-nine staircase with
three extra arm cells and their transposes. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source_three : finiteSource 41 = enlarged 9 1 2 (by decide) (by decide) := by
  let β := enlarged 9 1 2 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 9 1 2 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 11 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 41).rowLens = finiteSourceRows 41 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 41, 0 < i)
  change finiteSource 41 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 41).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 9 1 2 from funext col]
  rfl

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_51 {μ : YoungDiagram} (t : Tableau 51 μ) (H : Carve μ 3 ∨ TwinCarve μ 3) :
    Both (finiteSource 41) μ := by
  have F : candidate 9 1 1 = finiteSource 41 :=
    (candidate_eq_enlarged 9 1 1 (by decide)).trans source_three.symm
  have C : (candidate 9 1 1).card = 51 := by rw [F];exact finiteSource_card 41
  rw [←F]
  rcases H with ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩|
    ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩
  · exact anchor (r:=3) le_rfl rfl (by decide) du dp (canonicalTableau _ C) t L
      target reg clear v rows base limit
  exact twins (r:=3) le_rfl rfl (by decide) du dp (canonicalTableau _ C) t L
    target reg clear v rows base limit


attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_51 {μ : YoungDiagram} (t : Tableau 51 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 35) :
    Both (finiteSource 41) μ := by
  have area : μ.card = 51 := by simpa using (Fintype.card_congr t).symm
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 35 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 35 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 35 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 35 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 5
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=41) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩
  have fit : 6 ≤ μ.rowLen 0 := by omega

  have thin : μ.rowLen 0 ≤ μ.rowLen 1+3 := by
    rw [show stripGap 35 = 4 by decide +kernel] at bound
    omega
  by_cases small : μ.colLen 0 ≤ 9
  · have side : 2 ≤ μ.colLen 1 :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 1))
    by_cases edge : μ.colLen 1 = 2
    · exact tip t edge h small
    by_cases shift : μ.rowLen 3+2 ≤ μ.rowLen 2
    · exact three_shift area (by omega) fit shift
    exact realize_51 t (short_choice area h small fit thin (by omega) (by omega))
  by_cases excess : 32 ≤ μ.colLen 0+μ.colLen 1 ∨ 13 ≤ μ.colLen 2
  · exact large_three area fit thin excess
  by_cases low : rowPrefix μ 4 ≤ 21
  · by_cases edge : μ.rowLen 0=6 ∧ μ.rowLen 1=5 ∧ μ.rowLen 2=5 ∧ μ.rowLen 3=5 ∧ μ.rowLen 4=5
    · have cross : 21 ≤ rowPrefix μ 4 := by
        simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
        omega
      have thick := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 4))
      exact realize_51 t (Or.inl (high_three area (by omega) fit thin cross (Or.inr thick)
        (by omega) (by omega)))
    exact low_three area h fit thin low edge
  exact realize_51 t (Or.inl (high_three area (by omega) fit thin (by omega) (Or.inl (by omega))
    (by omega) (by omega)))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_51_optimal (a : Tableau 51 (finiteSource 41)) : OptimalSplitSource a := by
  refine strip_step 35 (degree_47_optimal _) ?_ a
  intro b μ t req height bound
  have H := narrow_51 t req height bound
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_51_optimal
end
end KiwiLean.S0047.FiniteCore.Nine
