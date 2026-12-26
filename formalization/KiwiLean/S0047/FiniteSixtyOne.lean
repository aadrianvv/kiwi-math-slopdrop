import KiwiLean.S0047.FiniteSixtyOneTall
import KiwiLean.S0047.FiniteSixClosed60
import KiwiLean.S0047.FiniteResidualSix

/-! An unconditional optimal witness at degree 61. The first-row
transfer uses the completed ordinary staircase of size 55, so it
requires no hypotheses about other finite degrees. -/
namespace KiwiLean.S0047.FiniteCore.SixtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1500000

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem all_tall {μ : YoungDiagram} (t : Tableau 61 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) : Both (finiteSource 51) μ := by
  by_cases wide : max 2 (μ.rowLen 1)+10 ≤ μ.rowLen 0
  · have size : μ.card = (finiteSource 51).card := by
      rw [finiteSource_card]
      simpa using (Fintype.card_congr t).symm
    rw [source] at size ⊢
    exact enlarged_all_wide (m:=10) (b:=3/2) (s:=1+3%2) (by decide) (by decide)
      (by decide) μ size (by omega) (by omega)
      (Or.inl (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)))
  have thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+10 := by omega
  have bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 45 := by
    rw [show stripGap 45 = 10 by decide +kernel]
    exact thin
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 45 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 45 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 45 (by decide) (by decide) t five bound
  by_cases sixRows : μ.colLen 0 = 6
  · exact sixAt61 t sixRows thin
  exact tall t req (by omega) thin

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_61_optimal (a : Tableau 61 (finiteSource 51)) : OptimalSplitSource a := by
  apply (optimal_iff_double_required (by decide) a (finiteSource_self_conjugate 51)).mpr
  intro μ t req
  by_cases low : μ.colLen 0 ≤ 2
  · obtain ⟨yes,no⟩ := finite_two_row_actual 51 (by decide) a t low
    refine ⟨yes,no.mpr ?_⟩
    have pos : 0 < μ.colLen 0 := by
      by_contra! h
      have z := rowPrefix_eq_card μ (k:=0) (by omega)
      have size : μ.card = 61 := by simpa using (Fintype.card_congr t).symm
      simp [rowPrefix,size] at z
    unfold ExteriorRequired at req
    omega
  have H := all_tall t req (by omega)
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_61_optimal
end
end KiwiLean.S0047.FiniteCore.SixtyOne
