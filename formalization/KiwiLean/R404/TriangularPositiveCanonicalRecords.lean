import KiwiLean.R404.TriangularConditionalProfileTheorem
import KiwiLean.R404.TriangularShieldRowFamily

/-! No positivity hypothesis on any actual lattice atom is needed
once the canonical ordinary tests, moment inputs and marginal Fourier
bounds are available. Uniformity of the constants in the count k is
explicit and the small-count obstruction is avoided. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem positiveRecordInputs_of_canonical_ordinary
    (H : ∃ (lmin : ℕ) (q a K A α D : ℝ) (δ : ℝ≥0∞),
      2000 ≤ lmin ∧ 0 < q ∧ q ≤ 1 ∧ 0 < a ∧ 0 ≤ K ∧
      0 < A ∧ 0 < α ∧ 1 ≤ D ∧ δ ≠ 0 ∧
      1+2*(2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368) ≤ A/2 ∧
      CanonicalShieldOrdinaryData lmin q a K A α D δ) : PositiveRecordInputs := by
  intro x
  obtain ⟨lmin,q,a,K,A,α,D,δ,hl,hq,hq',ha,hK,hA,hα,hD,hδ,hChoose,hData⟩ := H
  have hB : 0 ≤ 2*reservoirMomentBudgetConstant (q^3) (a*q^3) K 368 := mul_nonneg (by norm_num)
    (reservoirMomentBudgetConstant_pos (by positivity) (by positivity) hK 368).le
  exact positive_records_from_eventual_ordinary hB hα hδ
    (eventualOrdinaryRecords_of_canonical_shields x lmin hl hq hq' ha hK hA hα hD hChoose hData)

#print axioms positiveRecordInputs_of_canonical_ordinary
end KiwiLean.R404.Triangular
