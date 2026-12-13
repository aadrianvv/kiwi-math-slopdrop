module

public import KiwiLean.P5a.ContourMass
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite contour comparisons and the cost of truncation

Pass from finite collections of disjoint contour events to an expectation
under a probability mass function. The cap bounds the cost of removing
trees that have not died out or whose contour exceeds the time budget.
-/

@[expose] public section

namespace KiwiLean.P5a.Forest

open MeasureTheory Finset

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Bounded scores are integrable under a discrete law, even if the ambient
type is uncountable. Only the countable support matters. -/
theorem pmf_integrable_bounded (p : PMF α) (F : α → ℝ) {C : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ C) : Integrable F p.toMeasure := by
  have : Countable p.support := p.support_countable
  rw [← p.restrict_toMeasure_support]
  apply (integrableOn_iff_comap_subtypeVal p.support_countable.measurableSet).mpr
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
  exact ae_of_all _ fun x => by
    rw [Function.comp_apply, Real.norm_of_nonneg (hF _).1]
    exact (hF _).2

/-- A common upper bound for finite comparisons suffices. In particular,
`R` may be the integral of a walk statistic on another probability space. -/
theorem pmf_integral_le_of_finset (p : PMF α) (F : α → ℝ) {C R : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ C)
    (h : ∀ s : Finset α, (∀ x ∈ s, x ∈ p.support) →
      ∑ x ∈ s, (p x).toReal * F x ≤ R) :
    (∫ x, F x ∂p.toMeasure) ≤ R := by
  classical
  rw [p.integral_eq_tsum F (pmf_integrable_bounded p F hF)]
  simp only [smul_eq_mul]
  apply tsum_le_of_sum_le' (by simpa using h ∅ (by simp))
  intro s
  have he : ∑ x ∈ s with x ∈ p.support, (p x).toReal * F x =
      ∑ x ∈ s, (p x).toReal * F x := by
    refine sum_filter_of_ne (fun x _ hx => (p.mem_support_iff x).mpr ?_)
    intro hx'
    exact hx (by rw [hx', ENNReal.toReal_zero, zero_mul])
  rw [← he]
  exact h _ (fun _ hx => (mem_filter.mp hx).2)

/-- Charge at most the deterministic score cap on the union of the two
failure events. The score itself is measured only through depth `a-1`. -/
theorem expected_cutoff {a b m n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    expected B a m ≤
      (∫ f, (Set.indicator {f | generation (a+b) f = [] ∧ (contour f).length ≤ n}
        (capped B a)) f ∂(forestLaw (treeLaw (a+b)) m).toMeasure) +
      (a * B) * ((forestLaw (treeLaw (a+b)) m).toMeasure.real
        {f | generation (a+b) f ≠ [] ∨ n < (contour f).length}) := by
  let p := forestLaw (treeLaw (a+b)) m
  let G := {f | generation (a+b) f = [] ∧ (contour f).length ≤ n}
  have hG : MeasurableSet G := (Set.to_countable G).measurableSet
  have hc : Gᶜ = {f | generation (a+b) f ≠ [] ∨ n < (contour f).length} := by
    ext f
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
  have hi := pmf_integrable_bounded p (capped B a) (C := a * B)
    (fun f => ⟨by unfold capped; positivity, min_le_left _ _⟩)
  rw [← expected_deeper B a b m, ← hc, integral_indicator hG, ← integral_add_compl hG hi]
  apply add_le_add_right
  have he := integral_mono (hi.restrict (s := Gᶜ)) (integrable_const (a * B))
    (fun f => min_le_left _ _)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at he
  exact he

end KiwiLean.P5a.Forest
