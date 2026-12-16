import KiwiLean.R404.ReservoirRecordLimit

/-! The two mean bounds of §9 follow from a raw fourth-moment budget and a
uniform upper-tail atom condition. The exterior skeleton is included only
in the real target bracketing, not in the independent interior product. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404

theorem expectation_le_scale_moment (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {L : ℝ} (hL : 0 < L)
    (h4 : Integrable (fun j : ℕ => ((j:ℝ)/L)^4) μ) :
    Integrable (fun j : ℕ => (j:ℝ)) μ ∧
    (∫ j : ℕ, (j:ℝ) ∂μ) ≤ L*(1+∫ j : ℕ, ((j:ℝ)/L)^4 ∂μ) := by
  let X (j : ℕ) := (j:ℝ)/L
  have H (j : ℕ) : (j:ℝ) = L*X j := by dsimp [X]; field_simp
  have hi : Integrable X μ :=
    (integrable_lowerMoment_of_fourth (measurable_of_countable _) h4 (by decide : 1 ≤ 4)).mono'
      (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun j => by rw [Real.norm_eq_abs,pow_one])
  rw [show (fun j : ℕ => (j:ℝ)) = fun j => L*X j from funext H]
  refine ⟨hi.const_mul L,?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hL.le
  have hb (j : ℕ) : X j ≤ 1 + (X j)^4 :=
    (le_abs_self _).trans (by simpa only [pow_one] using abs_pow_le_one_add_fourth (X j) 1 (by decide))
  have h := integral_mono hi ((integrable_const (1:ℝ)).add h4) hb
  have H4 : Integrable (fun j => (X j)^4) μ := h4
  change _ ≤ (∫ j, 1 + (X j)^4 ∂μ) at h
  rw [integral_add (integrable_const _) H4, integral_const,probReal_univ,one_smul] at h
  exact h

theorem record_mean_bracket_from_upper_tail
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Measure ℕ)
    [∀ i, IsProbabilityMeasure (P i)]
    (a : ι) {L A W target U : ℝ} (hL : 0 < L) (hW : 0 ≤ W)
    (h4 : ∀ i, Integrable (fun j : ℕ => ((j:ℝ)/L)^4) (P i))
    (h4sum : (∑ i, ∫ j : ℕ, ((j:ℝ)/L)^4 ∂P i) ≤ U)
    (hTail : ∀ i, i ≠ a → P i {j : ℕ | 4*A*L ≤ j} ≠ 0)
    (hstart : W + L*((Fintype.card ι:ℝ) + U) ≤ target)
    (hfinish : target ≤ 2*(A*L)*((Fintype.card ι-1:ℕ):ℝ)) :
    let tail : Set ℕ := {j : ℕ | 4*A*L ≤ j}
    let old (i : ι) := ∫ j : ℕ, (j:ℝ) ∂P i
    let new (i : ι) := ∫ j : ℕ, (j:ℝ) ∂ProbabilityTheory.cond (P i) tail
    (∀ i, Integrable (fun j : ℕ => (j:ℝ)) (P i)) ∧
      W + (∑ i,old i) ≤ target ∧
      target ≤ W + (∑ i,keptReservoirMean a old new (1/2) i) := by
  dsimp only
  have H (i : ι) := expectation_le_scale_moment (P i) hL (h4 i)
  refine ⟨fun i => (H i).1, ?_, ?_⟩
  · refine (add_le_add (le_rfl (a := W)) (show (∑ i,∫ j : ℕ, (j:ℝ) ∂P i) ≤
        L*((Fintype.card ι:ℝ) + U) from ?_)).trans hstart
    refine (sum_le_sum (fun i _ => (H i).2)).trans ?_
    rw [← mul_sum, sum_add_distrib, Finset.sum_const, card_univ,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h4sum) hL.le
  · refine hfinish.trans (half_tilt_large a _ _ hW (fun i => integral_nonneg (fun _ => by positivity)) ?_)
    intro i hi
    have H' := cond_expectation_ge_of_mem (hTail i hi) (H i).1
      (f := fun j : ℕ => (j:ℝ)) (b := 4*A*L) (fun _ hj => hj)
    exact (by ring : 4*(A*L) = 4*A*L).le.trans H'

#print axioms record_mean_bracket_from_upper_tail
end KiwiLean.R404
