import KiwiLean.R404.ReservoirTiltMoments
import KiwiLean.R404.ReservoirFourthMomentLimit

/-! The exact mean is reached by an actual tilt of a given reservoir record.
Both the centered fourth-moment sum and the physical characteristic gaps
are inherited from the ordinary record's explicit finite data. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1000000 in
theorem normalized_centered_fourth {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {L : ℝ} (hL : 0 < L)
    (hi : Integrable (fun j : ℕ => ((j:ℝ)/L)^4) μ) :
    let c := ∫ j : ℕ, (j:ℝ) ∂μ
    (∫ j : ℕ, normalizedDeviation c L j ∂μ) = 0 ∧
    Integrable (fun j : ℕ => (normalizedDeviation c L j)^4) μ ∧
    (∫ j : ℕ, (normalizedDeviation c L j)^4 ∂μ) ≤ 16 * ∫ j : ℕ, ((j:ℝ)/L)^4 ∂μ := by
  let X (j : ℕ) := (j:ℝ)/L
  have hX : Measurable X := measurable_of_countable _
  have hx : Integrable X μ :=
    (integrable_lowerMoment_of_fourth hX hi (by decide : 1 ≤ 4)).mono' hX.aestronglyMeasurable
      (ae_of_all _ fun j => by rw [Real.norm_eq_abs,pow_one])
  have he (j : ℕ) : (j:ℝ) = L*X j := by dsimp [X]; field_simp
  let c := ∫ j : ℕ, (j:ℝ) ∂μ
  have hc : c = L * ∫ j, X j ∂μ := by
    change (∫ j : ℕ, (j:ℝ) ∂μ) = _
    rw [show (fun j : ℕ => (j:ℝ)) = fun j => L*X j from funext he, integral_const_mul]
  have hN (j : ℕ) : normalizedDeviation c L j = X j - ∫ y, X y ∂μ := by
    rw [normalizedDeviation,sub_div,hc,mul_div_cancel_left₀ _ hL.ne']
  change (∫ j : ℕ, normalizedDeviation c L j ∂μ) = 0 ∧
    Integrable (fun j : ℕ => (normalizedDeviation c L j)^4) μ ∧
    (∫ j : ℕ, (normalizedDeviation c L j)^4 ∂μ) ≤ 16 * ∫ j, X j^4 ∂μ
  simp_rw [hN]
  refine ⟨?_,centered_fourth_le_sixteen hX hi⟩
  rw [integral_sub hx (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

theorem tilted_reservoir_fourth_budget (P Q : ι → Measure ℕ)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (a : ι) (tail : ι → Set ℕ) {L t B : ℝ} {δ : ℝ≥0∞}
    (hL : 0 < L) (ht : t ≤ 1) (hδ : δ ≠ 0)
    (hTail : ∀ i, i ≠ a → δ ≤ P i (tail i))
    (hAnchor : Q a = P a)
    (hQ : ∀ i, i ≠ a → Q i = tiltedReservoir (P i) (tail i) (ENNReal.ofReal t))
    (h4 : ∀ i, Integrable (fun j : ℕ => ((j:ℝ)/L)^4) (P i))
    (hSum : (∑ i, ∫ j : ℕ, ((j:ℝ)/L)^4 ∂P i) ≤ B) :
    let c (i : ι) := ∫ j : ℕ, (j:ℝ) ∂Q i
    (∀ i, (∫ j : ℕ, normalizedDeviation (c i) L j ∂Q i) = 0) ∧
    (∀ i, Integrable (fun j : ℕ => (normalizedDeviation (c i) L j)^4) (Q i)) ∧
    (∑ i, ∫ j : ℕ, (normalizedDeviation (c i) L j)^4 ∂Q i) ≤ 16 * (1+δ⁻¹).toReal * B := by
  let D : ℝ≥0∞ := 1+δ⁻¹
  have hD : D ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hδ⟩
  have hMeasure (i : ι) : Q i ≤ D • P i := by
    by_cases hi : i=a
    · subst i
      rw [hAnchor]
      apply Measure.le_iff'.mpr
      intro A
      rw [Measure.smul_apply,smul_eq_mul]
      exact (one_mul (P a A)).symm.le.trans (mul_le_mul_left le_self_add _)
    · rw [hQ i hi]
      have ht' : ENNReal.ofReal t ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht
      exact tiltedReservoir_le_of_tail _ _ _ _ ht' (hTail i hi)
  have he (i : ι) := nonnegative_moment_le_of_domination hD (hMeasure i) (h4 i)
    (fun j => (sq_nonneg (((j:ℝ)/L)^2)).trans_eq (by ring))
  have hh (i : ι) := normalized_centered_fourth hL (he i).1
  refine ⟨fun i => (hh i).1,fun i => (hh i).2.1,?_⟩
  calc
    _ ≤ ∑ i, 16 * (D.toReal * ∫ j : ℕ, ((j:ℝ)/L)^4 ∂P i) :=
      sum_le_sum (fun i _ => (hh i).2.2.trans (mul_le_mul_of_nonneg_left (he i).2 (by norm_num)))
    _ = 16 * D.toReal * ∑ i, ∫ j : ℕ, ((j:ℝ)/L)^4 ∂P i := by
      rw [← mul_sum, ← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (by positivity)

#print axioms normalized_centered_fourth
#print axioms tilted_reservoir_fourth_budget

end KiwiLean.R404
