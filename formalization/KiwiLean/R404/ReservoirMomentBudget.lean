import KiwiLean.R404.ReservoirLocalLimit
import KiwiLean.R404.ReservoirVarianceGap

/-! Fourth centered moments suffice for the analytic moment and variance
budgets. The variance lower bound uses the real part of the near arc gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

theorem abs_pow_le_one_add_fourth (x : ℝ) (p : ℕ) (hp : p ≤ 4) :
    |x|^p ≤ 1 + x^4 := by
  have he : |x|^4 = x^4 := by
    calc
      _ = (|x|^2)^2 := by ring
      _ = (x^2)^2 := by rw [sq_abs]
      _ = _ := by ring
  rw [← he]
  by_cases hx : |x| ≤ 1
  · have H : |x|^p ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
    linarith only [H,pow_nonneg (abs_nonneg x) 4]
  · have H := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hx)) hp
    linarith only [H]

theorem integrable_lowerMoment_of_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (h4 : Integrable (fun x => X x ^ 4) μ) {p : ℕ} (hp : p ≤ 4) :
    Integrable (fun x => |X x|^p) μ := by
  exact ((integrable_const 1).add h4).mono' ((continuous_abs.measurable.comp hX).pow_const p).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact abs_pow_le_one_add_fourth _ _ hp)

theorem secondMoment_sq_le_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h2 : Integrable (fun x => X x ^ 2) μ) (h4 : Integrable (fun x => X x ^ 4) μ) :
    (∫ x, X x^2 ∂μ)^2 ≤ ∫ x, X x^4 ∂μ := by
  let m := ∫ x, X x^2 ∂μ
  have hi : Integrable (fun x => X x^4 - (2*m)*X x^2) μ :=
    h4.sub (h2.const_mul (2*m))
  have eq (x : Ω) : X x^4 - (2*m)*X x^2 + m^2 = (X x^2-m)^2 := by ring
  have h : 0 ≤ ∫ x, X x^4 - (2*m)*X x^2 + m^2 ∂μ :=
    integral_nonneg (fun x => by rw [eq]; exact sq_nonneg _)
  have he : (∫ x, X x^4 - (2*m)*X x^2 + m^2 ∂μ) =
      (∫ x, X x^4 ∂μ) - (2*m)*m + m^2 := by
    rw [integral_add hi (integrable_const _),
      integral_sub h4 (h2.const_mul (2*m)),integral_const_mul,integral_const,
      probReal_univ,one_smul]
  rw [he] at h
  change m^2 ≤ _
  nlinarith only [h]

theorem variance_lower_of_phase_gap (μ : Measure ℕ) [IsProbabilityMeasure μ] (c L a : ℝ)
    (h2 : Integrable (fun j : ℕ => normalizedDeviation c L j ^ 2) μ)
    (hNear : ‖centeredPhaseMean μ (1/L) c‖ ≤ 1-a) :
    2*a ≤ ∫ j : ℕ, normalizedDeviation c L j ^ 2 ∂μ := by
  let X (j : ℕ) := normalizedDeviation c L j
  let F (j : ℕ) := Complex.exp ((1/L:ℝ) * (((j:ℂ)-(c:ℂ))*I))
  have hF : Integrable F μ := (integrable_const (1:ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun j => by
      simp [F,Complex.norm_exp,Complex.mul_re,Complex.sub_im])
  have e (j : ℕ) : (F j).re = Real.cos (1*X j) := by
    simp [F,X,normalizedDeviation,Complex.exp_re,Complex.mul_im,Complex.mul_re,
      Complex.sub_re,Complex.sub_im]
    congr 1
    ring
  apply secondMoment_lower_of_cosine_gap (u := 1) one_ne_zero (measurable_of_countable _) h2
  have he : (∫ j, (F j).re ∂μ) = (∫ j, F j ∂μ).re := (integral_re hF)
  rw [← show (∫ j, (F j).re ∂μ) = ∫ j, Real.cos (1*X j) ∂μ from
     integral_congr_ae (ae_of_all _ e), he]
  simp only [one_pow,mul_one]
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hNear

#print axioms integrable_lowerMoment_of_fourth
#print axioms secondMoment_sq_le_fourth
#print axioms variance_lower_of_phase_gap

end KiwiLean.R404
