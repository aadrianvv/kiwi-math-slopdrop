import KiwiLean.R404.ReservoirTiltFrequency
import KiwiLean.R404.ReservoirMomentBudget

/-! Literal upper-tail tilt has a large mean, and the density bound preserves
fourth-moment control after centering. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KiwiLean.R404

theorem cond_expectation_ge_of_mem {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {A : Set ℕ} (hA : μ A ≠ 0) {f : ℕ → ℝ} (hf : Integrable f μ)
    {b : ℝ} (hb : ∀ x ∈ A, b ≤ f x) :
    b ≤ ∫ x, f x ∂ProbabilityTheory.cond μ A := by
  let Q := ProbabilityTheory.cond μ A
  have hP : IsProbabilityMeasure Q := by
    constructor
    unfold Q
    rw [cond_apply' MeasurableSet.univ μ,inter_univ, ENNReal.inv_mul_cancel hA (by finiteness)]
  have he : ∀ᵐ x ∂Q, b ≤ f x :=
    ae_cond_of_forall_mem ((Set.to_countable A).measurableSet) hb
  have H := integral_mono_ae (integrable_const b) (integrable_reservoir_cond hf A hA) he
  rwa [integral_const,probReal_univ,one_smul] at H

theorem mean_sq_le_second {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h1 : Integrable X μ) (h2 : Integrable (fun x => X x ^ 2) μ) :
    (∫ x, X x ∂μ)^2 ≤ ∫ x, X x^2 ∂μ := by
  let m := ∫ x, X x ∂μ
  have hi : Integrable (fun x => X x^2 - (2*m)*X x) μ :=
    h2.sub (h1.const_mul (2*m))
  have eq (x : Ω) : X x^2 - (2*m)*X x + m^2 = (X x-m)^2 := by ring
  have h : 0 ≤ ∫ x, X x^2 - (2*m)*X x + m^2 ∂μ :=
    integral_nonneg (fun x => by rw [eq]; exact sq_nonneg _)
  have he : (∫ x, X x^2 - (2*m)*X x + m^2 ∂μ) =
      (∫ x, X x^2 ∂μ) - (2*m)*m + m^2 := by
    rw [integral_add hi (integrable_const _),
      integral_sub h2 (h1.const_mul (2*m)),integral_const_mul,integral_const,
      probReal_univ,one_smul]
  rw [he] at h
  change m^2 ≤ _
  nlinarith only [h]

theorem sub_fourth_le_eight (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  have H := mul_self_le_mul_self (sq_nonneg (x-y)) h
  nlinarith only [H,sq_nonneg (x^2-y^2)]

theorem centered_fourth_le_sixteen {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (h4 : Integrable (fun x => X x ^ 4) μ) :
    Integrable (fun x => (X x - ∫ y, X y ∂μ)^4) μ ∧
    (∫ x, (X x - ∫ y, X y ∂μ)^4 ∂μ) ≤ 16 * ∫ x, X x^4 ∂μ := by
  let m := ∫ x, X x ∂μ
  have h1 : Integrable X μ :=
    (integrable_lowerMoment_of_fourth hX h4 (by decide : 1 ≤ 4)).mono' hX.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,pow_one])
  have h2 : Integrable (fun x => X x ^ 2) μ := by
    simpa only [sq_abs] using integrable_lowerMoment_of_fourth hX h4 (by decide : 2 ≤ 4)
  have hM : m^4 ≤ ∫ x, X x^4 ∂μ := by
    have H := mul_self_le_mul_self (sq_nonneg m) (mean_sq_le_second h1 h2)
    have H' := secondMoment_sq_le_fourth h2 h4
    nlinarith only [H,H']
  have hBound : Integrable (fun x => 8*(X x^4+m^4)) μ :=
    (h4.add (integrable_const (m^4))).const_mul 8
  have hCenter : Integrable (fun x => (X x-m)^4) μ :=
    hBound.mono' ((hX.sub measurable_const).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact sub_fourth_le_eight _ _)
  refine ⟨hCenter,(integral_mono hCenter hBound (fun x => sub_fourth_le_eight (X x) m)).trans ?_⟩
  rw [integral_const_mul, integral_add h4 (integrable_const _), integral_const,
    probReal_univ,one_smul]
  linarith only [hM]

theorem nonnegative_moment_le_of_domination {f : ℕ → ℝ} {μ ν : Measure ℕ} {D : ℝ≥0∞}
    (hD : D ≠ ∞) (hν : ν ≤ D • μ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    Integrable f ν ∧ (∫ j, f j ∂ν) ≤ D.toReal * ∫ j, f j ∂μ := by
  refine ⟨hf.of_measure_le_smul hD hν, ?_⟩
  have H := integral_mono_measure hν (ae_of_all _ hf0) (hf.smul_measure hD)
  rwa [integral_smul_measure,smul_eq_mul] at H

#print axioms cond_expectation_ge_of_mem
#print axioms centered_fourth_le_sixteen
#print axioms nonnegative_moment_le_of_domination

end KiwiLean.R404
