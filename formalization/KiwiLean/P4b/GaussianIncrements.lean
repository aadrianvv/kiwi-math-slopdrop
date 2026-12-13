import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Scale-correct polynomial tails, including zero-variance increments. -/
namespace KiwiLean.P4b.Dyadic
open MeasureTheory ProbabilityTheory Real
noncomputable section

def moment (q : ℕ) := ∫ x : ℝ, |x|^q ∂gaussianReal 0 1

lemma moment_nonneg (q : ℕ) : 0 ≤ moment q :=
  integral_nonneg fun _ ↦ by positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Y : Ω → ℝ} {u σ : ℝ}

lemma scaled_normal (hg : HasGaussianLaw Y P) (hc : ∫ ω, Y ω ∂P = 0) :
    P.map Y = (gaussianReal 0 1).map (fun x ↦ √Var[Y; P] * x) := by
  rw [hg.map_eq_gaussianReal,hc,gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  simp only [Real.coe_toNNReal _ (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
  rfl

theorem normal_tail (hg : HasGaussianLaw Y P) (hc : ∫ ω, Y ω ∂P = 0)
    (hσ : 0 ≤ σ) (hv : Var[Y; P] ≤ σ^2) (q : ℕ) (hu : 0 < u) :
    P.real {ω | u ≤ |Y ω|} ≤ moment q * (σ/u)^q := by
  have hm : MeasurableSet {x : ℝ | u ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  let r := √Var[Y; P]
  have hr : r ≤ σ := sqrt_le_iff.mpr ⟨hσ,hv⟩
  have hr' : 0 ≤ r := sqrt_nonneg _
  change P.real (Y ⁻¹' {x : ℝ | u ≤ |x|}) ≤ _
  rw [← map_measureReal_apply_of_aemeasurable hg.aemeasurable hm, scaled_normal hg hc,
    map_measureReal_apply (f := fun x : ℝ ↦ √Var[Y; P] * x) (measurable_const.mul measurable_id) hm]
  have hi : Integrable (fun x : ℝ ↦ |x|^q) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs,id_eq] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) q (by simp)).integrable_norm_pow'
  have hb : ∀ᵐ x ∂gaussianReal 0 1, 0 ≤ σ^q * |x|^q :=
    ae_of_all _ fun _ ↦ by positivity
  have h := mul_meas_ge_le_integral_of_nonneg hb (hi.const_mul (σ^q)) (u^q)
  rw [integral_const_mul] at h
  rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm,mul_comm (moment q)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) h
  intro x hx
  change u ≤ |r*x| at hx
  rw [abs_mul,abs_of_nonneg hr'] at hx
  change u^q ≤ σ^q * |x|^q
  rw [← mul_pow]
  exact pow_le_pow_left₀ hu.le (hx.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))) q

lemma centered_diff (hg : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (s t : ℝ) : ∫ ω, (X s ω - X t ω) ∂P = 0 := by
  rw [integral_sub (hg.hasGaussianLaw_eval s).integrable
      (hg.hasGaussianLaw_eval t).integrable, hc,hc,sub_zero]

#print axioms normal_tail
end
end KiwiLean.P4b.Dyadic
