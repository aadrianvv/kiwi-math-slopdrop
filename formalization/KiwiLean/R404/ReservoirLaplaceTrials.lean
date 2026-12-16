import KiwiLean.R404.ReservoirTrials

/-! Exact Laplace-product bound for the §7(iii) strip trials. The useful
constant is one, not two: a successful fresh reservoir suppresses its
characteristic factor, and no success is conditioned on. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

theorem integral_exp_neg_weighted_indicator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (s : ℝ) :
    (∫ ω, Real.exp (-s*S.indicator (fun _ => (1:ℝ)) ω) ∂μ) =
      1 - (1-Real.exp (-s))*μ.real S := by
  have he (ω : Ω) : Real.exp (-s*S.indicator (fun _ => (1:ℝ)) ω) =
      1 - (1-Real.exp (-s))*S.indicator (1 : Ω → ℝ) ω := by
    by_cases hw : ω ∈ S <;> simp [hw]
  simp_rw [he]
  have hi : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hS
  have hd : (∫ ω, 1 - (1-Real.exp (-s))*S.indicator (1 : Ω → ℝ) ω ∂μ) =
      (∫ _ω : Ω, (1:ℝ) ∂μ) - ∫ ω, (1-Real.exp (-s))*S.indicator (1 : Ω → ℝ) ω ∂μ :=
    integral_sub (integrable_const _) (hi.const_mul _)
  rw [hd,integral_const_mul,integral_indicator_one hS]
  simp

theorem independent_trial_laplace_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (ind : iIndepSet E μ)
    {s p : ℝ} (hs : 0 ≤ s) (hp : ∀ i, p ≤ μ.real (E i)) :
    (∫ ω, Real.exp (-s*trialCount E ω) ∂μ) ≤
      Real.exp (-(1-Real.exp (-s))*p*(Fintype.card ι)) := by
  let X (i : ι) := (E i).indicator (fun _ => (1:ℝ))
  have hm (i : ι) : Measurable (X i) := measurable_const.indicator (hE i)
  have he := (ind.iIndepFun_indicator : iIndepFun X μ).integral_fun_prod_comp
    (fun i => (hm i).aemeasurable) (f := fun _ x => Real.exp (-s*x))
    (fun _ => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
  have h0 : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hx (i : ι) :
      (∫ ω, Real.exp (-s*X i ω) ∂μ) ≤ Real.exp (-(1-Real.exp (-s))*p) := by
    rw [integral_exp_neg_weighted_indicator (hE i)]
    linarith only [mul_le_mul_of_nonneg_left (hp i) h0,
      Real.add_one_le_exp (-(1-Real.exp (-s))*p)]
  have heq (ω : Ω) : Real.exp (-s*trialCount E ω) = ∏ i, Real.exp (-s*X i ω) := by
    rw [trialCount,Finset.mul_sum,Real.exp_sum]
  simp_rw [heq]
  rw [he]
  calc
    _ ≤ ∏ _i : ι, Real.exp (-(1-Real.exp (-s))*p) :=
      prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun i _ => hx i
    _ = _ := by
      rw [prod_const,card_univ,← Real.exp_nat_mul]
      congr 1; ring

theorem retained_trials_characteristic_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (ind : iIndepSet E μ)
    {s p : ℝ} (hs : 0 ≤ s) (hp : ∀ i, p ≤ μ.real (E i))
    {N : Ω → ℝ} (hN : AEStronglyMeasurable N μ) (hdom : ∀ᵐ ω ∂μ, trialCount E ω ≤ N ω)
    {z : ℂ} (hphase : ‖z‖ ≤ ∫ ω, Real.exp (-s*N ω) ∂μ) :
    ‖z‖ ≤ Real.exp (-(1-Real.exp (-s))*p*(Fintype.card ι)) := by
  let F (ω : Ω) := Real.exp (-s*trialCount E ω)
  let G (ω : Ω) := Real.exp (-s*N ω)
  have hF : Integrable F μ := (integrable_const (1:ℝ)).mono'
    (Real.continuous_exp.measurable.comp
      ((measurable_const (a := -s)).mul (measurable_trialCount hE))).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      unfold F
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
        (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) ω))
  have hFG : ∀ᵐ ω ∂μ, G ω ≤ F ω :=
    hdom.mono fun _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hs))
  have hG : Integrable G μ := hF.mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hN.const_mul (-s)))
    (hFG.mono fun ω h => by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  exact hphase.trans ((integral_mono_ae hG hF hFG).trans (independent_trial_laplace_le hE ind hs hp))

#print axioms independent_trial_laplace_le
#print axioms retained_trials_characteristic_le

end KiwiLean.R404
