import KiwiLean.R007.RateSelection

/-! # The single-partition upper bound at every subcritical exponent -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real Gaussian SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace

theorem choose_window {θ σ : ℝ} (hθ : 0 < θ) (hs : 0 ≤ σ) (hσ : σ < θ/2) :
    ∃ (r : ℝ) (N : ℕ), 1 < r ∧ 0 < N ∧
      2*σ*((N:ℝ)+2) < θ*(1-1/r)*N := by
  let r := θ/(θ-2*σ)+1
  have hp : 0 < θ-2*σ := by linarith
  have hr : 1 < r := by unfold r; linarith [div_pos hθ hp]
  have h1 : θ/r < θ-2*σ := by
    rw [div_lt_iff₀ (by linarith : 0 < r)]
    unfold r
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith
  let E := θ*(1-1/r)
  have he : 0 < E-2*σ := by
    unfold E
    rw [mul_sub,mul_one,mul_one_div]
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (4*σ/(E-2*σ))
  have hN' : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨r,N,hr,by exact_mod_cast hN',?_⟩
  have h := (div_lt_iff₀ he).mp hN
  unfold E at h
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem priced_limit (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {B E σ : ℝ} {N : ℕ} (hN : 0 < N) (hs : 0 ≤ σ) (hD : 2*σ*((N:ℝ)+2) < E*N)
    (price : ∀ᶠ T : ℝ in atTop, ∀ a δ : ℝ, 0 ≤ a → δ ≤ envelope (a+T) →
          P.real (softInterval J a T δ) ≤ B*exp (-(E*T))) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * (conjugateProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨C,hC,U,hU,n₀,h⟩ := dyadic_bound law hN hD price
  obtain ⟨K,hK,hk⟩ := power_cover N hs
  unfold Negligible at hU
  have ht := ((((hU.comp (chosen_large N)).abs).const_mul K).add (short_loss σ)).const_mul C
  simp only [abs_zero,mul_zero,zero_add,Function.comp_apply] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  filter_upwards [(chosen_large N).eventually h,fit N,eventually_ge_atTop n₀,
    eventually_gt_atTop (0:ℕ)] with n hn hf hn₀ hn'
  apply (mul_le_mul_of_nonneg_left (hn n hn₀ hf) (by positivity : 0 ≤ (n:ℝ)^σ)).trans
  rw [mul_left_comm _ C,mul_add ((n:ℝ)^σ),abs_mul,abs_of_pos (exp_pos _),← mul_assoc K]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hk n hn') (abs_nonneg _))) le_rfl) hC.le

theorem same_free (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (t : ℝ) :
    P.real (softInterval J 0 t 0) = P.real (freeGrid J t) := by
  let v (i : ℚ) := load (KiwiLean.P4a.grid t i)
  have he (i j : ℚ) : ⟪tests 0 t i,tests 0 t j⟫ = ⟪v i,v j⟫ := by
    unfold tests v
    rw [inner_neg_left,inner_neg_right,neg_neg,zero_add,zero_add]
  have hm : MeasurableSet {z : ℚ → ℝ | ∀ i, z i ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  exact congrArg ENNReal.toReal ((joint_gram_law law law _ _ he).measure_mem_eq hm)

theorem subcritical [IsProbabilityMeasure P]
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧
      Tendsto (fun t => exp (θ*t) * P.real (freeGrid J t)) atTop (𝓝 D) ∧
      ∀ σ : ℝ, σ < θ/2 →
        Tendsto (fun n : ℕ => (n:ℝ)^σ * (conjugateProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨θ,D,hθ,hD,hg,h⟩ := shifted_prefactor law
  simp_rw [same_free law] at hg
  refine ⟨θ,D,hθ,hD,hg,fun σ hσ => ?_⟩
  let τ := max σ 0
  have ht : τ < θ/2 := max_lt hσ (by positivity)
  have hp := le_max_right σ 0
  obtain ⟨r,N,hr,hN,hD'⟩ := choose_window hθ hp ht
  obtain ⟨B,_,hh⟩ := h r hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (priced_limit law hN hp hD' hh)
  · filter_upwards with n
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left _ _))
    ENNReal.toReal_nonneg

#print axioms subcritical
end KiwiLean.R007.Switch.Low.Rate
