import KiwiLean.R033.SpinProducts

/-! Interpolate the earliest sign using the scalar disintegration at
that time. Translating the independent residual process keeps the
moving coordinate fixed in the estimate for dominated convergence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

abbrev spinAnchor (G : PathLaw stationary) (h : ℝ) : PathLaw stationary where
  Ω := G.Ω
  μ := G.μ
  X := fun t w => G.X (t-h) w
  meas := fun _ => G.meas _
  cont := fun w => (G.cont w).comp (continuous_id.sub continuous_const)
  gaussian := G.gaussian.comp_right (fun t => t-h)
  mean := fun _ => G.mean _
  covar := fun s t => by simp [G.covar,stationary]

theorem spinAnchor_integral (G : PathLaw stationary) (s h : ℝ) {f : C(ℝ,ℝ) → ℝ}
    (mf : Measurable f) :
    (∫ w, f (G.path w) ∂G.μ) =
      ∫ z, f (sechLift (spinAnchor G h) s z) ∂G.μ.prod (gaussianReal 0 1) := by
  refine Eq.trans ?_ (sechLift_integral (spinAnchor G h) s mf)
  rw [←integral_map G.path_meas.aemeasurable mf.aestronglyMeasurable,
    G.path_law_unique (spinAnchor G h),
    integral_map (spinAnchor G h).path_meas.aemeasurable mf.aestronglyMeasurable]

theorem spinAnchor_step (G : PathLaw stationary) (s h : ℝ) (z : G.Ω × ℝ) :
    spin (sechLift (spinAnchor G h) s z (s+h)) =
      spin (z.2 + sinh (h/2)*G.X s z.1) := by
  rw [sechLift_apply,add_sub_cancel_left,stationary,add_sub_cancel_left,arg,
    tanh_eq_sinh_div_cosh]
  change spin (sinh (h/2) / cosh (h/2)*G.X (s+h-h) z.1 + (cosh (h/2))⁻¹*z.2) = _
  rw [add_sub_cancel_right]
  refine Eq.trans ?_ (spin_pos_mul (inv_pos.mpr (cosh_pos (h/2))) _)
  apply congrArg spin
  ring

theorem spinAnchor_limit :
    Tendsto (fun h => h⁻¹ * sinh (h/2)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2)) := by
  have dt := hasDerivAt_iff_tendsto_slope_zero.mp (((hasDerivAt_id' (0:ℝ)).div_const 2).sinh)
  simpa only [zero_add,zero_div,sinh_zero,sub_zero,cosh_zero,one_mul,smul_eq_mul] using dt

variable {ι : Type*}

def spinFirst (G : PathLaw stationary) (I : Finset ι) (t : ι → ℝ) (s : ℝ) : ℝ :=
  ∫ w, spin (G.X s w) * spinProd I (fun i => G.X (t i) w) ∂G.μ

theorem spinFirst_derivative (G : PathLaw stationary) (I : Finset ι)
    {t : ι → ℝ} {s : ℝ} (st : ∀ i ∈ I, s < t i) :
    HasDerivAt (spinFirst G I t)
      (gaussianPDFReal 0 1 0 * ∫ w, G.X s w * spinProd I (fun i => G.X (t i) w) ∂G.μ) s := by
  let L := fun h (z : G.Ω × ℝ) => sechLift (spinAnchor G h) s z
  let B := fun h w => (h⁻¹ * sinh (h/2)) * G.X s w
  let H := fun h (z : G.Ω × ℝ) => spinProd I (fun i => L h z (t i))
  let A := fun w => spinProd I (fun i => G.X (t i) w)
  have mB : ∀ h, Measurable (B h) := fun _ => (G.meas _).const_mul _
  have mH : ∀ h, Measurable (H h) := fun h =>
    measurable_spinProd I fun i => (ContinuousMap.measurable_eval _).comp
      (sechLift_preserving (spinAnchor G h) s).measurable
  have bd : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ w, |B h w| ≤ |G.X s w| := by
    have lim := spinAnchor_limit.abs
    filter_upwards [lim.eventually (gt_mem_nhds (show |(1:ℝ)/2| < 1 by norm_num))]
      with h hh w
    unfold B
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hh.le
  have tH : ∀ᵐ w ∂G.μ, ∀ x : ℝ → ℝ, Tendsto x (𝓝[≠] 0) (𝓝 0) →
      Tendsto (fun h => H h (w,x h)) (𝓝[≠] 0) (𝓝 (A w)) := by
    filter_upwards [sech_nonzero_finset G I t] with w hw
    intro x tx
    have e : spinProd I (fun i => arg (t i-s)*G.X (t i) w) = A w :=
      Finset.prod_congr rfl fun i hi => spin_pos_mul (sech_arg_pos (st i hi)) _
    rw [←e]
    refine spinProd_tendsto I (fun i hi =>
      mul_ne_zero (sech_arg_pos (st i hi)).ne' (hw i hi)) (fun i _ => ?_)
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have lt : Tendsto (fun h => G.X (t i-h) w) (𝓝[≠] 0) (𝓝 (G.X (t i) w)) := by
      have l : Tendsto (fun h => t i - h) (𝓝[≠] 0) (𝓝 (t i)) := by
        simpa using h0.const_sub (t i)
      exact ((G.cont w).tendsto _).comp l
    change Tendsto (fun u => arg (t i-s)*G.X (t i-u) w + stationary (t i) s*x u) _ _
    simpa only [mul_zero,add_zero] using
      (lt.const_mul (arg (t i-s))).add (tx.const_mul (stationary (t i) s))
  have lt := spin_crossing mB mH (fun _ _ => (abs_spinProd _ _).le)
    (G.gaussian.hasGaussianLaw_eval s).integrable.abs bd
    (fun w => spinAnchor_limit.mul_const (G.X s w)) tH
  have eq (h : ℝ) (hn : h ≠ 0) : spinFirst G I t (s+h) - spinFirst G I t s =
      ∫ z, (spin (z.2 + h*B h z.1) - spin z.2) * H h z ∂G.μ.prod (gaussianReal 0 1) := by
    let a := fun y : C(ℝ,ℝ) => spinProd I (fun i => y (t i))
    have ma : Measurable a := measurable_spinProd I fun i => ContinuousMap.measurable_eval _
    let f := fun u (y : C(ℝ,ℝ)) => spin (y u) * a y
    have mf (u) : Measurable (f u) :=
      (measurable_spin.comp (ContinuousMap.measurable_eval _)).mul ma
    have int (u) : Integrable (fun w => f u (G.path w)) G.μ :=
      (integrable_const (1:ℝ)).mono' ((mf u).comp G.path_meas).aestronglyMeasurable
        (ae_of_all _ fun w => by simp [f,a])
    refine (integral_sub (int (s+h)) (int s)).symm.trans ?_
    refine (spinAnchor_integral G s h ((mf (s+h)).sub (mf s))).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change spin (L h z (s+h)) * H h z - spin (L h z s) * H h z = _
    have e : h * B h z.1 = sinh (h/2) * G.X s z.1 := by unfold B; field_simp
    dsimp only [L]
    rw [spinAnchor_step,sechLift_self,e,←sub_mul]
  have e : (2 * gaussianPDFReal 0 1 0 * ∫ w, 1/2 * G.X s w * A w ∂G.μ) =
      gaussianPDFReal 0 1 0 * ∫ w, G.X s w * A w ∂G.μ := by
    simp_rw [mul_assoc (1/2 : ℝ),integral_const_mul]
    ring
  rw [e] at lt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply lt.congr'
  filter_upwards [self_mem_nhdsWithin] with h hn
  rw [eq h hn,smul_eq_mul]

#print axioms spinFirst_derivative
end KiwiLean.R033
