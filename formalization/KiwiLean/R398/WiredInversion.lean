import KiwiLean.R398.SmoothWindow

/-!
# Inverting the actual wired loss transform

All random variables are functions of finitely many site bits. Empty
cores contribute zero. Monotonicity of the extremal derivative gives a
uniform modulus bound on the inversion line, so the frequency integral
can be interchanged with the site law.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex MeasureTheory Filter
open scoped Real
noncomputable section

def loss (U : Set Site) (ω : Config) : ℝ :=
  Real.log (radius U) - Real.log (radius (core U ω))

def discount (U : Set Site) (s : ℂ) (ω : Config) : ℂ :=
  if 0 < radius (core U ω) then exp (-s * loss U ω) else 0

def actual (U : Set Site) (s : ℂ) : ℂ := ∫ ω, discount U s ω ∂siteLaw critical

def siteModel (U : Set Site) (s : ℂ) : ℂ := spectrum 6 s * actual U s

theorem zero_mem_of_crad {D : Set ℂ} (h : 0 < crad D) : 0 ∈ D := by
  by_contra out
  have empty : {r | ∃ f : ℂ → ℂ, f 0 = 0 ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      MapsTo f (Metric.ball 0 1) D ∧ ‖deriv f 0‖ = r} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro r ⟨f,zero,_,maps,_⟩
    exact out (zero ▸ maps (Metric.mem_ball_self zero_lt_one))
  rw [crad,empty,Real.sSup_empty] at h
  exact lt_irrefl _ h

theorem loss_nonneg {U : Set Site} (fin : U.Finite) {ω : Config}
    (p : 0 < radius (core U ω)) : 0 ≤ loss U ω := by
  obtain ⟨R,b⟩ := tileRegion_bound fin
  exact sub_nonneg.mpr (Real.log_le_log p
    (crad_mono (zero_mem_of_crad p) (tileRegion_mono (core_subset U ω)) b))

theorem discount_bound {U : Set Site} (fin : U.Finite) (t : ℝ) (ω : Config) :
    ‖discount U (point 1 t) ω‖ ≤ 1 := by
  unfold discount
  split
  next p =>
    rw [norm_exp,Real.exp_le_one_iff,mul_re,neg_re,point_re,ofReal_re,ofReal_im,mul_zero,
      sub_zero,neg_one_mul]
    exact neg_nonpos.mpr (loss_nonneg fin p)
  next => rw [norm_zero];norm_num

theorem discount_measurable {U : Set Site} (fin : U.Finite) :
    Measurable (fun z : Config × ℝ => discount U (point 1 z.2) z.1) := by
  have r : Measurable (fun ω => radius (core U ω)) := by
    apply finite_local_measurable fin
    intro ω ν he
    rw [core_local he]
  have ml := (measurable_const (a := Real.log (radius U))).sub r.log
  have mp : Measurable (fun z : Config × ℝ => -point 1 z.2) :=
    ((point_cont 1).measurable.comp measurable_snd).neg
  exact Measurable.ite (measurableSet_lt measurable_const (r.comp measurable_fst))
    (mp.mul (Complex.measurable_ofReal.comp (ml.comp measurable_fst))).cexp measurable_const

def integrand (U : Set Site) (x : ℝ) (ω : Config) (t : ℝ) : ℂ :=
  (phase x (point 1 t) * spectrum 6 (point 1 t)) * discount U (point 1 t) ω

theorem integrand_integrable {U : Set Site} (fin : U.Finite) (x : ℝ) :
    Integrable (Function.uncurry (integrand U x)) ((siteLaw critical).prod volume) := by
  have base := integrable_phase spectrum_vertical x
  have i := base.norm.comp_snd (siteLaw critical)
  apply Integrable.mono' i ((base.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_snd (μ := siteLaw critical) (ν := (volume : Measure ℝ))).quasiMeasurePreserving).mul
      (discount_measurable fin).aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  change ‖_ * discount U (point 1 z.2) z.1‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (discount_bound fin z.2 z.1)

theorem sample_inversion {U : Set Site} (rp : 0 < radius U) {ℓ : ℝ} (lp : 0 < ℓ)
    (ω : Config) :
    (∫ t, integrand U (Real.log (radius U / ℓ)) ω t) = (2*π:ℂ) * sample window ℓ U ω := by
  by_cases p : 0 < radius (core U ω)
  · let x := Real.log (radius U / ℓ)
    have eq (t : ℝ) : integrand U x ω t =
        phase (x-loss U ω) (point 1 t) * spectrum 6 (point 1 t) := by
      rw [integrand,discount,ite_eq_left p,mul_right_comm,phase,phase,← Complex.exp_add,ofReal_sub]
      congr 2
      ring
    change (∫ t, integrand U x ω t) = _
    simp_rw [eq]
    change back (spectrum 6) (x-loss U ω) = _
    have logeq : -(x-loss U ω) = Real.log (ℓ / radius (core U ω)) := by
      rw [show x = _ from Real.log_div rp.ne' lp.ne',loss,Real.log_div lp.ne' p.ne']
      ring
    rw [back_spectrum,logeq,sample,ite_eq_left p]
  · simp [integrand,discount,sample,p]

theorem site_inversion {U : Set Site} (fin : U.Finite) (rp : 0 < radius U)
    {ℓ : ℝ} (lp : 0 < ℓ) :
    back (siteModel U) (Real.log (radius U / ℓ)) = (2*π:ℂ) * smooth window ℓ U := by
  let x := Real.log (radius U / ℓ)
  have eq (t : ℝ) : phase x (point 1 t) * siteModel U (point 1 t) =
      ∫ ω, integrand U x ω t ∂siteLaw critical := by
    rw [siteModel,actual,← mul_assoc,← integral_const_mul]
    rfl
  change (∫ t : ℝ, phase x (point 1 t) * siteModel U (point 1 t)) = _
  simp_rw [eq]
  rw [← integral_integral_swap (integrand_integrable fin x)]
  unfold x
  simp_rw [sample_inversion rp lp]
  rw [integral_const_mul,smooth]
  exact congrArg (fun z : ℂ => 2 * π * z) (integral_ofReal (𝕜 := ℂ) (μ := siteLaw critical) (f := sample window ℓ U))

theorem site_integrable {U : Set Site} (fin : U.Finite) (x : ℝ) :
    Integrable (fun t => phase x (point 1 t) * siteModel U (point 1 t)) := by
  have h := (integrand_integrable fin x).integral_prod_right
  simpa only [Function.uncurry_apply_pair,integrand,integral_const_mul,mul_assoc,siteModel,actual]
    using h

end
end KiwiLean.R398.Arm.Transform
