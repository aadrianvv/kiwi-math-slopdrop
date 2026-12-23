import KiwiLean.R404.Dec23CamiaClippedVolume
import KiwiLean.R404.Dec23VolumeRadius
import KiwiLean.R398.ArmDomain

/-! The finite cluster and its cutoff agree off the actual disk one-arm event. The sharp finite physical aperture price has no continuum or moment-law premises. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

private theorem probe_integrable (h:ℕ) (u:Config→ℝ) (mu:Measurable u):
    Integrable (fun ω=>tailProbe h (u ω)) (siteLaw critical):=
  (integrable_const 1).mono' ((continuous_tailProbe h).measurable.comp mu).aestronglyMeasurable
    (ae_of_all _ fun ω=>by rw [Real.norm_of_nonneg (tailProbe_bounds h _).1];exact (tailProbe_bounds h _).2)

theorem volRadius_power_volume {n:ℕ} (p:0<n):(volumeRadius n)^volumeExponent=(n:ℝ):=by
  unfold volumeRadius
  rw [←Real.rpow_mul (Nat.cast_pos.mpr p).le,div_mul_cancel₀ _ (by norm_num [volumeExponent]:volumeExponent≠0),Real.rpow_one]

theorem volRadius_power_arm (n:ℕ):(volumeRadius n)^armExponent=(n:ℝ)^(5/91:ℝ):=by
  unfold volumeRadius
  rw [←Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num [armExponent,volumeExponent]

/-- Outside a genuine Euclidean one-arm event, clipped and full cardinality
agree. The error concerns ordinary Bernoulli integrals, not a rescaled
unproved limiting field. -/
theorem critical_full_probe_minus_clipped {n:ℕ} (np:0<n) (K:ℝ)(h:ℕ):
    |(n:ℝ)^(5/91:ℝ)*(∫ω,tailProbe h (scaledNativeCard n ω) ∂siteLaw critical)-
     clippedProbe K h (volumeRadius n)|≤(volumeRadius n)^armExponent*diskProb (K*volumeRadius n):=by
  let R:=volumeRadius n
  let μ:=siteLaw critical
  let f:=fun ω=>tailProbe h (scaledNativeCard n ω)
  let g:=fun ω=>tailProbe h (clippedSiteVolume R K ω)
  let E:Set Config:={ω|EuclideanArm (K*R) ω}
  let a:=E.indicator fun _=>(1:ℝ)
  have rp:0<R:=volumeRadius_pos np
  have mE:MeasurableSet E:=measurableSet_euclideanArm _
  have iF:Integrable f μ:=probe_integrable h _ (measurable_scaledNativeCard n)
  have iG:Integrable g μ:=probe_integrable h _ (clippedSiteVolume_measurable R K)
  have iA:Integrable a μ:=(integrable_const 1).indicator mE
  have bound (ω:Config):|f ω-g ω|≤a ω:=by
    by_cases H:ω∈E
    · change |tailProbe h (scaledNativeCard n ω)-tailProbe h (clippedSiteVolume R K ω)|≤E.indicator (fun _=>(1:ℝ)) ω
      rw [Set.indicator_of_mem H]
      exact abs_le.mpr ⟨by linarith only [(tailProbe_bounds h (scaledNativeCard n ω)).1,(tailProbe_bounds h (clippedSiteVolume R K ω)).2],
        by linarith only [(tailProbe_bounds h (scaledNativeCard n ω)).2,(tailProbe_bounds h (clippedSiteVolume R K ω)).1]⟩
    · have eq:scaledNativeCard n ω=clippedSiteVolume R K ω:=by
        unfold clippedSiteVolume scaledNativeCard
        rw [←originVolume_eq_truncated_on_euclideanNoArm (R:=R) (K:=K) rp.le H,show R^volumeExponent=(n:ℝ) from volRadius_power_volume np]
        rfl
      dsimp only [f,g,a]
      rw [Set.indicator_of_notMem H,eq,sub_self,abs_zero]
  have sub:|(∫ω,f ω ∂μ)-(∫ω,g ω ∂μ)|≤μ.real E:=by
    rw [←integral_sub iF iG,←integral_indicator_one mE]
    exact abs_integral_le_integral_abs.trans (integral_mono (iF.sub iG).abs iA bound)
  change |(n:ℝ)^(5/91:ℝ)*(∫ω,f ω ∂μ)-R^armExponent*(∫ω,g ω ∂μ)|≤R^armExponent*μ.real E
  rw [←volRadius_power_arm n,←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
  exact mul_le_mul_of_nonneg_left sub (Real.rpow_nonneg rp.le _)

#print axioms critical_full_probe_minus_clipped
end KiwiLean.R404.Triangular.RecordCross
end
