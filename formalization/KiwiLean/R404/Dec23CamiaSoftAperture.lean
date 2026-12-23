import KiwiLean.R404.Dec23CamiaSizeBiased
import KiwiLean.R404.Dec23CamiaTailProbe

/-! A true soft finite-size tail observable of clipped cluster cardinality.
The ordinate is bounded at 0 and ∞. A finite Euclidean radius excision
costs only the literal critical disk event; no assertion about boundary
atoms of a scaling limit is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

private theorem probeDiv_bounds (h:ℕ) (u:ℝ):0≤tailProbe h u/max 1 u ∧ tailProbe h u/max 1 u≤1:=by
  have p:0<max 1 u:=(by norm_num:(0:ℝ)<1).trans_le (le_max_left _ _)
  exact ⟨div_nonneg (tailProbe_bounds h u).1 p.le,(div_le_one p).mpr ((tailProbe_bounds h u).2.trans (le_max_left _ _))⟩

def tailProbeQuot (h:ℕ):BoundedContinuousFunction ℝ ℝ:=
  BoundedContinuousFunction.mkOfBound ⟨fun u=>tailProbe h u/max 1 u,
    (continuous_tailProbe h).div (continuous_const.max continuous_id) (fun u=>
      ((by norm_num:(0:ℝ)<1).trans_le (le_max_left 1 u)).ne')⟩ 1 fun x y=>by
    change dist (tailProbe h x/max 1 x) (tailProbe h y/max 1 y)≤_
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [(probeDiv_bounds h x).1,(probeDiv_bounds h y).2],
                       by linarith only [(probeDiv_bounds h x).2,(probeDiv_bounds h y).1]⟩

theorem mul_tailProbeQuot (h:ℕ) (u:ℝ):u*tailProbeQuot h u=tailProbe h u:=by
  change u*(tailProbe h u/max 1 u)=tailProbe h u
  by_cases H:u≤1
  · rw [tailProbe_zero h H,zero_div,mul_zero]
  · have U:0<u:=lt_trans (by norm_num) (lt_of_not_ge H)
    rw [max_eq_right (lt_of_not_ge H).le]
    field_simp [U.ne']

def clippedProbe (K:ℝ) (h:ℕ) (R:ℝ):ℝ:=
  R^armExponent*(∫ω,tailProbe h (clippedSiteVolume R K ω) ∂siteLaw critical)

theorem camia_clippedProbe_limit {c:ℝ}(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (raw:CamiaWholePlaneMultipoints) (K:ℝ) (h:ℕ):
    ∃A:ℝ,Tendsto (clippedProbe K h) atTop (𝓝 A):=by
  obtain ⟨v,W⟩:=camiaWeighted_weak hc disk raw K
  refine ⟨_,(FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp W (tailProbeQuot h)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  rw [camiaWeighted_integral rp K _ (tailProbeQuot h).continuous.measurable]
  simp only [mul_tailProbeQuot,clippedProbe]

private theorem probe_integrable (h:ℕ) (u:Config→ℝ) (mu:Measurable u):
    Integrable (fun ω=>tailProbe h (u ω)) (siteLaw critical):=
  (integrable_const 1).mono' ((continuous_tailProbe h).measurable.comp mu).aestronglyMeasurable
    (ae_of_all _ fun ω=>by rw [Real.norm_of_nonneg (tailProbe_bounds h _).1];exact (tailProbe_bounds h _).2)

theorem volRadius_power_volume {n:ℕ} (p:0<n):(volumeRadius n)^volumeExponent=(n:ℝ):=by
  unfold volumeRadius
  rw [←Real.rpow_mul (Nat.cast_pos.mpr p).le,one_div_mul_cancel (by norm_num [volumeExponent]:volumeExponent≠0),Real.rpow_one]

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
    · change _≤E.indicator (fun _=>(1:ℝ)) ω
      rw [Set.indicator_of_mem H]
      exact abs_le.mpr ⟨by linarith only [(tailProbe_bounds h (scaledNativeCard n ω)).1,(tailProbe_bounds h (clippedSiteVolume R K ω)).2],
        by linarith only [(tailProbe_bounds h (scaledNativeCard n ω)).2,(tailProbe_bounds h (clippedSiteVolume R K ω)).1]⟩
    · have eq:scaledNativeCard n ω=clippedSiteVolume R K ω:=by
        unfold clippedSiteVolume scaledNativeCard
        rw [←originVolume_eq_truncated_on_euclideanNoArm rp.le H,volRadius_power_volume np]
        rfl
      dsimp only [f,g,a]
      rw [Set.indicator_of_notMem H,eq,sub_self,abs_zero]
  have sub:|(∫ω,f ω ∂μ)-(∫ω,g ω ∂μ)|≤μ.real E:=by
    rw [←integral_sub iF iG,←integral_indicator_one mE]
    exact abs_integral_le_integral_abs.trans (integral_mono (iF.sub iG).abs iA bound)
  change |(n:ℝ)^(5/91:ℝ)*(∫ω,f ω ∂μ)-R^armExponent*(∫ω,g ω ∂μ)|≤R^armExponent*μ.real E
  rw [←volRadius_power_arm n,←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
  exact mul_le_mul_of_nonneg_left sub (Real.rpow_nonneg rp.le _)

#print axioms camia_clippedProbe_limit
#print axioms critical_full_probe_minus_clipped
end KiwiLean.R404.Triangular.RecordCross
end
