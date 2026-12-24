import KiwiLean.R404.Dec23CamiaCountingMeasure
import KiwiLean.R404.Dec23CamiaDiskNormalization
import KiwiLean.R404.Dec23VolumeRadius

/-! A weak limit of the actual lattice component counting measures in the
published critical tile-disk unit gives their literal 1/n-area limit, with
a fixed positive scalar. The sets may be random on a coupled sample; this
is a deterministic, samplewise assertion for every choice of finite sets. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

def camiaPublishedWeight (R:ℝ):ℝ≥0:=
  Real.toNNReal (R⁻¹^2/(siteLaw critical).real (camiaCircleArm R))

theorem bare_area_of_weak_counting {I:Type*} {L:Filter I} (R:I→ℝ) (n:I→ℕ)
    (w:I→ℝ≥0) (S:I→Finset Site) {c:ℝ≥0} (cp:0<c)
    (factor:Tendsto (fun i=>(n i:ℝ≥0)*w i) L (𝓝 c)) {v:FiniteMeasure (ℝ×ℝ)}
    (weak:Tendsto (fun i=>areaClusterMeasure (R i) (w i) (S i)) L (𝓝 v)):
    Tendsto (fun i=>areaClusterMeasure (R i) (n i:ℝ≥0)⁻¹ (S i)) L (𝓝 (c⁻¹ • v)):=by
  apply ((factor.inv₀ cp.ne').smul weak).congr'
  filter_upwards [factor.eventually (Ioi_mem_nhds cp)] with i p
  change 0<(n i:ℝ≥0)*w i at p
  have wp:w i≠0:=fun z=>by rw [z,mul_zero] at p;exact p.false
  have np:(n i:ℝ≥0)≠0:=fun z=>by rw [z,zero_mul] at p;exact p.false
  unfold areaClusterMeasure
  rw [smul_smul]
  congr 1
  field_simp [wp,np]

theorem bare_camia_area_limit {I:Type*} {L:Filter I} (n:I→ℕ) (large:Tendsto n L atTop) (S:I→Finset Site)
    {c:ℝ} (cp:0<c) (disk:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c))
    {v:FiniteMeasure (ℝ×ℝ)}
    (published:Tendsto (fun i=>areaClusterMeasure (volumeRadius (n i)) (camiaPublishedWeight (volumeRadius (n i))) (S i)) L (𝓝 v)):
    Tendsto (fun i=>areaClusterMeasure (volumeRadius (n i)) (n i:ℝ≥0)⁻¹ (S i)) L (𝓝 (c.toNNReal • v)):=by
  have rc:0<c⁻¹:=inv_pos.mpr cp
  have factor:Tendsto (fun i=>(n i:ℝ≥0)*camiaPublishedWeight (volumeRadius (n i))) L (𝓝 (c⁻¹).toNNReal):=by
    apply (tendsto_real_toNNReal ((camia_area_weight_ratio cp disk).comp (volumeRadius_tendsto.comp large))).congr'
    filter_upwards [large.eventually_gt_atTop 0] with i np
    have rr:0<volumeRadius (n i):=volumeRadius_pos np
    have units:(volumeRadius (n i))^volumeExponent=(n i:ℝ):=by
      unfold volumeRadius
      rw [←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (by norm_num [volumeExponent]:volumeExponent≠0),Real.rpow_one]
    rw [Function.comp_apply,Function.comp_apply,Real.toNNReal_mul (Real.rpow_nonneg rr.le _),units]
    simp only [Real.toNNReal_natCast,camiaPublishedWeight]
  have H:=bare_area_of_weak_counting _ n _ S (Real.toNNReal_pos.mpr rc) factor published
  simpa only [Real.toNNReal_inv,inv_inv] using H

#print axioms bare_area_of_weak_counting
#print axioms bare_camia_area_limit
end KiwiLean.R404.Triangular.RecordCross
end
