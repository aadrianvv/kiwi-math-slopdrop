import KiwiLean.R404.Dec23WeakVolumeRead
/-! Genuine ordinary critical soft reads without specifying an area law.
Each continuous cardinality tent, not just one fixed tail cutoff,
has a signed-universal target as the natural tilt approaches zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
namespace VolumeRead

theorem critical_aperture {c K:ℝ}(Kp:0<K)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    Tendsto (fun R:ℝ=>R^armExponent*diskProb (K*R)) atTop (𝓝 (K^(-armExponent)*c)):=by
  have H:=(disk.comp (tendsto_id.const_mul_atTop Kp)).const_mul (K^(-armExponent))
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  change K^(-armExponent)*((K*R)^armExponent*diskProb (K*R))=_
  rw [Real.mul_rpow Kp.le rp.le,Real.rpow_neg Kp.le]
  field_simp [(Real.rpow_pos_of_pos Kp armExponent).ne']

theorem critical_read_limit (f:VolumeRead){c:ℝ}(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (raw:CamiaWholePlaneMultipoints):
    ∃A:ℝ,Tendsto (f.full critical) atTop (𝓝 A):=by
  let e:=fun j:ℕ=>2*c*(j:ℝ)^(-armExponent)+(j:ℝ)⁻¹
  have zero:Tendsto e atTop (𝓝 0):=by
    simpa only [e,Function.comp_apply,mul_zero,add_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num [armExponent]:0<armExponent)).comp tendsto_natCast_atTop_atTop).const_mul (2*c)).add nat_inv_for_squeeze
  apply scalar_limit_from_filter_balls _ e zero
  intro j jp
  let K:ℝ:=(j:ℝ)
  have Kp:0<K:=Nat.cast_pos.mpr jp
  obtain ⟨v,W⟩:=camiaWeighted_weak hc disk raw K
  let A:=∫u,f.quotient u ∂(v:Measure ℝ)
  have visibleLim:Tendsto (fun R:ℝ=>f.visible critical R K) atTop (𝓝 A):=by
    refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp W f.quotient).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    rw [camiaWeighted_integral rp K _ f.quotient.continuous.measurable]
    simp only [mul_quotient,visible]
  have paid:K^(-armExponent)*c<2*c*K^(-armExponent):=by
    nlinarith only [mul_pos (Real.rpow_pos_of_pos Kp (-armExponent)) hc]
  refine ⟨A,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),(critical_aperture Kp disk).eventually (Iio_mem_nhds paid),
    Metric.tendsto_nhds.mp visibleLim K⁻¹ (inv_pos.mpr Kp)] with R rp cap near
  have cost:=f.true_excision critical rp K
  change |f.full critical R-f.visible critical R K|≤R^armExponent*diskProb (K*R) at cost
  change dist (f.visible critical R K) A<K⁻¹ at near
  rw [Real.dist_eq] at near
  exact (abs_sub_le (f.full critical R) (f.visible critical R K) A).trans (add_le_add (cost.trans cap.le) near.le)

#print axioms critical_read_limit
end VolumeRead
end KiwiLean.R404.Triangular.RecordCross