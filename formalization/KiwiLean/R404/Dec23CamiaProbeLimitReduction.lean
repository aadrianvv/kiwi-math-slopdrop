import KiwiLean.R404.Dec23CamiaTailProbe
import KiwiLean.R404.Dec23CamiaProbeGeometry
import KiwiLean.R404.Dec23CriticalTailLeading
import KiwiLean.R404.Dec23DirectCriticalTail
import KiwiLean.R404.Dec23CofinalMetric

/-! Sharp positive critical volume and single-cardinality amplitudes from
Camia's ordinary same-cluster correlation functions and the Euclidean
one-arm asymptotic. No critical volume limit, rooted continuum process,
occupied area law, or finite-difference limit is an assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_radius_aperture_price {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) {K:ℝ} (hp:0<K):
    ∀ᶠ n:ℕ in atTop,(volumeRadius n)^armExponent*diskProb (K*volumeRadius n)≤(2*c)*K^(-armExponent):=by
  have inf:Tendsto (fun n=>K*volumeRadius n) atTop atTop:=(tendsto_const_mul_atTop_of_pos hp).mpr volumeRadius_tendsto
  have U:=((disk.comp inf).const_mul (K^(-armExponent)))
  have cv:Tendsto (fun n:ℕ=>(volumeRadius n)^armExponent*diskProb (K*volumeRadius n)) atTop (𝓝 (K^(-armExponent)*c)):=by
    apply U.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    change K^(-armExponent)*((K*volumeRadius n)^armExponent*diskProb (K*volumeRadius n))=_
    rw [Real.mul_rpow hp.le (volumeRadius_pos np).le,Real.rpow_neg hp.le]
    field_simp [(Real.rpow_pos_of_pos hp armExponent).ne']
  have Kp:=Real.rpow_pos_of_pos hp (-armExponent)
  exact (cv.eventually (eventually_lt_nhds (show K^(-armExponent)*c<(2*c)*K^(-armExponent) by nlinarith only [mul_pos Kp hc]))).mono (fun _ z=>z.le)

theorem critical_amplitudes_of_clippedProbeLimits {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (limits:∀K:ℝ,∀h:ℕ,∃A:ℝ,Tendsto (clippedProbe K h) atTop (𝓝 A)):
    ∃cV:ℝ,0<cV ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  obtain ⟨B,hB,soft⟩:=integrated_probe_error hc disk
  let z:=fun n:ℕ=>(n:ℝ)^(5/91:ℝ)
  let a:=fun n:ℕ=>z n*finiteClusterVolumeTail critical n
  let err:=fun h:ℕ=>2*B/(h:ℝ)+(2*c)*(h:ℝ)^(-armExponent)
  have zero:Tendsto err atTop (𝓝 0):=by
    simpa only [err,Function.comp_apply,div_eq_mul_inv,mul_zero,add_zero] using
      (((tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop).const_mul (2*B)).add
        (((tendsto_rpow_neg_atTop (by norm_num [armExponent]:0<armExponent)).comp tendsto_natCast_atTop_atTop).const_mul (2*c))
  obtain ⟨cV,V⟩:=scalar_limit_of_cofinal_approximations a err zero (fun h hp=>by
    let K:ℝ:=(h:ℝ)
    obtain ⟨L,CL⟩:=limits K h
    refine ⟨fun n=>clippedProbe K h (volumeRadius n),L,CL.comp volumeRadius_tendsto,?_⟩
    filter_upwards [soft h hp,critical_radius_aperture_price hc disk (show 0<K from Nat.cast_pos.mpr hp),eventually_gt_atTop (0:ℕ)] with n one two np
    let f:=z n*(∫ω,tailProbe h (scaledNativeCard n ω) ∂siteLaw critical)
    exact (abs_sub_le (a n) f (clippedProbe K h (volumeRadius n))).trans
      (add_le_add one ((critical_full_probe_minus_clipped np K h).trans two)))
  obtain ⟨b,_,bp,_,lo⟩:=critical_finite_tail_two_sided_from_disk hc disk
  have pos:b≤cV:=le_of_tendsto_of_tendsto tendsto_const_nhds V (by
    filter_upwards [lo,eventually_gt_atTop (0:ℕ)] with n lower np
    have nr:0<(n:ℝ):=Nat.cast_pos.mpr np
    simpa only [a,z,Real.rpow_neg nr.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos nr ((5:ℝ)/91)),mul_comm] using lower.1)
  exact ⟨cV,bp.trans_le pos,V,by simpa only [show (1+5/91:ℝ)=96/91 by norm_num] using critical_atom_of_tail_amplitude hc disk V⟩

#print axioms critical_radius_aperture_price
#print axioms critical_amplitudes_of_clippedProbeLimits
end KiwiLean.R404.Triangular.RecordCross
end
