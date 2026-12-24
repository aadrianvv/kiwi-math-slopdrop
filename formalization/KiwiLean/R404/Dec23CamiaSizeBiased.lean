import KiwiLean.R404.Dec23CamiaClippedMoments
import KiwiLean.R404.WeightedMomentWeakLimit
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! Passage from actual clipped critical-cluster moments to an ordinary
finite weak limit of the size-biased laws. No infinite-cluster event is
hidden in the functional; finite box counts make all its moments integrable. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem clippedSiteVolume_bounds {R:ℝ} (rp:0≤R) (K:ℝ)(ω:Config):
    0≤clippedSiteVolume R K ω ∧ clippedSiteVolume R K ω≤((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent:=
  ⟨div_nonneg (truncatedVolume_nonneg ..) (Real.rpow_nonneg rp _),
    div_le_div_of_nonneg_right (truncatedVolume_le_boxCount ..) (Real.rpow_nonneg rp _)⟩

def camiaWeightedRaw (R K:ℝ):Measure ℝ:=
  ENNReal.ofReal (R^armExponent) • Measure.map (clippedSiteVolume R K)
    ((siteLaw critical).withDensity (fun ω=>ENNReal.ofReal (clippedSiteVolume R K ω)))

theorem camiaWeightedRaw_finite {R:ℝ} (rp:0<R) (K:ℝ):IsFiniteMeasure (camiaWeightedRaw R K):=by
  have integrable:Integrable (clippedSiteVolume R K) (siteLaw critical):=by
    apply (integrable_const (((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent)).mono' (clippedSiteVolume_measurable R K).aestronglyMeasurable
    exact ae_of_all _ fun ω=>by rw [Real.norm_of_nonneg (clippedSiteVolume_bounds rp.le K ω).1];exact (clippedSiteVolume_bounds rp.le K ω).2
  let : IsFiniteMeasure ((siteLaw critical).withDensity (fun ω=>ENNReal.ofReal (clippedSiteVolume R K ω))):=isFiniteMeasure_withDensity_ofReal integrable.hasFiniteIntegral
  unfold camiaWeightedRaw
  refine ⟨?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def camiaWeightedLaw (R K:ℝ):FiniteMeasure ℝ:=if h:0<R then ⟨camiaWeightedRaw R K,camiaWeightedRaw_finite h K⟩ else 0

theorem camiaWeightedLaw_eq {R:ℝ} (rp:0<R) (K:ℝ):(camiaWeightedLaw R K:Measure ℝ)=camiaWeightedRaw R K:=by
  have E:camiaWeightedLaw R K=(⟨camiaWeightedRaw R K,camiaWeightedRaw_finite rp K⟩:FiniteMeasure ℝ):=dite_eq_left rp
  rw [E]
  rfl

theorem camiaWeighted_integral {R:ℝ} (rp:0<R) (K:ℝ) (f:ℝ→ℝ) (hf:Measurable f):
    (∫v,f v ∂(camiaWeightedLaw R K:Measure ℝ))=R^armExponent*∫ω,clippedSiteVolume R K ω*f (clippedSiteVolume R K ω) ∂siteLaw critical:=by
  rw [camiaWeightedLaw_eq rp,camiaWeightedRaw,integral_smul_measure,ENNReal.toReal_ofReal (Real.rpow_nonneg rp.le _),smul_eq_mul,
    integral_map (clippedSiteVolume_measurable R K).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (clippedSiteVolume_measurable R K).ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (clippedSiteVolume_bounds rp.le K _).1,smul_eq_mul]

theorem camiaWeighted_pow {R:ℝ} (rp:0<R) (K:ℝ)(n:ℕ):
    (∫v,v^n ∂(camiaWeightedLaw R K:Measure ℝ))=R^armExponent*∫ω,clippedSiteVolume R K ω^(n+1) ∂siteLaw critical:=by
  rw [camiaWeighted_integral rp K (fun x:ℝ=>x^n) (by fun_prop)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ω=>(pow_succ' (clippedSiteVolume R K ω) n).symm

theorem camiaWeighted_range {R:ℝ} (rp:0<R) (K:ℝ):∀ᵐ v ∂(camiaWeightedLaw R K:Measure ℝ),
    v∈Icc 0 (((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent):=by
  rw [camiaWeightedLaw_eq rp,camiaWeightedRaw]
  apply Eventually.filter_mono (Measure.ae_smul_measure_le _)
  exact (ae_map_iff (clippedSiteVolume_measurable R K).aemeasurable measurableSet_Icc).mpr
    (ae_of_all _ (clippedSiteVolume_bounds rp.le K))

theorem camiaWeighted_weak {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)) (raw:CamiaWholePlaneMultipoints) (K:ℝ):
    ∃v:FiniteMeasure ℝ,Tendsto (fun R:ℝ=>camiaWeightedLaw R K) atTop (𝓝 v):=by
  obtain ⟨U,_,up,_,arm⟩:=critical_box_arms_from_disk_limit hc lim
  let T:=euclideanCutoffBoxScale K
  let B:=latticeVolumeMomentConstant U*T^volumeExponent
  have tp:0<T:=(by norm_num:(0:ℝ)<1).trans_le (le_max_left _ _)
  have bp:0<B:=mul_pos (latticeVolumeMomentConstant_pos U) (Real.rpow_pos_of_pos tp _)
  have fact:∀ᶠ R:ℝ in atTop,FactorialMomentBudget (camiaWeightedLaw R K:Measure ℝ) B:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R R1
    have rp:0<R:=by linarith
    have env:=camiaWeighted_range rp K
    refine ⟨env.mono (fun _ z=>z.1),fun n=>?_,fun n=>?_⟩
    · apply (integrable_const ((((latticeBox (T*R)).ncard:ℝ)/R^volumeExponent)^n)).mono' (measurable_id.pow_const n).aestronglyMeasurable
      filter_upwards [env] with v hv
      change ‖v^n‖≤_
      rw [Real.norm_of_nonneg (pow_nonneg hv.1 _)]
      exact pow_le_pow_left₀ hv.1 hv.2 _
    · rw [camiaWeighted_pow rp]
      exact normalized_truncatedVolume_pow_le_Volume2 R1 (le_max_left _ _) (Nat.succ_pos n) critical up.le (fun n p _=>(arm n p).2)
  obtain ⟨v,_,weak⟩:=weak_tendsto_of_common_factorial_moments (σ:=Unit) atTop (fun _ R=>camiaWeightedLaw R K) bp (fun _=>fact) (fun n=>by
    obtain ⟨a,A⟩:=camia_critical_clipped_moment hc lim raw K (Nat.succ_pos n)
    refine ⟨a,fun _=>A.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    exact (camiaWeighted_pow rp K n).symm)
  exact ⟨v,weak ()⟩

#print axioms camiaWeighted_pow
#print axioms camiaWeighted_weak
end KiwiLean.R404.Triangular.RecordCross
end
