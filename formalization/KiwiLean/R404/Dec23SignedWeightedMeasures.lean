import KiwiLean.R404.Dec23CamiaSizeBiased
/-! Honest volume-weighted laws along arbitrary Bernoulli biases. Every
measure uses the true ordinarily clipped origin cluster, possibly infinite
globally. Factorial budgets use only the ordinary local one-arm price. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
def signedWeightedRaw (p:Icc (0:ℝ) 1) (R K:ℝ):Measure ℝ:=
  ENNReal.ofReal (R^armExponent) • Measure.map (clippedSiteVolume R K)
    ((siteLaw p).withDensity (fun ω=>ENNReal.ofReal (clippedSiteVolume R K ω)))

theorem signedWeightedRaw_finite (p:Icc (0:ℝ) 1) {R:ℝ} (rp:0<R) (K:ℝ):IsFiniteMeasure (signedWeightedRaw p R K):=by
  have integrable:Integrable (clippedSiteVolume R K) (siteLaw p):=by
    apply (integrable_const (((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent)).mono' (clippedSiteVolume_measurable R K).aestronglyMeasurable
    exact ae_of_all _ fun ω=>by rw [Real.norm_of_nonneg (clippedSiteVolume_bounds rp.le K ω).1];exact (clippedSiteVolume_bounds rp.le K ω).2
  let : IsFiniteMeasure ((siteLaw p).withDensity (fun ω=>ENNReal.ofReal (clippedSiteVolume R K ω))):=isFiniteMeasure_withDensity_ofReal integrable.hasFiniteIntegral
  unfold signedWeightedRaw
  refine ⟨?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def signedWeightedLaw (p:Icc (0:ℝ) 1) (R K:ℝ):FiniteMeasure ℝ:=if h:0<R then ⟨signedWeightedRaw p R K,signedWeightedRaw_finite p h K⟩ else 0

theorem signedWeightedLaw_eq (p:Icc (0:ℝ) 1) {R:ℝ} (rp:0<R) (K:ℝ):(signedWeightedLaw p R K:Measure ℝ)=signedWeightedRaw p R K:=by
  have E:signedWeightedLaw p R K=(⟨signedWeightedRaw p R K,signedWeightedRaw_finite p rp K⟩:FiniteMeasure ℝ):=dite_eq_left rp
  rw [E]
  rfl

theorem signedWeighted_integral (p:Icc (0:ℝ) 1) {R:ℝ} (rp:0<R) (K:ℝ) (f:ℝ→ℝ) (hf:Measurable f):
    (∫v,f v ∂(signedWeightedLaw p R K:Measure ℝ))=R^armExponent*∫ω,clippedSiteVolume R K ω*f (clippedSiteVolume R K ω) ∂siteLaw p:=by
  rw [signedWeightedLaw_eq p rp,signedWeightedRaw,integral_smul_measure,ENNReal.toReal_ofReal (Real.rpow_nonneg rp.le _),smul_eq_mul,
    integral_map (clippedSiteVolume_measurable R K).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (clippedSiteVolume_measurable R K).ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (clippedSiteVolume_bounds rp.le K _).1,smul_eq_mul]

theorem signedWeighted_pow (p:Icc (0:ℝ) 1) {R:ℝ} (rp:0<R) (K:ℝ)(n:ℕ):
    (∫v,v^n ∂(signedWeightedLaw p R K:Measure ℝ))=R^armExponent*∫ω,clippedSiteVolume R K ω^(n+1) ∂siteLaw p:=by
  rw [signedWeighted_integral p rp K (fun x:ℝ=>x^n) (by fun_prop)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ω=>(pow_succ' (clippedSiteVolume R K ω) n).symm

theorem signedWeighted_range (p:Icc (0:ℝ) 1) {R:ℝ} (rp:0<R) (K:ℝ):∀ᵐ v ∂(signedWeightedLaw p R K:Measure ℝ),
    v∈Icc 0 (((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent):=by
  rw [signedWeightedLaw_eq p rp,signedWeightedRaw]
  apply Eventually.filter_mono (Measure.ae_smul_measure_le _)
  exact (ae_map_iff (clippedSiteVolume_measurable R K).aemeasurable measurableSet_Icc).mpr
    (ae_of_all _ (clippedSiteVolume_bounds rp.le K))

theorem signed_factorial_range (p:Icc (0:ℝ) 1){R K A:ℝ}(r1:1≤R)(A0:0≤A)
    (arms:∀r:ℕ,0<r→(r:ℝ)≤euclideanCutoffBoxScale K*R/2→(siteLaw p).real {w|(r:ℝ≥0∞)≤clusterRadius w}≤A*(r:ℝ)^(-armExponent)):
    FactorialMomentBudget (signedWeightedLaw p R K:Measure ℝ)
      (latticeVolumeMomentConstant A*(euclideanCutoffBoxScale K)^volumeExponent):=by
  have rp:0<R:=by linarith
  have env:=signedWeighted_range p rp K
  refine ⟨env.mono (fun _ z=>z.1),fun n=>?_,fun n=>?_⟩
  · apply (integrable_const ((((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent)^n)).mono' (measurable_id.pow_const n).aestronglyMeasurable
    filter_upwards [env] with v hv
    change ‖v^n‖≤_
    rw [Real.norm_of_nonneg (pow_nonneg hv.1 _)]
    exact pow_le_pow_left₀ hv.1 hv.2 _
  · rw [signedWeighted_pow p rp]
    exact normalized_truncatedVolume_pow_le_Volume2 r1 (le_max_left _ _) (Nat.succ_pos n) p A0 arms

theorem signed_critical_measure (R K:ℝ):signedWeightedLaw critical R K=camiaWeightedLaw R K:=rfl

#print axioms signed_factorial_range
end KiwiLean.R404.Triangular.RecordCross
