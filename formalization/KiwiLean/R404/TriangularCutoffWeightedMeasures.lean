import KiwiLean.R404.TriangularSpatialMomentLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! R404 §4: the measures for the truncated spatial moment problem.
Weight by the scaled volume before taking weak limits; dividing a
test by the volume on compact sets away from zero recovers the
unweighted vague-convergence problem. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

def scaledClusterVolume (R : ℝ) (ω : Config) : ℝ :=
  ((clusterVolume ω).toNat:ℝ)/R^volumeExponent

theorem measurable_scaledClusterVolume (R : ℝ) : Measurable (scaledClusterVolume R) :=
  ((measurable_of_countable (fun n : ℕ∞ => (n.toNat:ℝ))).comp measurable_clusterVolume).div_const _

theorem scaledClusterVolume_nonneg {R : ℝ} (hR : 0 ≤ R) (ω : Config) :
    0 ≤ scaledClusterVolume R ω := div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hR _)

def cutoffVolumeMeasure (p : Set.Icc (0:ℝ) 1) (R K : ℝ) : Measure ℝ :=
  ENNReal.ofReal (R^armExponent) •
    Measure.map (scaledClusterVolume R) ((siteLaw p).restrict (euclideanNoArm R K))

def cutoffWeightedVolumeMeasure (p : Set.Icc (0:ℝ) 1) (R K : ℝ) : Measure ℝ :=
  ENNReal.ofReal (R^armExponent) •
    Measure.map (scaledClusterVolume R)
      (((siteLaw p).restrict (euclideanNoArm R K)).withDensity
        (fun ω => ENNReal.ofReal (scaledClusterVolume R ω)))

theorem integrableOn_scaledClusterVolume_cutoff (p : Set.Icc (0:ℝ) 1) {R : ℝ}
    (hR : 0 < R) (K : ℝ) : IntegrableOn (scaledClusterVolume R) (euclideanNoArm R K) (siteLaw p) := by
  let L := euclideanCutoffBoxScale K*R
  let μ := (siteLaw p).restrict (euclideanNoArm R K)
  change Integrable (scaledClusterVolume R) μ
  have H₀ : IntegrableOn (fun ω => truncatedVolume L ω ^ 1) (euclideanNoArm R K) (siteLaw p) :=
    (integrable_truncatedVolume_pow L 1 (siteLaw p)).integrableOn
  have H := H₀.div_const (R^volumeExponent)
  refine H.congr ?_
  filter_upwards [ae_restrict_mem (μ := siteLaw p) (measurableSet_euclideanNoArm R K)] with ω hω
  simp only [pow_one]
  rw [← originVolume_eq_truncated_on_euclideanNoArm hR.le hω]
  rfl

theorem isFiniteMeasure_cutoffWeightedVolumeMeasure (p : Set.Icc (0:ℝ) 1)
    {R : ℝ} (hR : 0 < R) (K : ℝ) : IsFiniteMeasure (cutoffWeightedVolumeMeasure p R K) := by
  let : IsFiniteMeasure (((siteLaw p).restrict (euclideanNoArm R K)).withDensity
      (fun ω => ENNReal.ofReal (scaledClusterVolume R ω))) :=
    isFiniteMeasure_withDensity_ofReal (integrableOn_scaledClusterVolume_cutoff p hR K).hasFiniteIntegral
  unfold cutoffWeightedVolumeMeasure
  refine ⟨?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top (Measure.map (scaledClusterVolume R) _) univ)

def cutoffWeightedFiniteMeasure (p : Set.Icc (0:ℝ) 1) (R K : ℝ) : FiniteMeasure ℝ :=
  if hR : 0 < R then ⟨cutoffWeightedVolumeMeasure p R K,isFiniteMeasure_cutoffWeightedVolumeMeasure p hR K⟩
  else 0

theorem cutoffWeightedFiniteMeasure_toMeasure (p : Set.Icc (0:ℝ) 1) {R : ℝ} (hR : 0 < R) (K : ℝ) :
    (cutoffWeightedFiniteMeasure p R K : Measure ℝ) = cutoffWeightedVolumeMeasure p R K := by
  have H : cutoffWeightedFiniteMeasure p R K =
      (⟨cutoffWeightedVolumeMeasure p R K,isFiniteMeasure_cutoffWeightedVolumeMeasure p hR K⟩ : FiniteMeasure ℝ) :=
    dite_eq_left hR
  rw [H]
  rfl

theorem integral_cutoffWeightedVolumeMeasure (p : Set.Icc (0:ℝ) 1)
    {R : ℝ} (hR : 0 ≤ R) (K : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂cutoffWeightedVolumeMeasure p R K) =
      R^armExponent * ∫ ω in euclideanNoArm R K,
        scaledClusterVolume R ω * f (scaledClusterVolume R ω) ∂siteLaw p := by
  unfold cutoffWeightedVolumeMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (Real.rpow_nonneg hR _),smul_eq_mul,
    integral_map (measurable_scaledClusterVolume R).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_scaledClusterVolume R).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (scaledClusterVolume_nonneg hR _),smul_eq_mul]

theorem integral_cutoffWeightedFiniteMeasure_pow (p : Set.Icc (0:ℝ) 1)
    {R : ℝ} (hR : 0 < R) (K : ℝ) (n : ℕ) :
    (∫ x, x^n ∂(cutoffWeightedFiniteMeasure p R K : Measure ℝ)) =
      euclideanCutoffMoment p R K (n+1) := by
  rw [cutoffWeightedFiniteMeasure_toMeasure p hR K,
    integral_cutoffWeightedVolumeMeasure p hR.le K (fun x : ℝ => x^n) (by fun_prop),euclideanCutoffMoment]
  congr 1
  apply setIntegral_congr_fun (measurableSet_euclideanNoArm R K)
  intro ω _
  change scaledClusterVolume R ω*(scaledClusterVolume R ω)^n = (scaledClusterVolume R ω)^(n+1)
  rw [pow_succ,mul_comm]

theorem ae_cutoffWeightedFiniteMeasure_nonneg (p : Set.Icc (0:ℝ) 1) (R K : ℝ) :
    ∀ᵐ x ∂(cutoffWeightedFiniteMeasure p R K : Measure ℝ), 0 ≤ x := by
  by_cases hR : 0 < R
  · rw [cutoffWeightedFiniteMeasure_toMeasure p hR K,ae_iff,cutoffWeightedVolumeMeasure,
      Measure.smul_apply,smul_eq_mul,Measure.map_apply (measurable_scaledClusterVolume R)
      (show MeasurableSet {x : ℝ | ¬0 ≤ x} from
        (measurableSet_le (f := fun _ : ℝ => (0:ℝ)) (g := fun x => x) measurable_const measurable_id).compl)]
    suffices H : scaledClusterVolume R ⁻¹' {x : ℝ | ¬0 ≤ x} = ∅ by rw [H,measure_empty,mul_zero]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact hω (scaledClusterVolume_nonneg hR.le ω)
  · have H : cutoffWeightedFiniteMeasure p R K = 0 := dite_eq_right hR
    simp [H]

theorem integral_cutoffVolumeMeasure_eq_div_weight (p : Set.Icc (0:ℝ) 1)
    {R : ℝ} (hR : 0 ≤ R) (K : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (h0 : f 0 = 0) :
    (∫ x, f x ∂cutoffVolumeMeasure p R K) =
      ∫ x, f x/x ∂cutoffWeightedVolumeMeasure p R K := by
  rw [integral_cutoffWeightedVolumeMeasure p hR K (fun x => f x/x) (hf.div measurable_id),
    cutoffVolumeMeasure,integral_smul_measure,ENNReal.toReal_ofReal (Real.rpow_nonneg hR _),
    integral_map (measurable_scaledClusterVolume R).aemeasurable hf.aestronglyMeasurable,smul_eq_mul]
  congr 1
  apply setIntegral_congr_fun (measurableSet_euclideanNoArm R K)
  intro ω _
  change f (scaledClusterVolume R ω) =
    scaledClusterVolume R ω * (f (scaledClusterVolume R ω)/scaledClusterVolume R ω)
  by_cases h : scaledClusterVolume R ω = 0
  · rw [h,h0,zero_mul]
  · field_simp [h]

#print axioms integral_cutoffWeightedFiniteMeasure_pow
#print axioms integral_cutoffVolumeMeasure_eq_div_weight

end KiwiLean.R404.Triangular

