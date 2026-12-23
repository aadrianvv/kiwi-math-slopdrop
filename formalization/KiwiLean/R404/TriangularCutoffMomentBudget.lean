import KiwiLean.R404.TriangularCutoffWeightedMeasures
import KiwiLean.R404.WeightedMomentExponential

/-! The exact truncated volume measures satisfy the factorial moment
budget required for the weak limit, including actual integrability of
all powers (rather than a bound on totalized Bochner integrals). -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

def cutoffMomentConstant (K A : ℝ) : ℝ :=
  latticeVolumeMomentConstant A*(euclideanCutoffBoxScale K)^volumeExponent

theorem cutoffMomentConstant_pos (K A : ℝ) : 0 < cutoffMomentConstant K A := by
  have hK : 0 < euclideanCutoffBoxScale K := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have := latticeVolumeMomentConstant_pos A
  unfold cutoffMomentConstant
  positivity

theorem ae_cutoffWeightedFiniteMeasure_le (p : Set.Icc (0:ℝ) 1) {R : ℝ}
    (hR : 0 < R) (K : ℝ) :
    ∀ᵐ v ∂(cutoffWeightedFiniteMeasure p R K : Measure ℝ),
      v ≤ ((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent := by
  let L := euclideanCutoffBoxScale K*R
  let D := ((latticeBox L).ncard:ℝ)/R^volumeExponent
  rw [cutoffWeightedFiniteMeasure_toMeasure p hR K,cutoffWeightedVolumeMeasure]
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le (ENNReal.ofReal (R^armExponent)))
  apply (ae_map_iff (measurable_scaledClusterVolume R).aemeasurable (p := fun v : ℝ => v ≤ D)
    measurableSet_Iic).mpr
  apply (ae_withDensity_iff (measurable_scaledClusterVolume R).ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem (μ := siteLaw p) (measurableSet_euclideanNoArm R K)] with ω hω _
  unfold scaledClusterVolume
  change ((originCluster ω).ncard:ℝ)/R^volumeExponent ≤ D
  rw [originVolume_eq_truncated_on_euclideanNoArm hR.le hω]
  exact div_le_div_of_nonneg_right (truncatedVolume_le_boxCount _ _) (by positivity)

theorem integrable_cutoffWeightedFiniteMeasure_pow (p : Set.Icc (0:ℝ) 1) {R : ℝ}
    (hR : 0 < R) (K : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (cutoffWeightedFiniteMeasure p R K : Measure ℝ) := by
  let D := ((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent
  apply (integrable_const (D^n)).mono' (by fun_prop)
  filter_upwards [ae_cutoffWeightedFiniteMeasure_nonneg p R K,
    ae_cutoffWeightedFiniteMeasure_le p hR K] with v hv hD
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hv _)]
  exact pow_le_pow_left₀ hv hD n

theorem factorialMomentBudget_cutoffWeightedFiniteMeasure (p : Set.Icc (0:ℝ) 1) {R K A : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hArm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent)) :
    FactorialMomentBudget (cutoffWeightedFiniteMeasure p R K : Measure ℝ) (cutoffMomentConstant K A) := by
  have hRp : 0 < R := by linarith only [hR]
  refine ⟨ae_cutoffWeightedFiniteMeasure_nonneg p R K,
    integrable_cutoffWeightedFiniteMeasure_pow p hRp K,?_⟩
  intro n
  rw [integral_cutoffWeightedFiniteMeasure_pow p hRp K]
  exact euclideanCutoffMoment_le_eq7 p hR (Nat.succ_pos n) hA hArm

#print axioms factorialMomentBudget_cutoffWeightedFiniteMeasure

end KiwiLean.R404.Triangular

