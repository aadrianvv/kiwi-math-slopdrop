import KiwiLean.R404.WeightedMomentWeakLimit
import KiwiLean.R404.TriangularCutoffMomentBudget

/-! R404 §4 with the Euclidean cutoff in place: (5) and (7) imply
weak convergence after weighting by scaled volume, and vague
convergence for the literal unweighted volume laws on (0,∞). -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

theorem nearCritical_cutoffWeighted_weak {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {K A : ℝ} (hA : 0 ≤ A)
    (hArm : ∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
        (siteLaw ((P j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent))
    (hJoint : ∀ (m : ℕ), 0 < m → ∀ y : Fin m → ℝ×ℝ,
      spatialInterior K y → SpatialEq6Inputs P K y) :
    ∃ ν : FiniteMeasure ℝ, FactorialMomentBudget (ν:Measure ℝ) (cutoffMomentConstant K A) ∧
      ∀ j, Tendsto (fun R : ℝ => cutoffWeightedFiniteMeasure ((P j).p R) R K) atTop (𝓝 ν) := by
  apply weak_tendsto_of_common_factorial_moments atTop _ (cutoffMomentConstant_pos K A)
  · intro j
    filter_upwards [eventually_ge_atTop (1:ℝ),hArm j] with R hR h
    exact factorialMomentBudget_cutoffWeightedFiniteMeasure ((P j).p R) hR hA h
  · intro n
    obtain ⟨L,hL⟩ := nearCritical_spatialMoment_eq5 P hA (Nat.succ_pos n) hArm (hJoint _ (Nat.succ_pos n))
    refine ⟨L,fun j => (hL j).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact (integral_cutoffWeightedFiniteMeasure_pow ((P j).p R) hR K n).symm

def removeVolumeWeight (ν : FiniteMeasure ℝ) : Measure ℝ :=
  (ν : Measure ℝ).withDensity (fun x => ENNReal.ofReal (1/x))

private def divideAwayFromZero (f : BoundedContinuousFunction ℝ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => f x / max δ x, f.continuous.div (by fun_prop)
      (fun x => (hδ.trans_le (le_max_left _ _)).ne')⟩ (2*‖f‖/δ) fun x y => by
    have H (z : ℝ) : |f z / max δ z| ≤ ‖f‖/δ := by
      have h := hδ.trans_le (le_max_left δ z)
      have hh := f.norm_coe_le_norm z
      rw [Real.norm_eq_abs] at hh
      rw [abs_div,abs_of_nonneg h.le]
      exact (div_le_div_of_nonneg_right hh h.le).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hδ (le_max_left _ _))
    change dist (f x / max δ x) (f y / max δ y) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (H x) (H y)).trans_eq (by ring))

private theorem divideAwayFromZero_apply (f : BoundedContinuousFunction ℝ ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ x ≤ δ, f x = 0) (x : ℝ) :
    divideAwayFromZero f hδ x = f x/x := by
  change f x/max δ x = _
  by_cases hx : x ≤ δ
  · rw [hf x hx,zero_div,zero_div]
  · rw [max_eq_right (lt_of_not_ge hx).le]

theorem integral_removeVolumeWeight (ν : FiniteMeasure ℝ) (f : BoundedContinuousFunction ℝ ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ x ≤ δ, f x = 0) :
    (∫ x, f x ∂removeVolumeWeight ν) = ∫ x, divideAwayFromZero f hδ x ∂(ν:Measure ℝ) := by
  rw [removeVolumeWeight,integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  rw [divideAwayFromZero_apply f hδ hf x]
  change (ENNReal.ofReal (1/x)).toReal • f x = f x/x
  by_cases hx : x ≤ δ
  · rw [hf x hx,smul_zero,zero_div]
  · have hxp : 0 < x := hδ.trans (lt_of_not_ge hx)
    rw [ENNReal.toReal_ofReal (by positivity : 0≤1/x),smul_eq_mul]
    ring

theorem nearCritical_cutoffVolume_vague {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {K A : ℝ} (hA : 0 ≤ A)
    (hArm : ∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
        (siteLaw ((P j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent))
    (hJoint : ∀ (m : ℕ), 0 < m → ∀ y : Fin m → ℝ×ℝ,
      spatialInterior K y → SpatialEq6Inputs P K y) :
    ∃ ν : FiniteMeasure ℝ, FactorialMomentBudget (ν:Measure ℝ) (cutoffMomentConstant K A) ∧
      ∀ j (f : BoundedContinuousFunction ℝ ℝ) (δ : ℝ), 0 < δ → (∀ x ≤ δ, f x = 0) →
        Tendsto (fun R : ℝ => ∫ x, f x ∂cutoffVolumeMeasure ((P j).p R) R K)
          atTop (𝓝 (∫ x, f x ∂removeVolumeWeight ν)) := by
  obtain ⟨ν,hν,hWeak⟩ := nearCritical_cutoffWeighted_weak P hA hArm hJoint
  refine ⟨ν,hν,?_⟩
  intro j f δ hδ hf
  rw [integral_removeVolumeWeight ν f hδ hf]
  have H := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hWeak j) (divideAwayFromZero f hδ)
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [cutoffWeightedFiniteMeasure_toMeasure ((P j).p R) hR K,
    integral_cutoffVolumeMeasure_eq_div_weight ((P j).p R) hR.le K f f.continuous.measurable
      (hf 0 hδ.le)]
  exact integral_congr_ae (Eventually.of_forall (divideAwayFromZero_apply f hδ hf))

#print axioms nearCritical_cutoffWeighted_weak
#print axioms nearCritical_cutoffVolume_vague

end KiwiLean.R404.Triangular

