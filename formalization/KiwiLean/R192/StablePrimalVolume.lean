import KiwiLean.R192.HomogeneousVolumeIntegral
import KiwiLean.R192.StableGaussianMixture

/-! # R192 equation (7): the primal volume of the stable-direction gauge -/

namespace KiwiLean.R192.StablePrimalVolume

open Matrix MeasureTheory Module
open KiwiLean.R192.StableMatrixPositive KiwiLean.R192.StableMatrixLaplace
  KiwiLean.R192.MarkedStableLaplace KiwiLean.R192.GaussianLaplaceMixture
  KiwiLean.R192.StableGaussianMixture KiwiLean.R192.HomogeneousVolumeIntegral
open scoped ENNReal BigOperators
noncomputable section
variable {n : ℕ}

def directionGauge (ν : Measure (UnitDirections (Fin n))) (p : ℝ) (x : Euclidean n) : ℝ :=
  ∫ u, |WithLp.ofLp x ⬝ᵥ u.val| ^ p ∂ν

theorem measurable_directionGauge (ν : Measure (UnitDirections (Fin n))) [IsFiniteMeasure ν]
    (p : ℝ) : Measurable (directionGauge ν p) := by
  let K (w : Euclidean n × UnitDirections (Fin n)) := |WithLp.ofLp w.1 ⬝ᵥ w.2.val| ^ p
  have hm : Measurable K := by
    dsimp only [K]
    apply Measurable.pow_const
    apply continuous_abs.measurable.comp
    change Measurable (fun w : Euclidean n × UnitDirections (Fin n) =>
      ∑ i, (WithLp.ofLp w.1) i * w.2.val i)
    apply Finset.measurable_sum
    intro i _
    have hu : Measurable (fun u : UnitDirections (Fin n) => u.val i) :=
      ((continuous_apply i).comp continuous_subtype_val).measurable
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp measurable_fst).mul
      (hu.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem directionGauge_nonneg (ν : Measure (UnitDirections (Fin n))) (p : ℝ) (x : Euclidean n) :
    0 ≤ directionGauge ν p x :=
  integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem directionGauge_smul (ν : Measure (UnitDirections (Fin n))) (p c : ℝ)
    (hc : 0 < c) (x : Euclidean n) :
    directionGauge ν p (c • x) = c ^ p * directionGauge ν p x := by
  unfold directionGauge
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  change |(c • WithLp.ofLp x) ⬝ᵥ u.val| ^ p = _
  rw [smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _)]

theorem stable_primal_volume [Nonempty (Fin n)] (ν : Measure (UnitDirections (Fin n)))
    [IsFiniteMeasure ν] {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / (2 * α))) *
      volume {x : Euclidean n | directionGauge ν (2 * α) x < 1} =
    ∫⁻ η, ENNReal.ofReal
      (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (matrixSum Subtype.val η).det) ∂markedCloud ν α := by
  have hp : 0 < 2 * α := by positivity
  have h := lintegral_exp_neg_homogeneous hp (directionGauge ν (2 * α))
    (measurable_directionGauge ν (2 * α)) (directionGauge_nonneg ν (2 * α))
    (fun c x hc => directionGauge_smul ν (2 * α) c hc x)
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  rw [← h]
  exact sphere_gaussian_mixture ν hα hα₁ span

end
end KiwiLean.R192.StablePrimalVolume
