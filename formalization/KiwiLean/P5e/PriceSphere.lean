import KiwiLean.P5e.PriceIdentity
import KiwiLean.P5e.PriceSphereMean
import KiwiLean.P5e.RestartDStandard

/-! Classical local mean on spheres → clipped Gaussian mean at every
deterministic mesh scale for the canonical standard Brownian motion. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory ProbabilityTheory Set Metric KiwiLean.P5d RestartD
open scoped NNReal ENNReal Topology Classical
noncomputable section

variable {d : ℕ}

theorem standard_step (d N : ℕ) :
    stepMeasure (toEuclidean d) (standard d) N =
      (stdGaussian (Space d)).map (fun z ↦ Real.sqrt ((N:ℝ)⁻¹) • z) := by
  have he := endpoint_euclidean (1 : Matrix (Fin d) (Fin d) ℝ)
  rw [multivariateGaussian_zero_one] at he
  have ha : Measurable (fun z : Space d ↦ Real.sqrt ((N:ℝ)⁻¹) • z) := by fun_prop
  have hm : Measurable (fun w : Piece d ↦ toEuclidean d (w 1)) :=
    (toEuclidean d).continuous.measurable.comp (continuous_eval_const _).measurable
  rw [← he,Measure.map_map ha hm]
  rfl

variable {K : Set (Space d)} {f : Space d → ℝ}

theorem SphereMean.local [Nonempty (Fin d)] (h : SphereMean K f)
    (hf : Continuous f) : LocalPrice (toEuclidean d) (standard d) K f := by
  intro z δ _ hδ N hN
  let a := Real.sqrt ((N:ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have hm : Measurable (gain f δ z) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      ((hf.measurable.comp (measurable_const.add measurable_id)).sub measurable_const)
      measurable_const
  have hm' : Measurable (fun y : Space d ↦ a • y) := by fun_prop
  rw [standard_step,integral_map hm'.aemeasurable hm.aestronglyMeasurable]
  refine gaussian_sphere (Fin d) (hm.comp hm') ?_
  intro r hr
  have he (u : sphere (0 : Space d) 1) : ‖(a*r) • u.val‖ = a*r := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mem_sphere_zero_iff_norm.mp u.property,mul_one]
  change (∫ u : sphere (0 : Space d) 1, gain f δ z (a • r • u.val)
    ∂(volume : Measure (Space d)).toSphere) = 0
  by_cases hh : a*r ≤ δ
  · simp only [smul_smul,gain,he,ite_eq_left hh]
    exact h z _ (by positivity) ((closedBall_subset_closedBall hh).trans hδ)
  simp only [smul_smul,gain,he,ite_eq_right hh,integral_zero]

#print axioms SphereMean.local
end
end KiwiLean.P5e.Cone.Mesh
