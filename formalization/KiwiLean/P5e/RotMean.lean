import KiwiLean.P5e.PlanarRotation
import Mathlib.Analysis.Complex.MeanValue

/-! Rotational disintegration for a bounded planar Gaussian test.
The rotation is averaged before converting to the complex unit circle. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory Real
noncomputable section

def turn (θ : ℝ) : Plane →L[ℝ] Plane := ContinuousLinearMap.rotation (-θ)

theorem turn_meas : Measurable (fun z : ℝ × Plane ↦ turn z.1 z.2) := by
  simp only [turn,ContinuousLinearMap.rotation_apply]
  fun_prop

theorem turn_law (h θ : ℝ) : (planar h).map (turn θ) = planar h := by
  have hz : (∫ x, id x ∂gaussianReal 0 h.toNNReal) = 0 := integral_id_gaussianReal
  exact IsGaussian.map_rotation_eq_self hz (-θ)

theorem rotational_mean {f : Plane → ℂ} {M : ℝ} {a : ℂ}
    (h : ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hc : ∀ x, (2 * π)⁻¹ • (∫ θ in (0:ℝ)..2*π, f (turn θ x)) = a) :
    (∫ x, f x ∂planar h) = a := by
  let ν := volume.restrict (Set.Ioc (0:ℝ) (2*π))
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  let G := fun (θ : ℝ) (x : Plane) ↦ f (turn θ x)
  have hi : Integrable (Function.uncurry G) (ν.prod (planar h)) :=
    Integrable.of_bound (hf.comp turn_meas).aestronglyMeasurable M
      (ae_of_all _ fun z ↦ hb _)
  have ht (θ : ℝ) : (∫ x, G θ x ∂planar h) = ∫ x, f x ∂planar h := by
    unfold G
    rw [← integral_map (turn θ).continuous.measurable.aemeasurable hf.aestronglyMeasurable,
      turn_law]
  have hr (x : Plane) : (2 * π)⁻¹ • (∫ θ, G θ x ∂ν) = a := by
    simpa only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)] using hc x
  have hv : ν.real Set.univ = 2*π := by
    simp [ν,measureReal_def,Real.volume_Ioc,pi_pos.le]
  calc
    _ = (2 * π)⁻¹ • (∫ θ, (∫ x, G θ x ∂planar h) ∂ν) := by
      simp only [ht,integral_const,hv]
      rw [inv_smul_smul₀ (by positivity : (2:ℝ)*π ≠ 0)]
    _ = (∫ x, (2 * π)⁻¹ • (∫ θ, G θ x ∂ν) ∂planar h) := by
      rw [integral_integral_swap hi,integral_smul]
    _ = a := by simp only [hr,integral_const,probReal_univ,one_smul]

def point (x : Plane) : ℂ := ⟨x.1,x.2⟩

theorem point_turn (x : Plane) (θ : ℝ) :
    point (turn θ x) = point x * circleMap 0 1 θ := by
  apply Complex.ext <;> simp [point,turn,ContinuousLinearMap.rotation_apply,circleMap,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] <;> ring

#print axioms rotational_mean
end
end KiwiLean.P5e.Wedge