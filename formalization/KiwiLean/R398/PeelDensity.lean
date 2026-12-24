import KiwiLean.R398.PeelPoisson

/-!
# The boundary measure of the logarithmic transition

Use a real angular coordinate in (-π,π]. The Herglotz measure is
the real part of the continuous logarithm times normalized Lebesgue
measure in this coordinate. Its total mass and support are proved
rather than specified.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

def ray := circleMap 0 1

@[fun_prop] theorem ray_cont : Continuous ray := by unfold ray;fun_prop

theorem ray_unit (t : ℝ) : ‖ray t‖ = 1 := by rw [ray,norm_circleMap_zero,abs_one]

theorem circle_lift (f : ℂ → ℂ) :
    circleAverage f 0 1 = (2*π)⁻¹ • ∫ t in Ioc (-π) π, f (ray t) := by
  rw [circleAverage_eq_integral_add (-π)]
  change (2*π)⁻¹ • (∫ t in (0:ℝ)..2*π, f (ray (t + -π))) = _
  rw [intervalIntegral.integral_comp_add_right (fun t => f (ray t)),zero_add,
    show 2*π + -π = π by ring,intervalIntegral.integral_of_le (by linarith [pi_pos])]

structure PositiveLog (δ : ℝ) where
  H : ℂ → ℂ
  regular : DiffContOnCl ℂ H (ball 0 1)
  center : H 0 = δ
  nonnegative : ∀ t, 0 ≤ (H (ray t)).re

namespace PositiveLog

variable {δ : ℝ} (L : PositiveLog δ)

def weight (t : ℝ) := (2*π)⁻¹ * (L.H (ray t)).re

def measure := (volume.restrict (Ioc (-π) π)).withDensity fun t => ENNReal.ofReal (L.weight t)

theorem weight_cont : Continuous L.weight := by
  have hc : Continuous (L.H ∘ ray) :=
    (circle_cont L.regular).comp_continuous ray_cont (circleMap_mem_sphere _ zero_le_one)
  exact continuous_const.mul (Complex.continuous_re.comp hc)

theorem weight_nonneg (t : ℝ) : 0 ≤ L.weight t :=
  mul_nonneg (by positivity) (L.nonnegative t)

instance finite : IsFiniteMeasure L.measure := by
  have hi : Integrable L.weight (volume.restrict (Ioc (-π) π)) := L.weight_cont.integrableOn_Ioc
  exact isFiniteMeasure_withDensity hi.lintegral_lt_top.ne

theorem formula (w : ℂ) :
    (∫ t, herglotzRieszKernel 0 w (ray t) ∂L.measure) = poissonLift L.H w := by
  rw [measure,integral_withDensity_eq_integral_toReal_smul L.weight_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),poissonLift,circle_lift,← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (L.weight_nonneg t),weight,mul_smul,Complex.real_smul,smul_eq_mul,
    Complex.real_smul,Complex.real_smul]
  ring

theorem representation {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    (∫ t, herglotzRieszKernel 0 w (ray t) ∂L.measure) = L.H w := by
  rw [L.formula,poissonLift_eq L.regular (by rw [L.center,Complex.ofReal_im]) hw]

theorem mass : L.measure.real univ = δ := by
  have eq := L.representation (mem_ball_self zero_lt_one)
  have one (t : ℝ) : herglotzRieszKernel 0 0 (ray t) = 1 := by
    have ne := norm_ne_zero_iff.mp ((ray_unit t).trans_ne one_ne_zero)
    simp [herglotzRieszKernel,ne]
  simp_rw [one] at eq
  rw [integral_const,Complex.real_smul,mul_one,L.center] at eq
  exact Complex.ofReal_injective eq

theorem supported {u : ℝ}
    (outside : ∀ t ∈ Ioc (-π) π, u < |t| → (L.H (ray t)).re = 0) :
    ∀ᵐ t ∂L.measure, |t| ≤ u := by
  rw [measure,ae_withDensity_iff L.weight_cont.measurable.ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro nz
  exact le_of_not_gt fun h => nz (by simp [weight,outside t ht h])

end PositiveLog
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
