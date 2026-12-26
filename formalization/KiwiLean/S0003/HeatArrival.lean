import KiwiLean.S0003.HeatMoment

/-! Gaussian upper bound at distance at least the square root of
the target radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

lemma far_envelope {A b t r x : ℝ} (an : 0 ≤ A) (bn : 0 ≤ b) (tp : 0 < t)
    (rp : 0 < r) (far : √r / 2 ≤ x) (β : ℕ) :
    heatEnvelope (β+2) A b t x ≤ A * gaussian ((β:ℝ)/2) (b/4*r) t := by
  have B : exp (-b*(x/√t)^2) ≤ exp (-(b/4*r)/t) := by
    apply exp_monotone
    rw [div_pow,sq_sqrt tp.le,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ tp.le
    have H := pow_le_pow_left₀ (by positivity) far 2
    rw [div_pow,sq_sqrt rp.le] at H
    linarith [mul_le_mul_of_nonneg_left H bn]
  have E : (√t)^(β+2) = t^((β:ℝ)/2+1) := by
    rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul tp.le]
    push_cast
    ring_nf
  unfold heatEnvelope gaussian
  rw [E,rpow_neg tp.le,← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left B (by positivity)

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {ν : Measure M} [IsFiniteMeasure ν] {β : ℕ} {A B b t r : ℝ}

theorem heat_arrival (an : 0 ≤ A) (bn : 0 ≤ b) (tp : 0 < t)
    (rp : 0 < r) (small : r ≤ 1/36) (x z : M) (far : √r ≤ dist x z)
    (volumeBound : ∀ s : ℝ, 0 < s → ν.real (Metric.ball z s) ≤ B*s^(β+2))
    {k : M → ℝ} (upper : ∀ y, k y ≤ heatEnvelope (β+2) A b t (dist y x)) :
    ∫ y in Metric.ball z (3*r), k y ∂ν ≤
      (A*B*3^(β+2))*r^(β+2) * gaussian ((β:ℝ)/2) (b/4*r) t := by
  let G := gaussian ((β:ℝ)/2) (b/4*r) t
  have Gp : 0 ≤ G := mul_nonneg (rpow_nonneg tp.le _) (exp_pos _).le
  have s : 3*r ≤ √r / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact le_sqrt_of_sq_le (by nlinarith)
  have U (y : M) (e : y ∈ Metric.ball z (3*r)) : k y ≤ A*G := by
    refine (upper y).trans (far_envelope an bn tp rp ?_ β)
    rw [dist_comm y x]
    linarith [dist_triangle x y z,Metric.mem_ball.mp e]
  have V := volumeBound (3*r) (by positivity)
  have T : (∫ y in Metric.ball z (3*r), k y ∂ν) ≤ ν.real (Metric.ball z (3*r)) * (A*G) := by
    by_cases I : IntegrableOn k (Metric.ball z (3*r)) ν
    · simpa only [setIntegral_const,smul_eq_mul] using
        setIntegral_mono_on I (integrable_const _) Metric.isOpen_ball.measurableSet U
    rw [integral_undef I]
    exact mul_nonneg measureReal_nonneg (mul_nonneg an Gp)
  refine T.trans ((mul_le_mul_of_nonneg_right V (mul_nonneg an Gp)).trans (le_of_eq ?_))
  rw [mul_pow]
  unfold G
  ring

end Rayleigh
end KiwiLean.S0003
