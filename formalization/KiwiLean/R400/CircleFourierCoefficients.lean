import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R400: Cauchy formulas for the positive angle coefficients

An inward holomorphic factor contributes its Taylor coefficient times the
circle radius to the matching power. An exterior normalized root factor,
viewed in the inverse circle variable, contributes no positive mode.
The latter follows by reflecting the parameter and using Cauchy–Goursat,
so no logarithm-series interchange is needed.
-/

open Filter Set Complex Metric
open scoped Topology

namespace KiwiLean.R400

/-- The source normalization for positive angle Fourier modes. -/
noncomputable def angleCoefficient (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  (∫ θ : ℝ in 0..2 * Real.pi, f θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * I)) /
    (2 * (Real.pi : ℂ))

private theorem angle_negative_power (n : ℕ) (θ : ℝ) :
    Complex.exp (-(n : ℂ) * (θ : ℂ) * I) =
      ((Complex.exp ((θ : ℂ) * I)) ^ n)⁻¹ := by
  rw [show -(n : ℂ) * (θ : ℂ) * I = - ((n : ℂ) * ((θ : ℂ) * I)) by ring,
    Complex.exp_neg, Complex.exp_nat_mul]

private theorem angle_positive_power (n : ℕ) (θ : ℝ) :
    Complex.exp ((n : ℂ) * (θ : ℂ) * I) = (Complex.exp ((θ : ℂ) * I)) ^ n := by
  rw [mul_assoc, Complex.exp_nat_mul]

/-- Cauchy's formula with all circle-radius and factorial factors. -/
theorem angleCoefficient_holomorphic_circle {g : ℂ → ℂ} {R : ℝ} (positive : 0 < R)
    (analytic : AnalyticOnNhd ℂ g (closedBall 0 R)) (n : ℕ) :
    angleCoefficient (fun θ => g (circleMap 0 R θ)) n =
      (R : ℂ) ^ n * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
  have radiusNonzero : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr positive.ne'
  have turnNonzero : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have factorialNonzero : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  let A : ℂ := ∫ θ : ℝ in 0..2 * Real.pi,
    g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * I)
  have converts :
      (∮ z in C((0 : ℂ), R), (1 / z ^ (n + 1)) • g z) = (I / (R : ℂ) ^ n) * A := by
    unfold circleIntegral A
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [deriv_circleMap, angle_negative_power, circleMap_zero, smul_eq_mul]
    have E : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    rw [pow_succ, mul_pow]
    field_simp [radiusNonzero, E]
  have cauchy := analytic.differentiableOn.circleIntegral_one_div_sub_center_pow_smul
    positive n
  have integralRelation :
      (I / (R : ℂ) ^ n) * A = (2 * (Real.pi : ℂ) * I / (n.factorial : ℂ)) *
        iteratedDeriv n g 0 := by
    rw [← converts]
    simpa only [sub_zero, smul_eq_mul] using cauchy
  change A / (2 * (Real.pi : ℂ)) = _
  calc
    _ = ((R : ℂ) ^ n / (2 * (Real.pi : ℂ) * I)) * ((I / (R : ℂ) ^ n) * A) := by
      field_simp [radiusNonzero, turnNonzero, I_ne_zero]
    _ = _ := by
      rw [integralRelation]
      field_simp [turnNonzero, I_ne_zero, factorialNonzero]

private theorem exp_reflect_full_turn (θ : ℝ) :
    Complex.exp (-((2 * Real.pi - θ : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
  rw [show -((2 * Real.pi - θ : ℝ) : ℂ) * I =
    -(2 * (Real.pi : ℂ) * I) + (θ : ℂ) * I by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]

private theorem exp_reflect_full_turn_weight (n : ℕ) (θ : ℝ) :
    Complex.exp (-(n : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) * I) =
      Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
  rw [show -(n : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) * I =
    -((n : ℂ) * (2 * (Real.pi : ℂ) * I)) + (n : ℂ) * (θ : ℂ) * I by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, one_mul]

/-- Reversing the unit circle interchanges positive and negative modes.
For a holomorphic disk function the relevant integral then becomes the
Cauchy–Goursat integral of g(z) z^(n−1), hence zero for n≥1. -/
theorem angleCoefficient_reversed_holomorphic_circle_eq_zero {g : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ g (closedBall 0 1)) {n : ℕ} (positive : 0 < n) :
    angleCoefficient (fun θ => g (Complex.exp (-(θ : ℂ) * I))) n = 0 := by
  let backward (θ : ℝ) :=
    g (Complex.exp (-(θ : ℂ) * I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * I)
  let forward (θ : ℝ) :=
    g (Complex.exp ((θ : ℂ) * I)) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  have reflected :
      (∫ θ : ℝ in 0..2 * Real.pi, backward θ) = ∫ θ : ℝ in 0..2 * Real.pi, forward θ := by
    calc
      _ = ∫ θ : ℝ in 0..2 * Real.pi, backward (2 * Real.pi - θ) := by
        symm
        simpa only [sub_self, sub_zero] using
          (intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
            (f := backward) (2 * Real.pi))
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro θ _
        simp only [backward, forward, exp_reflect_full_turn, exp_reflect_full_turn_weight]
  have productAnalytic : AnalyticOnNhd ℂ (fun z => g z * z ^ (n - 1)) (closedBall 0 1) :=
    fun z zIn => (analytic z zIn).mul (analyticAt_id.pow (n - 1))
  have cauchy : (∮ z in C((0 : ℂ), (1 : ℝ)), g z * z ^ (n - 1)) = 0 :=
    (productAnalytic.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
      |>.circleIntegral_eq_zero zero_le_one
  have converts :
      (∮ z in C((0 : ℂ), (1 : ℝ)), g z * z ^ (n - 1)) =
        I * (∫ θ : ℝ in 0..2 * Real.pi, forward θ) := by
    unfold circleIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [deriv_circleMap, circleMap_zero, ofReal_one, one_mul, smul_eq_mul, forward,
      angle_positive_power]
    let e := Complex.exp ((θ : ℂ) * I)
    change (e * I) * (g e * e ^ (n - 1)) = I * (g e * e ^ n)
    rw [show e ^ n = e ^ (n - 1) * e by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt positive)]]
    ring
  rw [converts] at cauchy
  change (∫ θ : ℝ in 0..2 * Real.pi, backward θ) / (2 * (Real.pi : ℂ)) = 0
  rw [reflected, (mul_eq_zero.mp cauchy).resolve_left I_ne_zero, zero_div]

/-- A constant contributes no positive Fourier modes. -/
theorem angleCoefficient_const_eq_zero (value : ℂ) {n : ℕ} (positive : 0 < n) :
    angleCoefficient (fun _ => value) n = 0 :=
  angleCoefficient_reversed_holomorphic_circle_eq_zero
    (g := fun _ => value) (fun _ _ => analyticAt_const) positive

/-- The log of an inside root's normalized factor is a holomorphic
function of the inverse circle variable. -/
theorem normalizedRootLog_analytic_on_unit_disk {R : ℝ} (positive : 0 < R) {a : ℂ}
    (inside : ‖a‖ < R) :
    AnalyticOnNhd ℂ (fun z : ℂ => Complex.log (1 - (a / (R : ℂ)) * z)) (closedBall 0 1) := by
  have scaleSmall : ‖a / (R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos positive]
    exact (div_lt_one positive).2 inside
  intro z zIn
  have zNorm : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using zIn
  have small : ‖(a / (R : ℂ)) * z‖ < 1 := by
    calc
      _ = ‖a / (R : ℂ)‖ * ‖z‖ := norm_mul _ _
      _ ≤ ‖a / (R : ℂ)‖ := mul_le_of_le_one_right (norm_nonneg _) zNorm
      _ < 1 := scaleSmall
  let q (z : ℂ) := 1 - (a / (R : ℂ)) * z
  have inSlit : q z ∈ Complex.slitPlane := by
    have reBound := (abs_le.1 (Complex.abs_re_le_norm ((a / (R : ℂ)) * z))).2
    apply Complex.mem_slitPlane_iff.2
    left
    simp only [q, Complex.sub_re, Complex.one_re]
    linarith
  have analyticInner : AnalyticAt ℂ q z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact (analyticAt_clog inSlit).comp analyticInner

/-- Every normalized root and pole factor contributes no positive mode
in the principal logarithm on the central circle. -/
theorem angleCoefficient_normalizedRootLog_eq_zero {R : ℝ} (positive : 0 < R) {a : ℂ}
    (inside : ‖a‖ < R) {n : ℕ} (positiveMode : 0 < n) :
    angleCoefficient (fun θ => Complex.log (1 - a / circleMap 0 R θ)) n = 0 := by
  have factorEq (θ : ℝ) :
      1 - a / circleMap 0 R θ = 1 - (a / (R : ℂ)) * Complex.exp (-(θ : ℂ) * I) := by
    rw [circleMap_zero, show -(θ : ℂ) * I = -((θ : ℂ) * I) by ring, Complex.exp_neg]
    simp [div_eq_mul_inv, mul_assoc, mul_comm]
  simpa only [← factorEq] using angleCoefficient_reversed_holomorphic_circle_eq_zero
    (normalizedRootLog_analytic_on_unit_disk positive inside) positiveMode

end KiwiLean.R400
