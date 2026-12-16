import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R400 §4: turn a Taylor coefficient tail into a uniform disk bound

Use the actual Cauchy power series of L, identify its coefficients with
iterated derivatives, and remove the first two terms. The norm of the
remaining series on the unit disk is bounded by the supplied absolute
coefficient sum. In the first Goldberg case the constant test from the
proof already gives the required strict error < 1/2.
-/

open Complex Metric Polynomial
open scoped Topology

namespace KiwiLean.R400

/-- The ordinary Taylor coefficient at the center, not a formal input
sequence. -/
noncomputable def goldbergTaylorCoeff (L : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n L 0 / (n.factorial : ℂ)

@[simp] theorem goldbergTaylorCoeff_zero (L : ℂ → ℂ) :
    goldbergTaylorCoeff L 0 = L 0 := by simp [goldbergTaylorCoeff]

@[simp] theorem goldbergTaylorCoeff_one (L : ℂ → ℂ) :
    goldbergTaylorCoeff L 1 = deriv L 0 := by
  simp [goldbergTaylorCoeff, iteratedDeriv_one]

/-- The actual Taylor series on a complex disk, with no separate
assumption of absolute convergence of the function-value series. -/
theorem hasSum_goldbergTaylor {L : ℂ → ℂ} {R : ℝ} (positive : 0 < R)
    (analytic : AnalyticOnNhd ℂ L (closedBall 0 R)) {z : ℂ} (zInside : ‖z‖ < R) :
    HasSum (fun n : ℕ => goldbergTaylorCoeff L n * z ^ n) (L z) := by
  let r : NNReal := ⟨R, positive.le⟩
  have expansion := analytic.differentiableOn.hasFPowerSeriesOnBall
    (R := r) (show 0 < r from positive)
  have coefficient (n : ℕ) : (cauchyPowerSeries L 0 (r : ℝ)).coeff n =
      goldbergTaylorCoeff L n := by
    have multiplied := expansion.factorial_smul (1 : ℂ) n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul]
      at multiplied
    unfold goldbergTaylorCoeff
    apply (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).2
    change (cauchyPowerSeries L 0 (r : ℝ) n (fun _ => (1 : ℂ))) *
      (n.factorial : ℂ) = iteratedDeriv n L 0
    rw [mul_comm, ← smul_eq_mul, Nat.cast_smul_eq_nsmul]
    exact multiplied
  have inBall : z ∈ Metric.eball 0 (r : ENNReal) := by
    rw [mem_eball_zero_iff, enorm_lt_coe]
    exact NNReal.coe_lt_coe.mp (by simpa only [coe_nnnorm] using
      (show ‖z‖ < (r : ℝ) from zInside))
  have sumAt := expansion.hasSum inBall
  simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, coefficient,
    smul_eq_mul, mul_comm] using sumAt

/-- On the closed unit disk, the Taylor coefficients of index at least
two bound the true remainder after the linear part. -/
theorem goldbergTaylor_linear_remainder_norm_le {L : ℂ → ℂ} {R B : ℝ} (radius : 1 < R)
    (analytic : AnalyticOnNhd ℂ L (closedBall 0 R))
    (tail : HasSum (fun n : ℕ => ‖goldbergTaylorCoeff L (n + 2)‖) B)
    {z : ℂ} (unitDisk : ‖z‖ ≤ 1) :
    ‖L z - L 0 - deriv L 0 * z‖ ≤ B := by
  have full := hasSum_goldbergTaylor (lt_trans zero_lt_one radius) analytic (unitDisk.trans_lt radius)
  have linearTail :
      HasSum (fun n : ℕ => goldbergTaylorCoeff L (n + 2) * z ^ (n + 2))
        (L z - L 0 - deriv L 0 * z) := by
    convert (hasSum_nat_add_iff' 2).2 full using 1
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [sub_sub]
  apply linearTail.norm_le_of_bounded tail
  intro n
  rw [norm_mul, Complex.norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) unitDisk)

/-- The source's first-case test is exp(L(0)). The linear and tail
budgets give |L−L(0)| < .235, and the actual complex exponential bound
2|L−L(0)| is already strictly below 1/2. -/
theorem goldberg_constant_test_error_lt_half {L : ℂ → ℂ} {R B : ℝ} (radius : 1 < R)
    (analytic : AnalyticOnNhd ℂ L (closedBall 0 R))
    (low : ‖goldbergTaylorCoeff L 1‖ < 21 / 100)
    (tail : HasSum (fun n : ℕ => ‖goldbergTaylorCoeff L (n + 2)‖) B) (tailSmall : B < 1 / 40)
    {z : ℂ} (unitDisk : ‖z‖ ≤ 1) :
    ‖(C (Complex.exp (L 0))).eval z * Complex.exp (-L z) - 1‖ < 1 / 2 := by
  have remainder := goldbergTaylor_linear_remainder_norm_le radius analytic tail unitDisk
  have lowAt : ‖deriv L 0 * z‖ ≤ ‖deriv L 0‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) unitDisk
  have difference :
      ‖L 0 + -L z‖ ≤ B + ‖deriv L 0‖ := by
    calc
      _ = ‖L z - L 0‖ := by rw [← norm_neg]; congr 1; ring
      _ = ‖(L z - L 0 - deriv L 0 * z) + deriv L 0 * z‖ := by congr 1; ring
      _ ≤ ‖L z - L 0 - deriv L 0 * z‖ + ‖deriv L 0 * z‖ := norm_add_le _ _
      _ ≤ _ := add_le_add remainder lowAt
  rw [Polynomial.eval_C, ← Complex.exp_add]
  have firstSmall : ‖deriv L 0‖ < 21 / 100 := by simpa using low
  have small : ‖L 0 + -L z‖ < 47 / 200 := by linarith
  exact (Complex.norm_exp_sub_one_le (show ‖L 0 + -L z‖ ≤ 1 by linarith)).trans_lt
    (by linarith)

end KiwiLean.R400
