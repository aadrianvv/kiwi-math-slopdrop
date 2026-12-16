import KiwiLean.R400.GoldbergTaylorRemainder
import KiwiLean.R400.GoldbergAffineExponentialBound
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# R400 §4: the second affine test polynomial on the actual analytic L

Rotate the linear term of the Taylor series as in the source. The
phase rotation is harmless even when the linear coefficient is zero.
The cubic-adjusted exponential estimate and the actual Taylor-tail
perturbation bound yield a genuine polynomial of degree <2 whose
test values all lie strictly within 1/5 of one on the unit disk.
-/

open Complex Polynomial

namespace KiwiLean.R400

/-- The exact second-case test construction under the two stated
Taylor bounds. The polynomial is explicit, including the
zero-linear-coefficient case. -/
theorem exists_goldberg_affine_test_error_lt_fifth {L : ℂ → ℂ} {R B : ℝ} (radius : 1 < R)
    (analytic : AnalyticOnNhd ℂ L (Metric.closedBall 0 R))
    (low : ‖goldbergTaylorCoeff L 1‖ ≤ 27 / 50)
    (tail : HasSum (fun n : ℕ => ‖goldbergTaylorCoeff L (n + 2)‖) B)
    (tailSmall : B < 1 / 40) :
    ∃ test : ℂ[X], test.degree < (2 : WithBot ℕ) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖test.eval z * Complex.exp (-L z) - 1‖ < 1 / 5 := by
  let c := goldbergTaylorCoeff L 1
  let x := ‖c‖
  let rotate : ℂ := c / (x : ℂ)
  let y := goldbergAffineY x
  let test : ℂ[X] := C (Complex.exp (L 0)) + C (Complex.exp (L 0) * (y : ℂ) * rotate) * X
  have scaleRotate : (x : ℂ) * rotate = c := by
    by_cases zero : c = 0
    · simp [rotate, zero]
    · have xNonzero : (x : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr zero)
      unfold rotate
      rw [mul_comm (x : ℂ), div_mul_cancel₀ _ xNonzero]
  have rotateBound : ‖rotate‖ ≤ 1 := by
    by_cases zero : c = 0
    · simp [rotate, zero]
    · dsimp [rotate]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)]
      exact (div_self (norm_ne_zero_iff.mpr zero)).le
  refine ⟨test, ?_, ?_⟩
  · have degreeOne : test.degree ≤ (1 : WithBot ℕ) := by
      unfold test
      exact (degree_add_le _ _).trans (max_le (degree_C_le.trans (by norm_num))
        (degree_C_mul_X_le _))
    exact degreeOne.trans_lt (by norm_num)
  · intro z unitDisk
    let ζ := rotate * z
    let E := L z - L 0 - c * z
    let P := (1 + (y : ℂ) * ζ) * Complex.exp (-((x : ℂ) * ζ))
    have unitζ : ‖ζ‖ ≤ 1 := by
      change ‖rotate * z‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) unitDisk).trans rotateBound
    have phase : (x : ℂ) * ζ = c * z := by
      change (x : ℂ) * (rotate * z) = c * z
      rw [← mul_assoc, scaleRotate]
    have tailAt : ‖E‖ < 1 / 40 := by
      simpa [E, c] using
        (goldbergTaylor_linear_remainder_norm_le radius analytic tail unitDisk).trans_lt tailSmall
    have affineError : ‖P - 1‖ < 83 / 500 :=
      goldberg_affine_exp_error_lt_166 (x := x) (norm_nonneg c) low unitζ
    have evaluation : test.eval z = Complex.exp (L 0) * (1 + (y : ℂ) * ζ) := by
      simp only [test, eval_add, eval_mul, eval_C, eval_X, ζ]
      ring
    have productEq : test.eval z * Complex.exp (-L z) = P * Complex.exp (-E) := by
      rw [evaluation]
      have splitLog : L 0 + -L z = -((x : ℂ) * ζ) + -E := by rw [phase]; unfold E; ring
      calc
        _ = (1 + (y : ℂ) * ζ) * (Complex.exp (L 0) * Complex.exp (-L z)) := by ring
        _ = _ := by
          rw [← Complex.exp_add, splitLog, Complex.exp_add]
          exact (mul_assoc _ _ _).symm
    rw [productEq]
    exact goldberg_perturb_affine_error_lt_fifth affineError tailAt

end KiwiLean.R400
