import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# R400 §4, second case: the cubic cancellation on the unit disk

The real correction y is chosen so the third coefficient is the negative
of the first. On the unit circle these two terms become purely imaginary
after division by the square of the circle variable; the middle term is
real. The exact rational upper caps of the two coordinates give .153.
-/

open Complex Metric
open scoped Topology ComplexConjugate

namespace KiwiLean.R400

/-- The first-order correction from the second Goldberg test polynomial. -/
noncomputable def goldbergAffineY (x : ℝ) : ℝ := x * (1 + x ^ 2 / 6) / (1 + x ^ 2 / 2)

/-- The exact coefficient cancellation and sufficient rational caps
for both coordinates of the cubic error. -/
theorem goldbergAffineY_bounds {x : ℝ} (nonnegative : 0 ≤ x) (upper : x ≤ 27 / 50) :
    let y := goldbergAffineY x
    x / 2 ≤ y ∧ y ≤ x ∧
    (0 ≤ x - y ∧ x - y ≤ 46 / 1000) ∧
    (0 ≤ x * y - x ^ 2 / 2 ∧ x * y - x ^ 2 / 2 ≤ 122 / 1000) ∧
    -(x ^ 3 / 6) + y * x ^ 2 / 2 = x - y := by
  let y := goldbergAffineY x
  let D : ℝ := 1 + x ^ 2 / 2
  have dPositive : 0 < D := by dsimp [D]; nlinarith [sq_nonneg x]
  have yLaw : y * D = x * (1 + x ^ 2 / 6) :=
    div_mul_cancel₀ _ dPositive.ne'
  have xSq : x ^ 2 ≤ (729 / 2500 : ℝ) := by
    calc
      x ^ 2 ≤ (27 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ nonnegative upper _
      _ = _ := by norm_num
  have yLower : x / 2 ≤ y := by
    apply le_of_mul_le_mul_right _ dPositive
    rw [yLaw]
    dsimp [D]
    nlinarith [mul_nonneg nonnegative (show 0 ≤ (1 / 2 : ℝ) - x ^ 2 / 12 by linarith)]
  have yUpper : y ≤ x := by
    apply le_of_mul_le_mul_right _ dPositive
    rw [yLaw]
    dsimp [D]
    nlinarith [mul_nonneg nonnegative (sq_nonneg x)]
  have firstBound : x - y ≤ 46 / 1000 := by
    apply le_of_mul_le_mul_right _ dPositive
    have law : (x - y) * D = x ^ 3 / 3 := by
      rw [sub_mul, yLaw]
      unfold D
      ring
    rw [law]
    dsimp [D]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr upper)]
  have secondNonnegative : 0 ≤ x * y - x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left yLower nonnegative
    nlinarith
  have secondBound : x * y - x ^ 2 / 2 ≤ 122 / 1000 := by
    apply le_of_mul_le_mul_right _ dPositive
    have law : (x * y - x ^ 2 / 2) * D = x ^ 2 * (1 / 2 - x ^ 2 / 12) := by
      calc
        _ = x * (y * D) - x ^ 2 / 2 * D := by ring
        _ = _ := by rw [yLaw]; unfold D; ring
    rw [law]
    have monotone : 0 ≤ ((729 / 2500 : ℝ) - x ^ 2) *
        ((439 / 1000 : ℝ) - ((729 / 2500 : ℝ) + x ^ 2) / 12) :=
      mul_nonneg (sub_nonneg.mpr xSq) (by linarith)
    dsimp [D]
    nlinarith
  refine ⟨yLower, yUpper, ⟨sub_nonneg.mpr yUpper, firstBound⟩,
    ⟨secondNonnegative, secondBound⟩, ?_⟩
  dsimp [D] at yLaw
  nlinarith [yLaw]

private noncomputable def goldbergCubic (d b : ℝ) (z : ℂ) : ℂ :=
  (d : ℂ) * z ^ 3 - (b : ℂ) * z ^ 2 - (d : ℂ) * z

/-- The first and third harmonics occupy one imaginary coordinate, not
two independent triangle-inequality costs. -/
theorem goldbergCubic_norm_le {d b : ℝ} (dNonnegative : 0 ≤ d) (dSmall : d ≤ 46 / 1000)
    (bNonnegative : 0 ≤ b) (bSmall : b ≤ 122 / 1000) {z : ℂ} (inDisk : ‖z‖ ≤ 1) :
    ‖(d : ℂ) * z ^ 3 - (b : ℂ) * z ^ 2 - (d : ℂ) * z‖ ≤ 153 / 1000 := by
  have boundary (w : ℂ) (onCircle : w ∈ sphere (0 : ℂ) 1) :
      ‖goldbergCubic d b w‖ ≤ 153 / 1000 := by
    have normOne : ‖w‖ = 1 := by simpa [mem_sphere, dist_zero_right] using onCircle
    have unitInverse : w * conj w = 1 := by
      simpa [normOne] using (Complex.mul_conj' w)
    have cancel : w ^ 2 * conj w = w := by rw [pow_two, mul_assoc, unitInverse, mul_one]
    have split : goldbergCubic d b w = w ^ 2 * ((d : ℂ) * (w - conj w) - (b : ℂ)) := by
      unfold goldbergCubic
      linear_combination (d : ℂ) * cancel
    rw [split, norm_mul, Complex.norm_pow, normOne, one_pow, one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 153 / 1000 by norm_num)).1
    have imSmall : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans_eq normOne
    have imSq : w.im ^ 2 ≤ 1 := by
      rw [← sq_abs, ← one_pow (2 : ℕ)]
      exact pow_le_pow_left₀ (abs_nonneg _) imSmall _
    have dSq : d ^ 2 ≤ (46 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ dNonnegative dSmall _
    have bSq : b ^ 2 ≤ (122 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ bNonnegative bSmall _
    have vertical : 4 * d ^ 2 * w.im ^ 2 ≤ 4 * (46 / 1000 : ℝ) ^ 2 := by
      calc
        _ ≤ 4 * d ^ 2 := mul_le_of_le_one_right (by positivity) imSq
        _ ≤ _ := mul_le_mul_of_nonneg_left dSq (by norm_num)
    have sqNorm : ‖(d : ℂ) * (w - conj w) - (b : ℂ)‖ ^ 2 =
        b ^ 2 + 4 * d ^ 2 * w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [sqNorm]
    linarith
  have holomorphic : Differentiable ℂ (goldbergCubic d b) := by
    unfold goldbergCubic
    fun_prop
  have frontier (w : ℂ) (h : w ∈ frontier (ball (0 : ℂ) 1)) :
      ‖goldbergCubic d b w‖ ≤ 153 / 1000 :=
    boundary w (frontier_ball_subset_sphere h)
  have closure : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right]
    exact inDisk
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    holomorphic.diffContOnCl frontier closure

end KiwiLean.R400
