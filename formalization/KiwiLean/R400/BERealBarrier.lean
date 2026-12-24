import KiwiLean.R400.FixedMuBarrier

/-!
# The rational barrier on the entire real seam

The pole pair at x and 1/(2x) depends only on their sum s. On the
real interval in the model domain the sum lies in [√2,3/2]. The
two rational terms give a uniform comparison with the center value,
so identifying the exact preimage of zero is unnecessary.
-/

namespace KiwiLean.R400.BERealBarrier

open FixedMuArithmetic FixedMuBarrier

private theorem pole_pair {x y a : ℝ} (h : x*y = 1/2)
    (hx : x^2 < a^2) (hy : y^2 < a^2) :
    x/(x^2-a^2) + y/(y^2-a^2) =
      (x+y)*(1/2-a^2)/((a^2+1/2)^2-a^2*(x+y)^2) := by
  have eq : (a^2+1/2)^2-a^2*(x+y)^2 = (x^2-a^2)*(y^2-a^2) := by
    linear_combination -(x*y + 1/2 + 2*a^2)*h
  rw [eq]
  field_simp [sub_ne_zero.mpr hx.ne, sub_ne_zero.mpr hy.ne]
  linear_combination 2*(x+y)*h

private theorem barrier_bound {s : ℝ} (lo : Real.sqrt 2 ≤ s) (hi : s ≤ 3/2) :
    Real.sqrt 2 * (89384 + (4 * 1498 - 2 * 76396) / 7) ≤
      89384*s - 1498 * (s*(1/2-(3/2)^2)/(((3/2)^2+1/2)^2-(3/2)^2*s^2)) +
      76396 * (s*(1/2-2^2)/((2^2+1/2)^2-2^2*s^2)) := by
  have root := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have root0 := Real.sqrt_nonneg 2
  have s0 := root0.trans lo
  have sl : 2 ≤ s^2 := by nlinarith
  have sh : s^2 ≤ 9/4 := by nlinarith
  have da : 0 < ((3/2:ℝ)^2+1/2)^2-(3/2)^2*s^2 := by linarith
  have db : 0 < ((2:ℝ)^2+1/2)^2-2^2*s^2 := by linarith
  have plus :
      s*(1/2-(3/2)^2)/(((3/2)^2+1/2)^2-(3/2)^2*s^2) ≤ -(4/7)*Real.sqrt 2 := by
    rw [div_le_iff₀ da]
    nlinarith [mul_nonneg root0 (sub_nonneg.mpr sl)]
  have minus :
      -(2/7)*Real.sqrt 2 - (s-Real.sqrt 2) ≤ s*(1/2-2^2)/((2^2+1/2)^2-2^2*s^2) := by
    rw [le_div_iff₀ db]
    have key : 0 ≤ (s-Real.sqrt 2) * (405 - 112*s^2 - 32*s*Real.sqrt 2) := by
      exact mul_nonneg (sub_nonneg.mpr lo) (by nlinarith [sq_nonneg (s-Real.sqrt 2)])
    nlinarith [show s * (Real.sqrt 2)^2 = s * 2 by rw [root]]
  linarith

private theorem real_value (x : ℝ) :
    sourceU (x : ℂ) =
      ((89384 * x - 1498 * (x/(x^2-(3/2)^2)) + 76396 * (x/(x^2-2^2)))/100000 : ℝ) := by
  unfold sourceU poleTerm
  push_cast
  rfl

theorem barrier_on_interval {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 1) :
    centerValue ≤ sourceW (x:ℂ) := by
  let y := 1/(2*x)
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by unfold y; positivity
  have prod : x*y = 1/2 := by unfold y; field_simp
  have uy : y ≤ 1 := by unfold y; rw [div_le_iff₀ (by positivity)]; linarith
  have sl : Real.sqrt 2 ≤ x+y := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith [sq_nonneg (x-y)]⟩
  have sh : x+y ≤ 3/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr uy)]
  have inv : involution (x:ℂ) = (y:ℂ) := by unfold y involution; push_cast; rfl
  rw [sourceW, inv, real_value, real_value, ← Complex.ofReal_add, Complex.ofReal_re, centerValue]
  have ba := barrier_bound sl sh
  rw [← pole_pair prod (show x^2 < (3/2)^2 by nlinarith) (by nlinarith),
    ← pole_pair prod (show x^2 < 2^2 by nlinarith) (by nlinarith)] at ba
  linarith

end KiwiLean.R400.BERealBarrier
