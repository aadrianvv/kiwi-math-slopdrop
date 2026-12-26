import KiwiLean.S0009.TrialKernel

/-! Quadratic penalty for two drift-sized endpoint observations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

lemma shift_mono {x y : ℝ} (p : 10 ≤ x) (q : x ≤ y) :
    x + 10/x ≤ y + 10/y := by
  have xp : 0 < x := by linarith
  have yp := xp.trans_le q
  have h : 0 ≤ (y-x)*(x*y-10) := by
    apply mul_nonneg (by linarith)
    nlinarith
  field_simp
  linarith

lemma sqrt_drift (m n : ℕ) :
    (n:ℝ)-m ≤ 2*√n*(√n-√m) := by
  nlinarith [sq_sqrt (show (0:ℝ) ≤ n by positivity),
    sq_sqrt (show (0:ℝ) ≤ m by positivity),sq_nonneg (√n-√m)]

lemma near_drift {m n : ℕ} (p : m < n) {x y : ℝ} (xp : 10 ≤ x) (q : x ≤ y)
    (h : 40 ≤ penalty m n y) :
    y * ((n:ℝ)-m) / (4*√n) ≤ y*√n - (x+10/x)*√m := by
  have yp : 0 < y := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p
  have b : √(m:ℝ) ≤ √n := sqrt_le_sqrt (by exact_mod_cast p.le)
  unfold penalty at h
  rw [le_div_iff₀ np] at h
  have K : 10/y * √n ≤ y*((n:ℝ)-m)/(4*√n) := by
    field_simp
    nlinarith [congrArg (· * (40:ℝ)) (sq_sqrt np.le)]
  have L : y*((n:ℝ)-m)/(4*√n) ≤ y*(√n-√m)/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left (sqrt_drift m n) yp.le]
  linarith [mul_le_mul_of_nonneg_right (shift_mono xp q) (sqrt_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 10/y)]

lemma near_exponent {m n : ℕ} (p : m < n) (y : ℝ) :
    (y*((n:ℝ)-m)/(4*√n))^2 / (2*((n:ℝ)-m)) = 1/32 * penalty m n y := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p
  have t : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast p)
  unfold penalty
  rw [div_pow,mul_pow (4:ℝ),sq_sqrt np.le]
  field_simp
  ring

end KiwiLean.S0009
