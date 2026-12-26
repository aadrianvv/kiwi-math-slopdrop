import KiwiLean.S0009.TrialKernel

/-! The other half of the two-time estimate. Once the times differ
by a factor of two, a negative exponential in the later level controls
the whole range up to a polynomial multiple of that level. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

lemma long_penalty {m n : ℕ} (p : 0 < m) (q : m ≤ n) (b : 2*m ≤ n+1)
    {x c D : ℝ} (xp : 0 < x) (cp : 0 < c) (dp : 0 < D)
    (u : (n:ℝ)+1 ≤ D*m*x^4) :
    weight (n+1) x * exp (-(c*penalty m (n+1) x)) ≤
      (48*D/c^3) * ((m:ℝ)/n - m/(n+1:ℝ)) := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast p.trans_le q
  have bm : 2*(m:ℝ) ≤ n+1 := by exact_mod_cast b
  have L : c*x^2/2 ≤ c*penalty m (n+1) x := by
    unfold penalty
    push_cast
    field_simp
    linarith
  have H := (pow_div_factorial_le_exp _ (by positivity : 0 ≤ c*x^2/2) 3).trans
    (exp_le_exp.mpr L)
  norm_num [Nat.factorial] at H
  have J : c^3*x^6 ≤ 48*exp (c*penalty m (n+1) x) := by linarith
  have R : (m:ℝ)/n - m/(n+1:ℝ) = m/((n:ℝ)*(n+1)) := by
    field_simp
    ring
  rw [exp_neg,R]
  unfold weight
  push_cast
  field_simp
  have T := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ D*m*x^4 by linarith)
    (show 0 ≤ c^3*x^2 by positivity)
  have V := mul_le_mul_of_nonneg_left J (show 0 ≤ D*m by positivity)
  linarith

end KiwiLean.S0009
