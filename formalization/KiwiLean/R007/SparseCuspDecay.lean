import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

theorem sparse_cusp_far (n : ℕ) {y : ℝ} (hn : 0 < n) (hy : 8*(n:ℝ) ≤ |y|) :
    (1+|y|/2)*exp (-|y|/2) ≤ 1/n := by
  let u := |y|/2
  have H : 4*(n:ℝ) ≤ u := by dsimp [u];linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have nq : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have U : 1 ≤ u := by linarith
  have b := Real.pow_div_factorial_le_exp (x:=u) (show 0 ≤ u by linarith) 2
  norm_num at b
  change (1+u)*exp (-|y|/2) ≤ 1/n
  rw [show -|y|/2 = -u by dsimp [u];ring,exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) np,one_mul]
  have mu := mul_le_mul_of_nonneg_left H (le_trans zero_le_one U)
  have mv := mul_le_mul_of_nonneg_left U np.le
  nlinarith

#print axioms sparse_cusp_far
end KiwiLean.R007.Gaussian
