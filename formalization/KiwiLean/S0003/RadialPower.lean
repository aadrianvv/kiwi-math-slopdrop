import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform first-order control on the perturbed radial factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Polar

lemma power_diff (n : ℕ) {a b : ℝ} (p : |a| ≤ 2) (q : |b| ≤ 2) :
    |a^n-b^n| ≤ 3^n*|a-b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1)-b^(n+1) = (a^n-b^n)*a + b^n*(a-b) by ring]
    have H : |b^n| ≤ 3^n := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have K := mul_le_mul ih p (abs_nonneg a) (by positivity)
    have J := mul_le_mul_of_nonneg_right H (abs_nonneg (a-b))
    rw [pow_succ]
    linarith

lemma power_linear (n : ℕ) {x : ℝ} (h : |x| ≤ 1) :
    |(1+x)^n - (1+n*x)| ≤ 3^n*x^2 := by
  induction n with
  | zero => simp [sq_nonneg]
  | succ n ih =>
    have H := power_diff n (a := 1+x) (b := 1)
      ((abs_add_le _ _).trans (by rw [abs_one];linarith)) (by norm_num)
    rw [add_sub_cancel_left,one_pow] at H
    rw [Nat.cast_succ,show (1+x)^(n+1) - (1+((n:ℝ)+1)*x) =
      ((1+x)^n - (1+n*x))+((1+x)^n - 1)*x by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have G := mul_le_mul_of_nonneg_right H (abs_nonneg x)
    rw [mul_assoc,←sq,sq_abs] at G
    rw [pow_succ]
    linarith [show 0 ≤ (3:ℝ)^n*x^2 by positivity]

lemma perturb_bounds {δ B x : ℝ} (h : |δ| * B ≤ 1/2) (b : |x| ≤ B) :
    1/2 ≤ 1+δ*x ∧ |1+δ*x| ≤ 2 ∧ |δ*x| ≤ 1 := by
  have K : |δ*x| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans h
  obtain ⟨l,r⟩ := abs_le.mp K
  rw [abs_le]
  exact ⟨by linarith,⟨by linarith,by linarith⟩,by linarith⟩

end Polar
end KiwiLean.S0003
