import KiwiLean.S0003.RelativeCost

/-! Uniform conversion of relative vacancy estimates to first and
second moment inequalities for the lower fluctuation window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Real

variable {p q joint x y ε : ℝ}

lemma price_lower (h : |p / exp (-x) - 1| ≤ ε) : (1-ε) * exp (-x) ≤ p := by
  apply (le_div_iff₀ (exp_pos _)).mp
  linarith [(abs_le.mp h).1]

lemma price_upper (h : |p / exp (-x) - 1| ≤ ε) : p ≤ (1+ε) * exp (-x) := by
  apply (div_le_iff₀ (exp_pos _)).mp
  linarith [(abs_le.mp h).2]

theorem far_prices (small : ε ≤ 1/4) (first : |p / exp (-x) - 1| ≤ ε)
    (second : |q / exp (-y) - 1| ≤ ε)
    (both : |joint / exp (-(x+y)) - 1| ≤ ε) :
    joint ≤ (1+8*ε) * p * q := by
  have ep := (abs_nonneg _).trans first
  have M : 0 ≤ 1-ε := by linarith
  have B : 1+ε ≤ (1+8*ε) * (1-ε)^2 := by
    refine le_trans (b := (1+8*ε) * (1-2*ε)) ?_ ?_
    · nlinarith
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ε]) (by positivity)
  have L := price_lower first
  have K := price_lower second
  refine (price_upper both).trans ?_
  rw [neg_add,exp_add,mul_assoc (1+8*ε)]
  apply (mul_le_mul_of_nonneg_right B (by positivity : 0 ≤ exp (-x) * exp (-y))).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have lower := mul_le_mul L K (by positivity) (le_trans (by positivity) L)
  exact (le_of_eq (by ring)).trans lower

theorem near_prices {b s C : ℝ} (small : ε ≤ 1/2) (cn : 0 ≤ C)
    (first : |p / exp (-x) - 1| ≤ ε) (both : joint ≤ C * exp (-(x+b*s))) :
    joint ≤ (2*C) * p * exp (-(b*s)) := by
  have K : exp (-x) ≤ 2*p := by
    nlinarith [price_lower first,exp_pos (-x)]
  apply both.trans
  rw [neg_add,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left K cn).trans (le_of_eq (by ring))

end KiwiLean.S0003.Tail
