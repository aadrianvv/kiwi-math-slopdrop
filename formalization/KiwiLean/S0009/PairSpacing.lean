import KiwiLean.S0009.Correlation
import KiwiLean.S0009.PairSample

/-! On points separated by at least 12/x in the spatial units,
the sum of pair probabilities is of the same order as the first
moment even over a window with length proportional to x. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma pair_gap {x : ℝ} (p : 0 ≤ x) (z : ℤ) :
    (1-(x+x))/(1+V.corr z) ≤ 1-x - x/6*min (V.dist z) 1 := by
  have P := V.corr_pos z
  have C : V.corr z ≤ 1 := pow_le_one₀ V.rp.le V.ru.le
  have D := V.corr_gap z
  have F : 0 ≤ min (V.dist z) 1 := le_min (V.dist_nn z) zero_le_one
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left D p,mul_le_mul_of_nonneg_left C (mul_nonneg p F)]

lemma pair_loss {x : ℝ} (p : 24 ≤ x) (q : V.speed ≤ 1/2) {z : ℤ} {j : ℕ} (l : 12*j ≤ x*V.dist z)
    (u : V.dist z ≤ x/48) :
    exp ((1-(x+x))/(1+V.corr z)) / V.corr z ≤
      exp (1-x) * (exp (-1)^j + exp (-(x/8))) := by
  have H := V.pair_gap (by linarith : 0 ≤ x) z
  apply (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (V.corr_large q z)).trans
  rw [←exp_sub,mul_add,←Real.exp_nat_mul,←exp_add,←exp_add]
  rcases le_total (V.dist z) 1 with h|h
  · rw [min_eq_left h] at H
    exact (exp_le_exp.mpr (by nlinarith [V.dist_nn z] :
      (1-(x+x))/(1+V.corr z) - -(2*V.dist z) ≤ 1-x+j*(-1))).trans
        (le_add_of_nonneg_right (exp_pos _).le)
  rw [min_eq_right h] at H
  exact (exp_le_exp.mpr (by linarith :
    (1-(x+x))/(1+V.corr z) - -(2*V.dist z) ≤ 1-x+ -(x/8))).trans
      (le_add_of_nonneg_left (exp_pos _).le)

end Tilt
end KiwiLean.S0009
