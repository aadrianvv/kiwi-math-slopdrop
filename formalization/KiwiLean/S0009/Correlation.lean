import KiwiLean.S0009.SpatialCover

/-! Uniform real-variable estimates for the lattice crossing
factor. Use the same length units for space and local time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

def dist (z : ℤ) := z.natAbs*V.speed

lemma dist_nn (z : ℤ) : 0 ≤ V.dist z :=
  mul_nonneg (Nat.cast_nonneg _) V.speed_pos.le

lemma r_speed : 1-V.r ≤ V.speed := by
  have E := V.rp
  have F := V.ru
  rw [speed,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr F.le)
    (show 0 ≤ V.r - V.r^2 by nlinarith)]

lemma corr_small (z : ℤ) : V.corr z ≤ exp (-(V.dist z)/2) := by
  have F : V.r ≤ exp (-V.speed/2) := by
    linarith [V.speed_r,add_one_le_exp (-V.speed/2)]
  apply (pow_le_pow_left₀ V.rp.le F z.natAbs).trans
  rw [←Real.exp_nat_mul,dist]
  exact exp_le_exp.mpr (by linarith)

lemma corr_large (p : V.speed ≤ 1/2) (z : ℤ) :
    exp (-(2*V.dist z)) ≤ V.corr z := by
  have H := V.speed_pos
  have F : exp (-(2*V.speed)) ≤ V.r := by
    rw [exp_neg,←one_div]
    apply (one_div_le_one_div_of_le (by positivity) (add_one_le_exp (2*V.speed))).trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith [V.r_speed,mul_le_mul_of_nonneg_right V.r_speed H.le]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le F z.natAbs)
  rw [←Real.exp_nat_mul,dist]
  exact exp_le_exp.mpr (by linarith)

lemma corr_gap (z : ℤ) : min (V.dist z) 1 ≤ 3*(1-V.corr z) := by
  have H := V.corr_small z
  rw [neg_div,exp_neg,←one_div] at H
  have D := V.dist_nn z
  have K := (le_div_iff₀ (by positivity : 0 < V.dist z / 2 + 1)).mp
    (H.trans (one_div_le_one_div_of_le (by positivity) (add_one_le_exp _)))
  rcases le_total (V.dist z) 1 with q|q
  · rw [min_eq_left q]
    nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ 1-V.corr z by
      exact sub_nonneg.mpr (pow_le_one₀ V.rp.le V.ru.le))]
  rw [min_eq_right q]
  nlinarith [V.corr_pos z]

lemma clearance {z : ℤ} {x : ℝ} (p : 0 ≤ x) (q : 8*x ≤ exp (V.dist z)) :
    V.corr z ^ 2*x ≤ 1/8 := by
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (V.corr_pos z).le (V.corr_small z) 2) p).trans
  rw [←exp_nat_mul,show (↑(2:ℕ):ℝ)*(-(V.dist z)/2) = -V.dist z by push_cast;ring,
    exp_neg,inv_mul_eq_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith

end Tilt
end KiwiLean.S0009
