import KiwiLean.R406.Radial

/-! Moving out on either imaginary half-axis increases every translated product factor, with quantitative gain on the first. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)


theorem compare_factor {r t : ℝ} (rp : 0 < r) (ht : 1 ≤ t)
    {ξ : ℂ} (h : ξ ∈ ({I,-I} : Set ℂ)) :
    ‖1 - (ξ+1)/↑r‖ ≤ ‖1 - (ξ*t+1)/↑r‖ := by
  rw [Scaling.Radial.factor rp,Scaling.Radial.factor rp]
  apply div_le_div_of_nonneg_right _ rp.le
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rcases h with h|h
  · rw [h]
    simp [←normSq_eq_norm_sq,normSq_apply]
    nlinarith
  · rw [show ξ = -I from h]
    simp [←normSq_eq_norm_sq,normSq_apply]
    nlinarith

theorem first_gain {r A t : ℝ} (rp : 0 < r) (ap : 0 ≤ A) (ht : A*(r+2) ≤ t)
    {ξ : ℂ} (h : ξ ∈ ({I,-I} : Set ℂ)) :
    A * ‖1 - (ξ+1)/↑r‖ ≤ ‖1 - (ξ*t+1)/↑r‖ := by
  rw [Scaling.Radial.factor rp,Scaling.Radial.factor rp,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ rp.le
  have n : ‖ξ‖ = 1 := by
    rcases h with h|h
    · rw [h,norm_I]
    rw [show ξ = -I from h,norm_neg,norm_I]
  have b : ‖↑(r-1:ℝ)-ξ‖ ≤ r+2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [n,norm_real,Real.norm_eq_abs]
    linarith [abs_le.mpr (show -(r+1) ≤ r-1 ∧ r-1 ≤ r+1 by constructor <;> linarith)]
  apply ((mul_le_mul_of_nonneg_left b ap).trans ht).trans
  refine le_trans ?_ (abs_im_le_norm _)
  rcases h with h|h
  · rw [h]; simpa using le_abs_self t
  rw [show ξ = -I from h]
  simpa using le_abs_self t

end PositiveRoots
end KiwiLean.R406
