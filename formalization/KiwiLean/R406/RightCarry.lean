import KiwiLean.R406.RightGain

/-! A favorable sign of the linear logarithmic term forces eventual growth on one imaginary half-ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)


theorem carry {n : ℕ} (p : 0 < n) {A t : ℝ} (ap : 0 ≤ A) (ht : A*(G.roots 0+2) ≤ t)
    (tp : 1 ≤ t) {ξ : ℂ} (h : ξ ∈ ({I,-I} : Set ℂ)) {c : ℂ} (s : 0 ≤ (ξ*c).re)
    {w v : ℂ} (nw : ‖w‖ ≤ 1) (nv : ‖v‖ ≤ 1)
    (u : (G.tail n).f (ξ+1) = G.f 0 * exp ((ξ+1)*c+w))
    (l : (G.tail n).f (ξ*t+1) = G.f 0 * exp ((ξ*t+1)*c+v)) :
    A * ‖G.f (ξ+1)‖ ≤ Real.exp 2 * ‖G.f (ξ*t+1)‖ := by
  rw [G.norm_split n,G.norm_split n,u,l,norm_mul,norm_mul,norm_exp,norm_exp,
    ←mul_assoc A,mul_left_comm (Real.exp _),mul_left_comm (Real.exp _),←Real.exp_add]
  apply mul_le_mul (G.gain p ap ht tp h) _ (by positivity)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp,add_re,add_mul,one_mul,add_re,
    add_re,add_mul,one_mul,add_re,mul_right_comm ξ (↑t),mul_re (ξ*c) (↑t),ofReal_im,ofReal_re]
  nlinarith [abs_re_le_norm v,abs_re_le_norm w,neg_le_abs v.re,le_abs_self w.re]

end PositiveRoots
end KiwiLean.R406
