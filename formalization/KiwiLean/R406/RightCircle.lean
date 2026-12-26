import KiwiLean.R406.RayOrders
import KiwiLean.R406.FactorBound

/-! An order-one function translated one unit has a normalized bound of exponent three halves on doubled circles. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)

theorem circle_estimate {g : ℂ → ℂ} (o : OrderAtMost g 1)
    (e : ∀ z, G.f z = g (z-1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ = 2*R →
      ‖G.f z‖ ≤ ‖G.f 0‖ * Real.exp (C * R^((3:ℝ)/2)) := by
  let c : ℝ := 3/2
  have cp : 0 < c := by unfold c;norm_num
  obtain ⟨M,mp,B⟩ := o c (by unfold c;norm_num)
  let A := Real.log ‖G.f 0‖
  refine ⟨M * (1+3^c) + |A|,by positivity,fun R rp z hz => ?_⟩
  have pr : 0 < R := zero_lt_one.trans_le rp
  have a : ‖z-1‖^c ≤ 3^c * R^c := by
    rw [←Real.mul_rpow (by norm_num) pr.le]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ cp.le
    exact (norm_sub_le _ _).trans (by rw [hz,norm_one];linarith)
  have l := Real.one_le_rpow rp cp.le
  have b : M*(1+‖z-1‖^c) ≤ M*(1+3^c)*R^c := by
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add l a) mp.le
  have r : 1 ≤ ‖G.f 0‖ * Real.exp (|A| * R^c) := by
    have d : 0 ≤ A + |A| * R^c := by
      linarith [neg_le_abs A,le_mul_of_one_le_right (abs_nonneg A) l]
    have q := Real.one_le_exp d
    rwa [Real.exp_add,show Real.exp A = ‖G.f 0‖ from Real.exp_log (norm_pos_iff.mpr G.origin)] at q
  rw [e z]
  apply (B (z-1)).trans
  apply (Real.exp_le_exp.mpr b).trans
  rw [add_mul _ |A|,Real.exp_add,mul_comm (Real.exp _),←mul_assoc]
  exact le_mul_of_one_le_left (Real.exp_pos _).le r

end PositiveRoots
end KiwiLean.R406
