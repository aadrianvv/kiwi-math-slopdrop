import KiwiLean.R406.ShiftOrigin
import KiwiLean.R406.FactorEstimates

/-! Removing a power of the argument preserves the order bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology


theorem OrderAtMost.strip_origin {f g : ℂ → ℂ} {ρ : ℝ} (o : OrderAtMost f ρ)
    (d : Differentiable ℂ g) {m : ℕ} (e : ∀ z, f z = z^m * g z) :
    OrderAtMost g ρ := by
  intro c hc
  obtain ⟨M,mp,b⟩ := o c hc
  obtain ⟨K,bk⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    d.continuous.continuousOn
  have kp : 0 ≤ K := (norm_nonneg _).trans (bk 0 (by simp))
  refine ⟨M+K,by positivity,fun z => ?_⟩
  rcases le_total ‖z‖ 1 with h|h
  · have hh : K ≤ (M+K)*(1+‖z‖^c) := by
      exact le_trans (le_add_of_nonneg_left mp.le)
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    exact (bk z (mem_closedBall_zero_iff.mpr h)).trans
      (by linarith [Real.add_one_le_exp ((M+K)*(1+‖z‖^c))])
  · have j := b z
    rw [e,norm_mul,norm_pow] at j
    refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h (n:=m))).trans
      (j.trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right kp) (by positivity)

end KiwiLean.R406
