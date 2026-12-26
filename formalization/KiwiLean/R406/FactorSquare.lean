import KiwiLean.R406.FactorDivide

/-! Removing all zeros from a quotient by squaring the divisibility identity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Disk

theorem square_divide {f g b : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (ne : ∃ a, g a ≠ 0) (cb : Continuous b)
    (sq : ∀ z, f z ^ 2 = b z * g z ^ 2) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, h z * g z = f z := by
  refine divide df dg ne ?_
  intro w _
  let M := ‖b w‖ + 1
  have p : 0 ≤ M := by unfold M; positivity
  refine ⟨Real.sqrt M,?_⟩
  filter_upwards [(cb.norm.tendsto w).eventually (gt_mem_nhds
    (show ‖b w‖ < M by unfold M; linarith))] with z hz
  have a := congrArg norm (sq z)
  rw [norm_pow,norm_mul,norm_pow] at a
  apply le_of_sq_le_sq _ (by positivity)
  rw [a,mul_pow,Real.sq_sqrt p]
  exact mul_le_mul_of_nonneg_right hz.le (sq_nonneg _)

end Disk
end KiwiLean.R406
