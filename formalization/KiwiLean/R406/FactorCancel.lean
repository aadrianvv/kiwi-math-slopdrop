import KiwiLean.R406.FactorSquare

/-! Division after multiplying by an auxiliary function with disjoint zero set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

theorem Disk.cancel_aux {f g b k : ℂ → ℂ}
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (ne : ∃ a, g a ≠ 0) (cb : Continuous b) (ck : Continuous k)
    (disj : ∀ a, g a = 0 → b a ≠ 0)
    (eq : ∀ z, f z * b z = k z * g z) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, h z * g z = f z := by
  refine Disk.divide df dg ne ?_
  intro w hw
  have p := disj w hw
  have c := (ck.continuousAt.div cb.continuousAt p).norm
  refine ⟨‖k w / b w‖ + 1,?_⟩
  filter_upwards [cb.continuousAt.eventually_ne p,
    c.eventually (gt_mem_nhds (show ‖k w / b w‖ < ‖k w / b w‖ + 1 by linarith))] with z hz le
  have e : f z = k z / b z * g z := by
    rw [div_mul_eq_mul_div,eq_div_iff hz]
    exact eq z
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_right le.le (norm_nonneg _)

end KiwiLean.R406
