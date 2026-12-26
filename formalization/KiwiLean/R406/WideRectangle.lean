import KiwiLean.R406.SchottkyCentral

/-! Maximum principle on a rectangle in logarithmic coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


open Complex

theorem rectangle {f : ℂ → ℂ} (d : Differentiable ℂ f) {b M : ℝ} (l : b ≤ 1)
    (side : ∀ z : ℂ, |z.re| = 1 → |z.im| ≤ b → ‖f z‖ ≤ M)
    (lid : ∀ z : ℂ, |z.re| ≤ 1 → |z.im| = b → ‖f z‖ ≤ M)
    {z : ℂ} (x : |z.re| < 1) (y : |z.im| < b) : ‖f z‖ ≤ M := by
  let U := {z : ℂ | |z.re| < 1 ∧ |z.im| < b}
  have o : IsOpen U := (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)
  have bd : Bornology.IsBounded U := (isBounded_ball (x := (0:ℂ)) (r := 2)).subset
    (fun z hz => mem_ball_zero_iff.mpr ((norm_le_abs_re_add_abs_im _).trans_lt
      (by linarith [hz.1,hz.2])))
  have inc : closure U ⊆ {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ b} :=
    closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.le⟩)
      ((isClosed_le continuous_re.abs continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const))
  refine norm_le_of_forall_mem_frontier_norm_le bd d.diffContOnCl ?_
    (subset_closure (show z ∈ U from ⟨x,y⟩))
  intro w hw
  have a := inc hw.1
  rcases a.1.eq_or_lt with e|h
  · exact side w e a.2
  exact lid w a.1 (a.2.eq_or_lt.resolve_right
    (fun t => hw.2 (o.interior_eq.symm ▸ (show w ∈ U from ⟨h,t⟩))))

end Wide
end KiwiLean.R406
