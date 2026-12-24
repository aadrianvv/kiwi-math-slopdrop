import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! R404 §5: compactly supported Lipschitz tent tests determine a
continuous density on an open volume window. -/

open MeasureTheory Set Filter
open scoped Topology

namespace KiwiLean.R404

noncomputable def tent (c r y : ℝ) : ℝ := max 0 (r - dist y c)

theorem tent_lipschitz (c r : ℝ) : LipschitzWith 1 (tent c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  have h : |(r - dist x c) - (r - dist y c)| ≤ dist x y := by
    have e : (r - dist x c) - (r - dist y c) = dist y c - dist x c := by ring
    rw [e]
    exact abs_dist_sub_le y x c |>.trans_eq (dist_comm y x)
  simpa [tent, Real.dist_eq] using (LipschitzWith.const_max (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) 0).dist_le_mul_of_le
    (by simpa only [Real.dist_eq] using h)

theorem tent_compactSupport (c r : ℝ) : HasCompactSupport (tent c r) := by
  refine (isCompact_closedBall (x := c) (r := r)).of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall]
  by_contra! h
  exact hy (by simp [tent, max_eq_left (sub_nonpos.mpr h.le)])

private theorem continuous_le_of_tent_tests {U : Set ℝ} (hU : IsOpen U)
    {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (test : ∀ c r, 0 < r → Metric.closedBall c r ⊆ U →
      (∫ y, tent c r y * f y) = ∫ y, tent c r y * g y) {x : ℝ} (hx : x ∈ U) :
    f x ≤ g x := by
  by_contra! h
  have nh : ({y | g y < f y} ∩ U) ∈ 𝓝 x :=
    ((isOpen_lt cg cf).inter hU).mem_nhds ⟨h,hx⟩
  obtain ⟨s, hs, inc⟩ := Metric.mem_nhds_iff.mp nh
  let r := s/2
  have hr : 0 < r := half_pos hs
  have small : Metric.closedBall x r ⊆ {y | g y < f y} ∩ U := by
    intro y hy
    apply inc
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hs)
  let F : ℝ → ℝ := fun y => tent x r y * (f y-g y)
  have hc : Continuous F := (tent_lipschitz x r).continuous.mul (cf.sub cg)
  have hsupp : HasCompactSupport F := (tent_compactSupport x r).mul_right
  have nn (y : ℝ) : 0 ≤ F y := by
    have tnn : 0 ≤ tent x r y := le_max_left ..
    by_cases close : dist y x ≤ r
    · exact mul_nonneg tnn (sub_nonneg.mpr (small (Metric.mem_closedBall.mpr close)).1.le)
    · simp [F,tent,max_eq_left (sub_nonpos.mpr (le_of_not_ge close))]
  have pos : F x ≠ 0 := by
    have : F x = r * (f x-g x) := by simp [F,tent,max_eq_right hr.le]
    rw [this]
    exact mul_ne_zero hr.ne' (sub_pos.mpr h).ne'
  have jp : 0 < ∫ y, F y :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp nn pos
  have hf : Integrable (fun y => tent x r y * f y) :=
    ((tent_lipschitz x r).continuous.mul cf).integrable_of_hasCompactSupport (tent_compactSupport x r).mul_right
  have hg : Integrable (fun y => tent x r y * g y) :=
    ((tent_lipschitz x r).continuous.mul cg).integrable_of_hasCompactSupport (tent_compactSupport x r).mul_right
  have jz : (∫ y, F y) = 0 := by
    have e : F = fun y => tent x r y * f y - tent x r y * g y := by
      funext y
      exact mul_sub ..
    rw [e, integral_sub hf hg, test x r hr (fun y hy => (small hy).2), sub_self]
  exact (lt_irrefl (0 : ℝ)) (jz ▸ jp)

theorem continuous_eqOn_of_tent_tests {U : Set ℝ} (hU : IsOpen U)
    {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (test : ∀ c r, 0 < r → Metric.closedBall c r ⊆ U →
      (∫ y, tent c r y * f y) = ∫ y, tent c r y * g y) :
    EqOn f g U := by
  intro x hx
  exact le_antisymm (continuous_le_of_tent_tests hU cf cg test hx)
    (continuous_le_of_tent_tests hU cg cf (fun c r hr h => (test c r hr h).symm) hx)

#print axioms continuous_eqOn_of_tent_tests

end KiwiLean.R404
