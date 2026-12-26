import KiwiLean.R406.SchottkyDirection

/-! Sharp growth on the negative axis from the raw ray hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

open Scaling

theorem central {g : ℂ → ℂ} {a : ℝ} (p : OpenGap a) (d : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t))
    (c : ℝ) (cp : sectorOrder a < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → |Real.log ‖g (-↑(Real.exp x))‖| ≤ B * Real.exp (c*x) := by
  let F : ℂ → ℂ := fun z => g (-exp z)
  have diff : DifferentiableOn ℂ F (strip (gap a)) := by unfold F; fun_prop
  have ne : ∀ z ∈ strip (gap a), F z ≠ 0 ∧ F z ≠ 1 := by
    intro z hz
    have B := abs_lt.mp (show |z.im| < Real.pi-a from hz)
    constructor
    · intro bad
      obtain ⟨t,tp,h⟩ := axis _ bad
      exact neg_direction (v:=0) tp (by rw [sub_zero]; exact lt_trans hz p.gap_lt)
        (by rwa [rot_zero,one_mul])
    · intro bad
      obtain ⟨t,tp,h|h⟩ := pair _ bad
      · exact neg_direction tp (abs_lt.mpr ⟨by linarith, by linarith [p.pos]⟩) h
      · exact neg_direction tp (abs_lt.mpr ⟨by linarith [p.pos], by linarith⟩) h
  obtain ⟨K,kp,h⟩ := strip_growth p.order_pos p.order_gap cp diff ne
  refine ⟨K * (2 * Real.pi),mul_pos kp Real.two_pi_pos,fun x xp => ?_⟩
  have b := h x xp
  rw [height,abs_div,abs_of_pos Real.two_pi_pos,div_le_iff₀ Real.two_pi_pos] at b
  rw [ofReal_exp,mul_right_comm]
  exact b

#print axioms central
end Schottky
end KiwiLean.R406
