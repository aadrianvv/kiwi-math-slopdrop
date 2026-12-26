import KiwiLean.R406.RightRays
import KiwiLean.R406.OrderRight

/-! Exclusion of the right angle. Eventual omission on one side enlarges the available sector, forcing order below one and equality of the two moduli. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate
open Scaling

theorem no_right_angle {g : ℂ → ℂ} (h : ThreeRays (Real.pi/2) g) : False := by
  have p := Real.pi_pos
  have fin := Schottky.finite_order (half_pos p) (half_lt_self p) h.entire h.axis h.pair
  obtain ⟨ξ,mem,H⟩ := h.large_ray (right_order h.entire h.axis h.pair fin)
  have miss : ∀ᶠ t : ℝ in atTop, g (ξ*t) ≠ 1 :=
    H.mono fun t ht eq => by rw [eq,norm_one] at ht; exact lt_irrefl _ ht
  have o := right_order_small h.entire h.axis h.pair fin ⟨ξ,mem,miss⟩
  have r : Radial g := ⟨h.entire,h.axis,h.many,shifted_product o (by norm_num)
    (by norm_num) h.entire h.axis h.many⟩
  obtain ⟨T,ht⟩ := eventually_atTop.mp H
  obtain ⟨z,tz,ez⟩ := h.far_one T
  obtain ⟨t,tp,et⟩ := h.pair z ez
  have nt : ‖z‖ = t := by
    rcases et with e|e <;> rw [e,norm_mul,norm_rot,one_mul,norm_real,Real.norm_eq_abs,
      abs_of_nonneg tp]
  have pi2 : rot (Real.pi/2) = I := by
    rw [rot,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I]
  rw [rot_neg,pi2,conj_I] at et
  have a : ‖g (-I*t)‖ = ‖g (I*t)‖ := by simpa using r.symmetric (I*t)
  have E : ‖g (ξ*t)‖ = ‖g z‖ := by
    rcases mem with m|m
    · rw [m];rcases et with e|e
      · rw [e]
      rw [e,a]
    rw [show ξ = -I from m];rcases et with e|e
    · rw [e,a]
    rw [e]
  have lt := ht t (tz.trans_eq nt)
  rw [E,ez,norm_one] at lt
  exact lt_irrefl _ lt

#print axioms no_right_angle
end KiwiLean.R406
