import KiwiLean.R406.SchottkyCompact

/-! Finite order follows from the ray restrictions alone, including directions with zero or one points. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


theorem Controlled.order {g : ℂ → ℂ}
    (h : Controlled g (Icc (-Real.pi) Real.pi)) (d : Continuous g) :
    ∃ c : ℝ, 0 < c ∧ OrderAtMost g c := by
  obtain ⟨B,c,bp,cp,H⟩ := h
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn d.continuousOn
  let K := max B M
  have kb : B ≤ K := le_max_left _ _
  have kp := bp.trans_le kb
  refine ⟨c,cp,fun u cu => ⟨K,kp,fun z => ?_⟩⟩
  rcases le_total ‖z‖ 1 with small|big
  · have l : K ≤ K * (1 + ‖z‖^u) := le_mul_of_one_le_right kp.le
      (le_add_of_nonneg_right (by positivity))
    exact (hm z (mem_closedBall_zero_iff.mpr small)).trans ((le_max_right B M).trans
      (l.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))))
  have np := zero_lt_one.trans_le big
  have L := H (Real.log ‖z‖) (Real.log_nonneg big) z.arg
    ⟨(neg_pi_lt_arg z).le,arg_le_pi z⟩
  rw [Real.exp_log np,rot,mul_comm (exp _),norm_mul_exp_arg_mul_I,
    mul_comm c,←Real.rpow_def_of_pos np] at L
  exact L.trans (Real.exp_le_exp.mpr (mul_le_mul kb
    ((Real.rpow_le_rpow_of_exponent_le big cu.le).trans (le_add_of_nonneg_left zero_le_one))
    (by positivity) kp.le))

theorem finite_order {g : ℂ → ℂ} {a : ℝ} (ap : 0 < a) (al : a < Real.pi)
    (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t)) :
    ∃ c : ℝ, 0 < c ∧ OrderAtMost g c := by
  refine Controlled.order (Controlled.compact isCompact_Icc ?_) entire.continuous
  intro θ _
  obtain ⟨b,bp,F,h,H⟩ := local_band ap al entire axis pair θ
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds θ (half_pos bp)),
    Controlled.local_estimate bp h H⟩

#print axioms finite_order
end Schottky
end KiwiLean.R406
