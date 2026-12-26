import KiwiLean.R406.SchottkyDirection

/-! Choose a logarithmic strip around each direction meeting at most one marked ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


theorem local_direction (θ v : ℝ) :
    ∀ᶠ u : ℝ in 𝓝 0, rot (θ+u) = rot v → rot θ = rot v ∧ u = 0 := by
  by_cases e : rot θ = rot v
  · filter_upwards [Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos] with u hu
    intro b
    rw [rot_add,e] at b
    have d := mul_left_cancel₀ (rot_nonzero v) (b.trans (mul_one (rot v)).symm)
    exact ⟨e,rot_strict hu.1 hu.2 (neg_neg_of_pos Real.pi_pos) Real.pi_pos.le
      (d.trans rot_zero.symm)⟩
  have ct : Continuous (fun u : ℝ => rot (θ+u)) := by unfold rot;fun_prop
  have l : ∀ᶠ u : ℝ in 𝓝 0, rot (θ+u) ≠ rot v := by
    exact ct.continuousAt.eventually (eventually_ne_nhds (by simpa using e))
  exact l.mono (fun _ h b => False.elim (h b))

theorem sector_width (θ a : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ y : ℝ, |y| < 4 →
      (rot (θ+b*y) = 1 → rot θ = 1 ∧ y = 0) ∧
      (rot (θ+b*y) = rot a → rot θ = rot a ∧ y = 0) ∧
      (rot (θ+b*y) = rot (-a) → rot θ = rot (-a) ∧ y = 0) := by
  have ev := (local_direction θ 0).and ((local_direction θ a).and (local_direction θ (-a)))
  simp only [rot_zero] at ev
  obtain ⟨d,dp,H⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨d/4,by positivity,fun y hy => ?_⟩
  have p : 0 < d/4 := by positivity
  have l : dist (d/4*y) 0 < d := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos p]
    nlinarith
  simpa only [mul_eq_zero,p.ne',false_or] using H l

end Schottky
end KiwiLean.R406
