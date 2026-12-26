import KiwiLean.R406.RightQuadratic

/-! After removing finitely many real roots, the remaining tail is an exponential with controlled quadratic error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)


theorem linear_tail (n : ℕ) {M : ℝ} (pos : 0 < M)
    (hm : ∀ z, ‖z‖ = 2 * G.roots n → ‖G.f z‖ ≤ ‖G.f 0‖ * Real.exp M) :
    ∃ c : ℂ, ∀ z : ℂ, ‖z‖ < G.roots n/2 →
      ∃ w : ℂ, (G.tail n).f z = G.f 0 * exp (z*c + w) ∧
        ‖w‖ ≤ (16*M/(G.roots n)^2)*‖z‖^2 := by
  obtain ⟨L,h0,dL,e⟩ := disk_log (G.roots_pos n) (G.tail n).entire.differentiableOn
    (fun z hz h => (mem_ball_zero_iff.mp hz).not_ge ((G.tail n).lower z h))
  rw [G.tail_origin] at e
  have p := G.roots_pos n
  have B : MapsTo L (ball (0:ℂ) (G.roots n)) {z | z.re ≤ M} := by
    intro w hw
    have b := G.tail_bound n hm hw
    rw [e w hw,norm_mul,Complex.norm_exp] at b
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left b (norm_pos_iff.mpr G.origin))
  have b : MapsTo L (ball (0:ℂ) (G.roots n/2)) (closedBall 0 (2*M)) := by
    intro w hw
    have a := mem_ball_zero_iff.mp hw
    have s := mem_ball_zero_iff.mpr (show ‖w‖ < G.roots n by linarith)
    apply mem_closedBall_zero_iff.mpr
    exact (borelCaratheodory_zero pos dL B p s h0).trans
      ((div_le_iff₀ (by linarith : 0 < G.roots n - ‖w‖)).mpr (by nlinarith))
  refine ⟨deriv L 0,fun z hz => ⟨L z - z*deriv L 0,?_,?_⟩⟩
  · rw [add_sub_cancel]
    exact e z (mem_ball_zero_iff.mpr (by linarith))
  have A := quadratic_error (half_pos p)
    (dL.mono (ball_subset_ball (half_lt_self p).le)) h0 b hz
  exact A.trans_eq (by field_simp;ring)

end PositiveRoots
end KiwiLean.R406
