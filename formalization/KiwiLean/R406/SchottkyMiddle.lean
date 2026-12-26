import KiwiLean.R406.SchottkyBand

/-! A finite exponential bound in logarithmic coordinates near an exceptional ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


theorem Band.middle {F : ℂ → ℂ} (h : Band F) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, |y| ≤ 1/2 →
      cost F (x + anchor y) ≤ B * Real.exp (speed*x) := by
  obtain ⟨B,bp,H⟩ := h.post (show |(3:ℝ)/2| = 3/2 by norm_num)
  obtain ⟨C,cp,J⟩ := h.post (show |(-3:ℝ)/2| = 3/2 by norm_num)
  obtain ⟨K,kp,U⟩ := crossing
  refine ⟨K*(B+C),by positivity,fun x xp y hy => ?_⟩
  let G := fun z : ℂ => F (x+z)
  have d : DifferentiableOn ℂ G (ball 0 4) := by
    have := h.diff
    unfold G
    fun_prop
  have m (z : ℂ) (hz : z ∈ ball (0:ℂ) 4) : (x:ℂ)+z ∈ Scaling.strip 4 := by
    simpa [Scaling.strip] using ((abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
  have b := U G d (fun z hz => h.nz _ (m z hz))
    (fun z hz nz => h.no _ (m z hz) (by simpa using nz))
    (anchor y) (by rwa [anchor_norm])
  rw [mul_assoc,add_mul B]
  exact b.trans (mul_le_mul_of_nonneg_left (add_le_add (H x xp) (J x xp)) kp.le)

theorem Band.growth {F : ℂ → ℂ} (h : Band F) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, |y| ≤ 1/2 →
      1 + ‖F (x + anchor y)‖ ≤ Real.exp (B * Real.exp (speed*x)) := by
  obtain ⟨B,bp,H⟩ := h.middle
  have p := Real.two_pi_pos
  refine ⟨1+B*(2*Real.pi),by positivity,fun x xp y hy => ?_⟩
  let z := (x:ℂ) + anchor y
  let D := B * Real.exp (speed*x) * (2*Real.pi)
  have dn : 0 ≤ D := by unfold D;positivity
  have a : ‖F z‖ ≤ Real.exp D := by
    have nz : 0 < ‖F z‖ := norm_pos_iff.mpr (h.nz _ (by
      change |z.im| < 4
      simp only [z,add_im,ofReal_im,zero_add,anchor_im]
      linarith))
    apply (Real.log_le_iff_le_exp nz).mp
    unfold D
    apply (div_le_iff₀ p).mp
    exact (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans (H x xp y hy))
  apply le_trans (b := Real.exp (1+D))
  · rw [Real.exp_add]
    have b := Real.add_one_le_exp 1
    change 1 + ‖F z‖ ≤ _
    nlinarith [Real.one_le_exp dn]
  apply Real.exp_le_exp.mpr
  rw [add_mul,one_mul,mul_right_comm B]
  exact add_le_add (Real.one_le_exp (mul_nonneg speed_pos.le xp)) le_rfl

end Schottky
end KiwiLean.R406
