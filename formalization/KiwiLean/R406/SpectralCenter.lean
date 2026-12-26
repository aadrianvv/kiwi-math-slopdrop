import KiwiLean.R406.SchottkyChart

/-! A bounded real part on the strip gives the sharp exponential
bound along the center and on a fixed parallel line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling Schottky

namespace SpectralData

variable {F : ℂ → ℂ}

lemma strip_center (d : DifferentiableOn ℂ F (strip α))
    (h : ∀ z ∈ strip α, (F z).re ≤ 1) (x : ℝ) (xp : 0 ≤ x) :
    ‖F x‖ ≤ (1+‖F 0‖) * exp (5/4*x) := by
  rcases xp.eq_or_lt with u|u
  · subst x
    simp
  let ρ := (5/4:ℝ)
  have p : 0 < ρ := by unfold ρ;norm_num
  have t := mul_pos p u
  have M := stripMap_mem p (by unfold α ρ;ring : ρ*α = π/2) 0
  let r := step (ρ*x)
  obtain ⟨rp,rl⟩ := step_bounds t
  have m : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    rwa [mem_ball_zero_iff,Complex.norm_real,norm_eq_abs,abs_of_pos rp]
  have K := Complex.borelCaratheodory one_pos (d.comp (stripMap_diff _ _) M)
    (fun z hz => h _ (M hz)) one_pos m
  have E : stripMap ρ 0 (r:ℂ) = x := by
    have a : cayley (r:ℂ) = Complex.exp ((ρ*x:ℝ):ℂ) := by
      rw [←Complex.ofReal_exp,←step_price t]
      simp [cayley,r]
    rw [stripMap,a,Complex.log_exp (by simp [pi_pos]) (by simp [pi_pos.le]),
      Complex.ofReal_mul,Complex.ofReal_zero,zero_add,mul_comm,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  rw [Function.comp_apply,Function.comp_apply,E,stripMap_zero,Complex.ofReal_zero,
    Complex.norm_real,norm_eq_abs,abs_of_pos rp] at K
  apply K.trans
  change _ ≤ (1+‖F 0‖) * exp (ρ*x)
  rw [←step_price t,←add_div,←mul_div_assoc,div_le_div_iff_of_pos_right (sub_pos.mpr rl)]
  linarith

lemma strip_tilt (d : DifferentiableOn ℂ F (strip α))
    (h : ∀ z ∈ strip α, (F z).re ≤ 1) (x : ℝ) (xp : 0 ≤ x) :
    ‖F (x+↑(π/5)*Complex.I)‖ ≤ (5+3*‖F 0‖)*exp (5/4*x) := by
  let w := ↑(π/5) * Complex.I
  have wnorm : ‖w‖ = π/5 := by simp [w]
  have p : w ∈ ball (0:ℂ) α := by
    rw [mem_ball_zero_iff,wnorm,α];linarith [pi_pos]
  have M : MapsTo (fun z : ℂ => ↑x+z) (ball 0 α) (strip α) := by
    intro z hz
    change |((x:ℂ)+z).im| < α
    rw [Complex.add_im,Complex.ofReal_im,zero_add]
    exact (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  have K := Complex.borelCaratheodory one_pos
    (d.comp (differentiableOn_id.const_add _) M) (fun z hz => h _ (M hz)) α_pos p
  simp only [Function.comp_apply,id_eq,add_zero,wnorm] at K
  apply K.trans
  have ep : 1 ≤ exp (5/4*x) := one_le_exp (by positivity)
  have B := strip_center d h x xp
  rw [α,←add_div,div_le_iff₀ (by linarith [pi_pos] : 0 < 2*π/5 - π/5)]
  linarith [mul_le_mul_of_nonneg_right B pi_pos.le,mul_le_mul_of_nonneg_right ep pi_pos.le]

end SpectralData
end KiwiLean.R406
