import KiwiLean.R406.OrderTail
import KiwiLean.R406.Twins

/-! Any ray strictly within an eventually omitted sector has the same
growth bound as the central ray. The negative real ray is the one used
in the transfer theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Schottky

theorem shifted_central {g : ℂ → ℂ} {ρ a b c T : ℝ} (p : 0 < ρ) (e : ρ*a = π/2)
    (cp : ρ < c) (offset : |b| < a) (d : Differentiable ℂ g)
    (h : ∀ z : ℂ, |z.im-b| < a → T ≤ z.re →
      g (-Complex.exp z) ≠ 0 ∧ g (-Complex.exp z) ≠ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in atTop,
      |log ‖g (-(exp x:ℂ))‖| ≤ B * exp (c*x) := by
  let F (z : ℂ) := g (-Complex.exp (slide b z))
  have D : Differentiable ℂ F := d.comp (slide_diff _).cexp.neg
  have H (z : ℂ) (hz : z ∈ strip a) (tz : T ≤ z.re) : F z ≠ 0 ∧ F z ≠ 1 := by
    exact h _ (by rwa [slide_im,add_sub_cancel_right]) (by simpa [slide] using tz)
  obtain ⟨B,bp,hB⟩ := tail_growth p e cp D H
  obtain ⟨r,br,ra⟩ := exists_between offset
  have rp := (abs_nonneg _).trans_lt br
  let w := -(b:ℂ)*Complex.I
  have E : ‖w‖ = |b| := by simp [w]
  let P := (r+‖w‖)/(r-‖w‖)
  have wp : ‖w‖ < r := E.trans_lt br
  have pp : 0 < P := div_pos (add_pos_of_pos_of_nonneg rp (norm_nonneg _)) (sub_pos.mpr wp)
  let A := max (loss r a) (P*B)
  have ap : 0 < A := (mul_pos pp bp).trans_le (le_max_right _ _)
  refine ⟨A*(2*π),mul_pos ap two_pi_pos,?_⟩
  filter_upwards [hB,eventually_ge_atTop (T+a),eventually_ge_atTop 0] with x hx tx xp
  let f (z : ℂ) := F (x+z)
  have df : DifferentiableOn ℂ f (ball 0 a) :=
    D.comp_differentiableOn (differentiableOn_const _ |>.add differentiableOn_id)
  have ne (z : ℂ) (hz : z ∈ ball (0:ℂ) a) : f z ≠ 0 ∧ f z ≠ 1 := by
    have Z := mem_ball_zero_iff.mp hz
    apply H
    · change |((x:ℂ)+z).im| < a
      rw [Complex.add_im,Complex.ofReal_im,zero_add]
      exact (Complex.abs_im_le_norm z).trans_lt Z
    rw [Complex.add_re,Complex.ofReal_re]
    linarith [Complex.abs_re_le_norm z,neg_le_abs z.re]
  have K := sharp rp ra df ne wp
  have v : f w = g (-(exp x:ℂ)) := by simp [f,F,w,slide,Complex.ofReal_exp]
  have U : |height (f w)| ≤ A*exp (c*x) := by
    apply K.trans
    have cx := p.trans cp
    apply max_le
    · exact (le_max_left _ _).trans (le_mul_of_one_le_right ap.le (one_le_exp (by positivity)))
    rw [show f 0 = F x by simp [f]]
    exact (mul_le_mul_of_nonneg_left hx pp.le).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  rw [v,height,abs_div,abs_of_pos two_pi_pos,div_le_iff₀ two_pi_pos] at U
  rwa [mul_right_comm] at U

end Schottky
end KiwiLean.R406
