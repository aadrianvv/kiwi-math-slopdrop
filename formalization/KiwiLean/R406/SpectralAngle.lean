import KiwiLean.R406.RayOrders
import KiwiLean.R406.SpectralProducts

/-! Rotations give strict norm comparisons for genus-zero products whose
zeros are positive. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {f : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct f E)
include P

lemma circle (axis : ∀ z, f z=0 → ∃ x : ℝ, 0<x ∧ z=x)
    {z w : ℂ} (n : ‖z‖=‖w‖) (re : w.re<z.re) : ‖f z‖<‖f w‖ := by
  apply P.strict_circle n re
  intro e
  obtain ⟨x,p,rfl⟩ := axis _ e
  rw [Complex.norm_real,norm_eq_abs,abs_of_pos p] at n
  exact re.not_ge ((Complex.re_le_norm z).trans_eq n)

lemma circle_le {z w : ℂ} (n : ‖z‖=‖w‖) (re : w.re ≤ z.re) : ‖f z‖ ≤ ‖f w‖ := by
  have p := norm_pos_iff.mpr P.origin_ne
  rw [←div_le_div_iff_of_pos_right p,←norm_div,←norm_div]
  apply le_of_tendsto_of_tendsto (P.prod z).norm (P.prod w).norm
  filter_upwards with s
  rw [norm_prod,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have ep := P.pos i
  have en := Complex.ofReal_ne_zero.mpr ep.ne'
  have H (v : ℂ) : 1 - v / (E i:ℂ) = ((E i:ℂ)-v)/(E i:ℂ) := by
    rw [sub_div,div_self en]
  rw [H,H,norm_div,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have D := congrArg (·^2) n
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at D ⊢
  linarith [mul_le_mul_of_nonneg_left re ep.le]

end PositiveProduct

namespace SpectralData
lemma re_rot (t : ℝ) : (rot t).re = cos t := by simp [rot,Complex.exp_re]
lemma im_rot (t : ℝ) : (rot t).im = sin t := by simp [rot,Complex.exp_im]
lemma re_shift (t : ℝ) (z : ℂ) :
    (rot t * z).re = cos t * z.re - sin t * z.im := by
  rw [Complex.mul_re,re_rot,im_rot]

lemma real_negative {z : ℂ} (iz : z.im = 0)
    (nz : ∀ x : ℝ, 0 ≤ x → z ≠ ↑x) : ∃ t : ℝ, 0 < t ∧ z = -↑t := by
  have e : z = ↑z.re := Complex.ext rfl iz
  exact ⟨-z.re,neg_pos.mpr (lt_of_not_ge (fun h => nz _ h e)),by simpa using e⟩

end SpectralData
end KiwiLean.R406
