import KiwiLean.R406.SpectralNonconstant
import KiwiLean.R406.SpectralAngle
import KiwiLean.R406.SpectralFinite

/-! Eremenko's transfer coefficient has strictly negative zeros, of which
there are infinitely many. A finite zero set would force the coefficient
to be constant, as it is bounded on the negative axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma c_root (z : ℂ) (h : C z = 0) : ∃ t : ℝ, 0 < t ∧ z = -↑t := by
  obtain ⟨E,P⟩ := S.prod
  apply real_negative _ (fun x p e => S.omitRay x p (e ▸ h))
  have D := S.equation z
  rw [h,zero_mul] at D
  have B := congrArg norm (eq_neg_of_add_eq_zero_left D)
  simp only [norm_neg,norm_mul,norm_rot,one_mul] at B
  have n : ‖rot (2*a)*z‖ = ‖rot (-(2*a))*z‖ := by simp
  have q : (rot (2*a)*z).re = (rot (-(2*a))*z).re := by
    rcases lt_trichotomy (rot (2*a)*z).re (rot (-(2*a))*z).re with q|q|q
    · exact ((P.circle S.positive n.symm q).ne B.symm).elim
    · exact q
    exact ((P.circle S.positive n q).ne B).elim
  rw [re_shift,re_shift,cos_neg,sin_neg,neg_mul] at q
  exact (mul_eq_zero.mp (show sin (2*a)*z.im = 0 by linarith)).resolve_left
    (sin_pos_of_pos_of_lt_pi (by linarith [S.ap]) (by linarith [S.al])).ne'

lemma c_bound (x : ℝ) (xp : 0 ≤ x) : ‖C (-↑x)‖ ≤ 2 := by
  obtain ⟨E,P⟩ := S.prod
  have n : f (-↑x) ≠ 0 := by
    intro q
    obtain ⟨t,tp,e⟩ := S.positive _ q
    have H := congrArg Complex.re e
    simp only [Complex.neg_re,Complex.ofReal_re] at H
    linarith
  have B (b : ℝ) : ‖f (rot b*(-↑x))‖ ≤ ‖f (-↑x)‖ := by
    apply P.circle_le (by simp)
    simp only [re_shift,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
    linarith [mul_le_mul_of_nonneg_right (cos_le_one b) xp]
  rw [←mul_le_mul_iff_left₀ (norm_pos_iff.mpr n),←norm_mul,←S.equation]
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_rot,one_mul]
  linarith [B (2*a),B (-(2*a))]

theorem negative :
    (∀ z, C z = 0 → ∃ t : ℝ, 0<t ∧ z = -↑t) ∧ Set.Infinite {z | C z = 0} ∧ MinimalType C := by
  refine ⟨S.c_root,?_,S.minimal⟩
  intro fin
  have n := norm_pos_iff.mp (zero_lt_one.trans S.c_big)
  have D := (MinimalType.test fin S.minimal S.diff n (fun _ q => q)).1.resolve_left S.nonconstant
  obtain ⟨x,p,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (D.eventually (eventually_gt_atTop 2))).exists
  exact h.not_ge (S.c_bound x p)

#print axioms negative
end SpectralData
end KiwiLean.R406
