import KiwiLean.R406.SpectralCProduct
import KiwiLean.R406.SpectralCoeff

/-! Eremenko's angular comparison for the second transfer function. The
argument works in either open half-plane, including at the endpoint
where the two triple rotations coincide. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma c_acute : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨by linarith [S.ap,pi_pos],S.al⟩

lemma d_omit (x : ℝ) (xp : 0 ≤ x) : D a C x ≠ 0 := by
  intro e
  have K := congrArg norm (sub_eq_zero.mp e)
  rw [norm_mul,norm_one] at K
  have H := S.c_angle S.c_acute.le xp
  have B := S.c_angle (b := -a) (by rw [cos_neg];exact S.c_acute.le) xp
  exact (H.trans (lt_mul_of_one_lt_left (zero_lt_one.trans H) B)).ne K.symm

lemma exclude {z : ℂ} {b : ℝ} (p : 0 < sin b * z.im) (t : 0 ≤ sin (3*b) * z.im)
    (prod : ‖C (rot (-b)*z)‖ * ‖C (rot b*z)‖ = 1)
    (eq : ‖f (rot (-(3*b))*z)‖ = ‖C (rot (-b)*z)‖ * ‖f (rot (3*b)*z)‖) : False := by
  obtain ⟨_,P⟩ := S.c_prod
  have K : ‖C (rot b*z)‖ < ‖C (rot (-b)*z)‖ := by
    have d : (-(rot (-b)*z)).re < (-(rot b*z)).re := by
      rw [Complex.neg_re,Complex.neg_re,re_shift,re_shift,cos_neg,sin_neg,neg_mul]
      linarith
    simpa only [neg_neg] using P.circle S.c_neg (by simp) d
  have U : 1 < ‖C (rot (-b)*z)‖ := by
    by_contra! h
    have Q := mul_le_of_le_one_left (norm_nonneg (C (rot b*z))) h
    linarith
  obtain ⟨_,Q⟩ := S.prod
  have H : ‖f (rot (-(3*b))*z)‖ ≤ ‖f (rot (3*b)*z)‖ := by
    apply Q.circle_le (by simp)
    rw [re_shift,re_shift,cos_neg,sin_neg,neg_mul]
    linarith
  have N : f (rot (3*b)*z) ≠ 0 := by
    intro e
    obtain ⟨x,xp,hx⟩ := S.positive _ e
    have I := congrArg Complex.im (congrArg (rot (-(3*b)) * ·) hx)
    simp only [← mul_assoc,rot_inv,one_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,im_rot,sin_neg] at I
    have nz : z.im ≠ 0 := right_ne_zero_of_mul p.ne'
    linarith [congrArg (· * z.im) I,mul_nonneg t xp.le,sq_pos_of_ne_zero nz]
  rw [eq] at H
  exact H.not_gt (lt_mul_of_one_lt_left (norm_pos_iff.mpr N) U)

lemma d_root (gap : a ≤ π/3) (z : ℂ) (h : D a C z = 0) :
    ∃ t : ℝ, 0 < t ∧ z = -↑t := by
  apply real_negative _ (fun x p e => S.d_omit x p (e ▸ h))
  have p := sin_pos_of_pos_of_lt_pi S.ap (by linarith [S.al,pi_pos])
  have t := sin_nonneg_of_nonneg_of_le_pi (by linarith [S.ap] : 0 ≤ 3*a) (by linarith)
  have K := congrArg norm (sub_eq_zero.mp h)
  rw [norm_mul,norm_one] at K
  have H := S.coeff h
  rcases lt_trichotomy 0 z.im with q|q|q
  · exact (S.exclude (mul_pos p q) (mul_nonneg t q.le) K H).elim
  · exact q.symm
  have u : 0 < sin (-a) * z.im := by rw [sin_neg];exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr p) q
  have v : 0 ≤ sin (3*(-a)) * z.im := by
    rw [mul_neg,sin_neg]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr t) q.le
  apply False.elim
  apply S.exclude u v
  · rw [neg_neg,mul_comm,K]
  rw [neg_neg,mul_neg,neg_neg,H,←mul_assoc,mul_comm _ ‖C (rot (-a)*z)‖,K,one_mul]

end SpectralData
end KiwiLean.R406
