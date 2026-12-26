import KiwiLean.R406.SpectralData

/-! Eremenko's second functional equation, at a root. Taking norms
eliminates all the unit phase factors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData

def D (a : ℝ) (C : ℂ → ℂ) (z : ℂ) := C (rot (-a)*z)*C (rot a*z)-1

lemma inv_rot (x : ℝ) : rot x * rot (-x) = 1 := by rw [←rot_add,add_neg_cancel,rot_zero]
lemma rot_inv (x : ℝ) : rot (-x) * rot x = 1 := by rw [mul_comm,inv_rot]

variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma d_entire : Differentiable ℂ (D a C) :=
  ((S.diff.comp (differentiable_id.const_mul _)).mul
    (S.diff.comp (differentiable_id.const_mul _))).sub_const _

lemma coeff {z : ℂ} (h : D a C z = 0) :
    ‖f (rot (-(3*a))*z)‖ = ‖C (rot (-a)*z)‖ * ‖f (rot (3*a)*z)‖ := by
  have E := S.equation (rot (-a)*z)
  have F := S.equation (rot a*z)
  simp only [← mul_assoc,←rot_add,
    show 2*a + -a = a by ring,show -(2*a) + -a = -(3*a) by ring] at E
  simp only [← mul_assoc,←rot_add,
    show 2*a + a = 3*a by ring,show -(2*a) + a = -a by ring] at F
  have K : rot (-δ)^2*f (rot (-(3*a))*z) + C (rot (-a)*z)*rot δ*f (rot (3*a)*z) = 0 := by
    unfold D at h
    linear_combination rot (-δ) * E + C (rot (-a)*z) * F +
      f (rot a*z) * h - f (rot a*z) * inv_rot δ
  have Q := congrArg norm (eq_neg_of_add_eq_zero_left K)
  simpa only [norm_neg,norm_mul,norm_pow,norm_rot,one_pow,mul_one,one_mul] using Q

end SpectralData
end KiwiLean.R406
