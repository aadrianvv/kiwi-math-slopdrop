import KiwiLean.R398.ArmResidue

/-!
# Uniform vertical control of the reciprocal cosine

For |Im s| ≥ 3 in the working strip, the argument of the cosine has
imaginary part of modulus at least two. The reverse triangle inequality
for its two exponentials gives a bound independent of Re s.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex
open scoped Real
noncomputable section

theorem root_imaginary (z : ℂ) : ‖z‖ = z.re + 2*z.sqrt.im^2 := by
  have n : ‖z.sqrt‖ ^ 2 = ‖z‖ := by rw [← norm_pow,root_sq]
  have r : z.sqrt.re * z.sqrt.re - z.sqrt.im * z.sqrt.im = z.re := by
    rw [← mul_re,← pow_two,root_sq]
  rw [Complex.sq_norm,normSq_apply] at n
  linarith

theorem argument_large {s : ℂ} (lo : -1 ≤ s.re) (high : 3 ≤ |s.im|) :
    2 ≤ |((π:ℂ) * (radicand s).sqrt).im| := by
  have w := abs_im_le_norm (radicand s)
  rw [radicand_im,root_imaginary,radicand_re,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 4/3)]
    at w
  have root : 1 ≤ |(radicand s).sqrt.im| := by
    by_contra! h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    nlinarith
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos Real.pi_pos]
  exact (by simpa using mul_le_mul Real.two_le_pi root zero_le_one Real.pi_pos.le)

theorem cos_high_pos {z : ℂ} (h : 2 ≤ z.im) : 1 ≤ ‖2 * cos z‖ := by
  have step := norm_sub_norm_le (exp (-z * I)) (-exp (z * I))
  rw [norm_neg,norm_exp,norm_exp,mul_I_re,mul_I_re,neg_im,neg_neg,sub_neg_eq_add,add_comm
    (exp (-z * I))] at step
  have small : Real.exp (-z.im) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Complex.cos,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  linarith only [step,small,h,Real.add_one_le_exp z.im]

theorem cos_high {z : ℂ} (h : 2 ≤ |z.im|) : 1 ≤ ‖2 * cos z‖ := by
  rcases le_abs.mp h with l|r
  · exact cos_high_pos l
  · rw [← cos_neg]
    exact cos_high_pos (by rw [neg_im];linarith)

theorem transform_high {s : ℂ} (lo : -1 ≤ s.re) (high : 3 ≤ |s.im|) :
    ‖transform s‖ ≤ 1 := by
  rw [transform,norm_inv]
  exact inv_le_one_of_one_le₀ (cos_high (argument_large lo high))

end
end KiwiLean.R398.Arm.Transform
