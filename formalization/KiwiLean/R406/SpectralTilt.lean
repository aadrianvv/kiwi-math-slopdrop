import KiwiLean.R406.SpectralDefect
import KiwiLean.R406.SpectralNegative

/-! A fivefold orbit hitting the negative axis. In cyclic order the
five moduli are A, B, D, B, A with A ≤ B ≤ D. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData

variable {f C : ℂ → ℂ} (S : SpectralData α (π/5) f C)
include S

lemma equal_angles (x r : ℝ) :
    ‖f (rot (-x)*↑r)‖ = ‖f (rot x*↑r)‖ := by
  obtain ⟨_,P⟩ := S.prod
  have E : (rot (-x)*↑r).re = (rot x*↑r).re := by
    simp [re_rot]
  exact le_antisymm (P.circle_le (by simp) E.ge) (P.circle_le (by simp) E.le)

lemma tilted (r : ℝ) (rp : 0 ≤ r) :
    let z := rot (π/5)*↑r
    let A := ‖f z‖
    let B := ‖f (rot (3*π/5)*↑r)‖
    let D := ‖f (rot (2*α)*z)‖
    ‖f (rot α*z)‖ = B ∧ ‖f (rot (-α)*z)‖ = A ∧ ‖f (rot (-(2*α))*z)‖ = B ∧
    A ≤ B ∧ B ≤ D := by
  obtain ⟨_,P⟩ := S.prod
  dsimp only
  constructor
  · rw [←mul_assoc,←rot_add,show α+π/5 = 3*π/5 by unfold α;ring]
  constructor
  · rw [←mul_assoc,←rot_add,show -α+π/5 = -(π/5) by unfold α;ring,S.equal_angles]
  constructor
  · rw [←mul_assoc,←rot_add,show -(2*α)+π/5 = -(3*π/5) by unfold α;ring,S.equal_angles]
  constructor
  · apply P.circle_le (by simp)
    simp only [re_shift,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply mul_le_mul_of_nonneg_right _ rp
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [←mul_assoc,←rot_add,show 2*α+π/5 = π by unfold α;ring]
  apply P.circle_le (by simp)
  simp only [re_shift,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply mul_le_mul_of_nonneg_right _ rp
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by linarith [pi_pos])

lemma transfer_estimate (z : ℂ) :
    ‖C z‖ * ‖f z‖ ≤ ‖f (rot (2*α)*z)‖ + ‖f (rot (-(2*α))*z)‖ := by
  rw [←norm_mul,←S.equation]
  apply (norm_add_le ..).trans
  simp

lemma transfer_orbit (r : ℝ) (rp : 0 ≤ r) :
    let z := rot (π/5)*↑r
    let A := ‖f z‖
    let B := ‖f (rot (3*π/5)*↑r)‖
    let D := ‖f (rot (2*α)*z)‖
    ‖C z‖ * A ≤ 2*D ∧ ‖C (rot α*z)‖ * B ≤ 2*B ∧ ‖C (rot (-α)*z)‖ * A ≤ 2*D := by
  let z := rot (π/5)*↑r
  obtain ⟨e,g,h,ab,bd⟩ := S.tilted r rp
  have L := S.transfer_estimate z
  have M := S.transfer_estimate (rot α*z)
  have N := S.transfer_estimate (rot (-α)*z)
  rw [←mul_assoc (rot (2*α)),←mul_assoc (rot (-(2*α))),←rot_add,←rot_add (-(2*α)),
    show 2*α+α=3*α by ring,third,show -(2*α)+α = -α by ring] at M
  rw [←mul_assoc (rot (2*α)),←mul_assoc (rot (-(2*α))),←rot_add,←rot_add (-(2*α)),
    show 2*α+ -α=α by ring,show -(2*α)+ -α = -(3*α) by ring,neg_third] at N
  unfold z at L M N
  rw [e,g,h] at M
  rw [e,g] at N
  rw [h] at L
  exact ⟨by linarith,by linarith,by linarith⟩

end SpectralData
end KiwiLean.R406
