import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Rotating the translated quadrant by 3π/4 gives an open wedge
with angular cut ±3π/4. The principal 2/3-power maps it to Re > 0. -/
namespace KiwiLean.P5e.Wedge
open Real
noncomputable section

def p : ℝ := 2/3
def root (z : ℂ) := z ^ (p : ℂ)
def v (z : ℂ) := (root z).re
def margin (z : ℂ) := z.re + |z.im|

theorem p_pos : 0 < p := by norm_num [p]

theorem root_norm (z : ℂ) : ‖root z‖ = ‖z‖ ^ p := Complex.norm_cpow_real _ _

theorem angle_pos {z : ℂ} (hz : z ≠ 0) : 0 < v z ↔ |z.arg| < 3*π/4 := by
  have ha := Complex.abs_arg_le_pi z
  have he : |z.arg * p| = |z.arg| * p := by rw [abs_mul,abs_of_pos p_pos]
  have hb : |z.arg * p| ≤ π := by rw [he,p]; linarith [pi_pos]
  unfold v root
  rw [Complex.cpow_def_of_ne_zero hz,Complex.exp_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.log_im,mul_zero,zero_add,
    mul_pos_iff_of_pos_left (exp_pos _),← Real.cos_abs,← Real.cos_pi_div_two,
    Real.strictAntiOn_cos.lt_iff_gt
      (show π/2 ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩)
      (show |z.arg * p| ∈ Set.Icc (0:ℝ) π from ⟨abs_nonneg _,hb⟩),he,p]
  constructor <;> intro h <;> linarith

theorem angle_margin {z : ℂ} (hz : z ≠ 0) : |z.arg| < 3*π/4 ↔ 0 < margin z := by
  have hc : cos (3*π/4) = -(√2/2) := by
    rw [show 3*π/4 = π-π/4 by ring,cos_pi_sub,cos_pi_div_four]
  have hm := Real.strictAntiOn_cos.lt_iff_gt
    (show 3*π/4 ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩)
    (show |z.arg| ∈ Set.Icc (0:ℝ) π from ⟨abs_nonneg _,Complex.abs_arg_le_pi _⟩)
  rw [← hm,hc,Real.cos_abs,Complex.cos_arg hz,lt_div_iff₀ (norm_pos_iff.mpr hz)]
  have he : (√2/2 * ‖z‖)^2 = (z.re^2 + z.im^2)/2 := by
    rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [Complex.sq_norm_sub_sq_re z]
  have hs : 0 < √2/2 * ‖z‖ := mul_pos (by positivity) (norm_pos_iff.mpr hz)
  unfold margin
  rw [neg_mul]
  constructor
  · intro h
    by_contra! h'
    have h₁ : |z.im| ≤ -z.re := by linarith
    have h₂ : -z.re < √2/2 * ‖z‖ := by linarith
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have h₄ := pow_lt_pow_left₀ h₂ ((abs_nonneg _).trans h₁) (by decide : 2 ≠ 0)
    rw [sq_abs,neg_sq] at h₃
    rw [neg_sq] at h₄
    linarith only [he,h₃,h₄]
  · intro h
    by_contra! h'
    have h₁ : √2/2 * ‖z‖ ≤ -z.re := by linarith
    have h₂ : -z.re < |z.im| := by linarith
    have h₃ := pow_le_pow_left₀ hs.le h₁ 2
    have h₄ := pow_lt_pow_left₀ h₂ (hs.le.trans h₁) (by decide : 2 ≠ 0)
    rw [neg_sq] at h₃
    rw [sq_abs,neg_sq] at h₄
    linarith only [he,h₃,h₄]

theorem v_pos (z : ℂ) : 0 < v z ↔ 0 < margin z := by
  by_cases hz : z = 0
  · subst z
    simp [margin,v,root,Complex.zero_cpow (Complex.ofReal_ne_zero.mpr p_pos.ne')]
  exact (angle_pos hz).trans (angle_margin hz)

theorem slit {z : ℂ} (hz : 0 < margin z) : z ∈ Complex.slitPlane := by
  by_cases h : z.im = 0
  · left
    simpa [margin,h] using hz
  · exact Or.inr h

theorem root_diff {z : ℂ} (hz : 0 < margin z) : DifferentiableAt ℂ root z :=
  differentiableAt_id.cpow_const (slit hz)

#print axioms v_pos
#print axioms root_diff
end
end KiwiLean.P5e.Wedge