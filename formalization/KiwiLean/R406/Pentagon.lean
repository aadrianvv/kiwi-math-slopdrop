import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The Sibuya–Cameron equation in the normalization of the three-ray problem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Real
open scoped ComplexConjugate

def α : ℝ := 2 * π / 5

def ω : ℂ := Complex.exp ((α : ℂ) * Complex.I)

def Pentagon (g : ℂ → ℂ) : Prop :=
  ∀ z, g (ω * z) * g (conj ω * z) = 1 - g z

lemma α_pos : 0 < α := by unfold α; positivity

lemma α_lt : α < π / 2 := by unfold α; linarith [pi_pos]

lemma α_sin : 0 < sin α := sin_pos_of_pos_of_lt_pi α_pos (by linarith [α_lt,pi_pos])

lemma α_cos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [α_pos,pi_pos], α_lt⟩

lemma α_cos_lt : cos α < 1 :=
  by simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) α_lt.le α_pos

@[simp] lemma re_ω : ω.re = cos α := by simp [ω, Complex.exp_re]

@[simp] lemma im_ω : ω.im = sin α := by simp [ω, Complex.exp_im]

@[simp] lemma norm_ω : ‖ω‖ = 1 := by simp [ω, Complex.norm_exp]

@[simp] lemma ω_mul_conj : ω * conj ω = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ω]
  simp

@[simp] lemma conj_mul_ω : conj ω * ω = 1 := by rw [mul_comm, ω_mul_conj]

lemma Pentagon.at_zero {g : ℂ → ℂ} (h : Pentagon g) : g 0 ^ 2 = 1 - g 0 := by
  simpa [sq] using h 0

lemma Pentagon.nonzero {g : ℂ → ℂ} (h : Pentagon g) : g 0 ≠ 0 := by
  intro e
  simpa [e] using h.at_zero

lemma Pentagon.at_rotate {g : ℂ → ℂ} (h : Pentagon g) (z : ℂ) :
    g (ω ^ 2 * z) * g z = 1 - g (ω * z) := by
  simpa [sq, ← mul_assoc] using h (ω * z)

lemma Pentagon.one_iff {g : ℂ → ℂ} (h : Pentagon g) (z : ℂ) :
    g z = 1 ↔ g (ω * z) = 0 ∨ g (conj ω * z) = 0 := by
  rw [← mul_eq_zero, h z, sub_eq_zero, eq_comm]

end KiwiLean.R406
