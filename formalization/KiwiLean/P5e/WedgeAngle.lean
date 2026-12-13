import KiwiLean.P5e.ConeRoot

/-! Exact angular coordinate for a planar cone after whitening.
The excluded closed wedge has bisector −1. Its angular opening is α.
The positive harmonic test has degree π / (2π − α). -/
namespace KiwiLean.P5e.Wedge
open Real
noncomputable section

structure Aperture where
  α : ℝ
  pos : 0 < α
  small : α < π

namespace Aperture
variable (a : Aperture)

def degree : ℝ := π / (2*π-a.α)

def sector : Set ℂ := {z | z.re ≤ -cos (a.α/2) * ‖z‖}

def test (z : ℂ) : ℂ := z ^ (a.degree : ℂ)

theorem degree_range : 1/2 < a.degree ∧ a.degree < 1 := by
  have hd : 0 < 2*π-a.α := by linarith only [a.small,pi_pos]
  rw [degree,lt_div_iff₀ hd,div_lt_one hd]
  exact ⟨by linarith only [a.pos],by linarith only [a.small]⟩

theorem degree_identity : (π-a.α/2)*a.degree = π/2 := by
  have hd : 0 < 2*π-a.α := by linarith only [a.small,pi_pos]
  unfold degree
  rw [← mul_div_assoc,div_eq_iff hd.ne']
  ring

theorem exterior_iff {z : ℂ} (hz : z ≠ 0) :
    z ∉ a.sector ↔ |z.arg| < π-a.α/2 := by
  have hh : π-a.α/2 ∈ Set.Icc (0:ℝ) π :=
    ⟨by linarith only [a.small,pi_pos],by linarith only [a.pos]⟩
  have hm := Real.strictAntiOn_cos.lt_iff_gt hh
    (show |z.arg| ∈ Set.Icc (0:ℝ) π from ⟨abs_nonneg _,Complex.abs_arg_le_pi _⟩)
  rw [← hm,cos_pi_sub,Real.cos_abs,Complex.cos_arg hz,lt_div_iff₀ (norm_pos_iff.mpr hz)]
  change (¬ z.re ≤ -cos (a.α/2) * ‖z‖) ↔ -cos (a.α/2) * ‖z‖ < z.re
  exact not_le

theorem test_pos (z : ℂ) : 0 < (a.test z).re ↔ z ∉ a.sector := by
  have hp : 0 < a.degree := lt_trans (by norm_num) a.degree_range.1
  by_cases hz : z = 0
  · subst z
    simp [sector,test,Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne')]
  have he : |z.arg * a.degree| = |z.arg| * a.degree := by rw [abs_mul,abs_of_pos hp]
  have hb : |z.arg * a.degree| ≤ π := by
    rw [he]
    exact (mul_le_of_le_one_right (abs_nonneg _) a.degree_range.2.le).trans
      (Complex.abs_arg_le_pi _)
  rw [a.exterior_iff hz,test,Complex.cpow_def_of_ne_zero hz,Complex.exp_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.log_im,mul_zero,zero_add,
    mul_pos_iff_of_pos_left (exp_pos _),← Real.cos_abs,← Real.cos_pi_div_two,
    Real.strictAntiOn_cos.lt_iff_gt
      (show π/2 ∈ Set.Icc (0:ℝ) π from ⟨by positivity,by linarith [pi_pos]⟩)
      (show |z.arg * a.degree| ∈ Set.Icc (0:ℝ) π from ⟨abs_nonneg _,hb⟩),
    he,← a.degree_identity,mul_lt_mul_iff_left₀ hp]

theorem test_diff {z : ℂ} (hz : z ∉ a.sector) : DifferentiableAt ℂ a.test z := by
  refine differentiableAt_id.cpow_const ?_
  rcases ne_or_eq z.im 0 with hi|hi
  · exact Or.inr hi
  left
  by_contra! h
  change z.re ≤ 0 at h
  apply hz
  have he : ‖z‖ = -z.re := by
    have hh : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hi)
    calc
      ‖z‖ = ‖(z.re:ℂ)‖ := congrArg norm hh
      _ = -z.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos h]
  change z.re ≤ -cos (a.α/2) * ‖z‖
  have ht := mul_le_mul_of_nonneg_right (cos_le_one (a.α/2)) (norm_nonneg z)
  linarith only [ht,he]

theorem test_norm (z : ℂ) : ‖a.test z‖ = ‖z‖ ^ a.degree := Complex.norm_cpow_real _ _

theorem degree_quadrant (ha : a.α = π/2) : a.degree = p := by
  have he := a.degree_identity
  rw [ha] at he
  apply mul_left_cancel₀ (show (3:ℝ)*π ≠ 0 by positivity)
  unfold p
  linarith only [he]

#print axioms test_pos
#print axioms test_diff
#print axioms degree_quadrant
end Aperture
end
end KiwiLean.P5e.Wedge
