import KiwiLean.R406.VorosReal
import KiwiLean.R406.VorosLevel
import KiwiLean.R406.VorosVelocity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The rotated sum has exactly the prescribed simple zeros on the nonnegative axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Fold
namespace Solution
variable {θ δ : ℝ} {E : ℕ → ℝ} (s : Solution (arc θ) δ E) (p : 0 < sin θ)
include s p


omit p in
theorem numerator_entire : Differentiable ℂ (numerator θ δ E) := by
  have := canonical_entire s.pos s.sum
  unfold numerator
  fun_prop

theorem lower_ne (t : ℝ) : canonical E (rot (-θ)*t) ≠ 0 := by
  intro h
  obtain ⟨i,e⟩ := canonical_root s.pos s.sum h
  have a : (rot (-θ)).im = -sin θ := by
    rw [rot,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      mul_one,zero_mul,zero_add,add_zero,sin_neg]
  have b := congrArg Complex.im e
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im,
    mul_zero,zero_add,a] at b
  have d := (mul_eq_zero.mp b).resolve_left (neg_ne_zero.mpr p.ne')
  rw [d,Complex.ofReal_zero,mul_zero] at e
  exact Complex.ofReal_ne_zero.mpr (s.pos i).ne' e.symm

theorem numerator_zero {t : ℝ} (tp : 0 ≤ t) (dl : δ ≤ π/5) :
    numerator θ δ E t = 0 ↔ ∃ n, t = E n := by
  rw [s.real_value p,Complex.ofReal_eq_zero,mul_eq_zero,
    or_iff_right (mul_pos (by norm_num : (0:ℝ)<2) (norm_pos_iff.mpr (s.lower_ne p t))).ne',
    s.level p tp dl]

end Solution
end Voros
end KiwiLean.R406
