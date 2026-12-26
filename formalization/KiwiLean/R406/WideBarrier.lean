import KiwiLean.R406.WideFrame
import KiwiLean.R406.WideRectangle
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Apply the harmonic barrier to a holomorphic product whose norm is symmetric across the real axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


def mass (F : ℂ → ℂ) (z : ℂ) := ‖F z‖ * ‖F (conj z)‖

theorem mass_conj (F : ℂ → ℂ) (z : ℂ) : mass F (conj z) = mass F z := by
  simp [mass,mul_comm]

def poly (A B D : ℝ) (z : ℂ) := (A:ℂ) + B*z + D*z^2

theorem poly_re (A B D : ℝ) (z : ℂ) : (poly A B D z).re = roof A B D z.re z.im := by
  simp [poly,roof,pow_two]

theorem barrier {A B D L ε b : ℝ} {F : ℂ → ℂ} (d : Differentiable ℂ F) (bl : b ≤ 1)
    (side : ∀ z : ℂ, |z.re| = 1 → |z.im| ≤ b →
      mass F z ≤ exp (L * (roof A B D z.re z.im - ε)))
    (lid : ∀ z : ℂ, |z.re| ≤ 1 → |z.im| = b →
      mass F z ≤ exp (L * (roof A B D z.re z.im - ε)))
    {z : ℂ} (x : |z.re| < 1) (y : |z.im| < b) :
    mass F z ≤ exp (L * (roof A B D z.re z.im - ε)) := by
  let G := fun z => F z * conj (F (conj z)) / Complex.exp (↑L * (poly A B D z - ε))
  have dg : Differentiable ℂ G := by
    have e : Differentiable ℂ (fun z => conj (F (conj z))) :=
      fun z => differentiableAt_conj_conj_iff.mpr (d _)
    exact (d.mul e).div (by unfold poly;fun_prop) (fun _ => Complex.exp_ne_zero _)
  have e (w : ℂ) : ‖G w‖ ≤ 1 ↔ mass F w ≤ exp (L * (roof A B D w.re w.im - ε)) := by
    simp only [G,norm_div,norm_mul,Complex.norm_conj,Complex.norm_exp,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,poly_re,zero_mul,sub_zero,
      div_le_iff₀ (exp_pos _),one_mul,mass]
  exact (e z).mp (rectangle dg bl (fun w l r => (e w).mpr (side w l r))
    (fun w l r => (e w).mpr (lid w l r)) x y)

end Wide
end KiwiLean.R406
