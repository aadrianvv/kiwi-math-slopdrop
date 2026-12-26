import KiwiLean.R406.VorosArc
import KiwiLean.R406.FactorProduct

/-! Multiplicative phase of the product on the lower ray at any angle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Voros

private def Polar (z : ℂ) (t : ℝ) : Prop := z = (‖z‖ : ℂ) * exp ((t:ℂ) * I)

private theorem Polar.mul {z w : ℂ} {s t : ℝ} (hz : Polar z s) (hw : Polar w t) :
    Polar (z*w) (s+t) := by
  unfold Polar at *
  rw [norm_mul,ofReal_mul,ofReal_add,add_mul,exp_add]
  exact (congrArg₂ (· * ·) hz hw).trans (by ring)

private theorem polar_arctan (x : ℝ) : Polar (1 + x * I) (Real.arctan x) := by
  have n : ‖1 + x * I‖ = Real.sqrt (1 + x^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp [sq]
  have p : 0 < Real.sqrt (1+x^2) := by positivity
  unfold Polar
  rw [n, Complex.exp_mul_I,←ofReal_cos,←ofReal_sin,Real.cos_arctan,Real.sin_arctan,
    ofReal_div,ofReal_div,ofReal_one]
  field_simp [ofReal_ne_zero.mpr p.ne']

open scoped ComplexConjugate

theorem single_polar {θ : ℝ} (p : 0 < Real.sin θ) (v : ℝ) : 1 - conj (rot θ) * v =
    ↑‖1 - conj (rot θ) * v‖ * exp ((arc θ v : ℂ) * I) := by
  let s := Real.sin θ
  let c := Real.cos θ
  have sp : 0 < s := p
  have cs : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq θ
  have e : 1 - conj (rot θ) * v =
      (↑(s^2) : ℂ) * ((1 + ↑((v-c)/s) * I) * (1 + ↑(c/s) * I)) := by
    apply Complex.ext
    · simp [rot,-Complex.ofReal_pow]
      change 1 - c * v = s ^ 2 * (1 - (v-c)/s * (c/s))
      field_simp
      nlinarith
    · simp [rot,-Complex.ofReal_pow]
      change s * v = s ^ 2 * (c/s + (v-c)/s)
      field_simp
      ring
  have a : Polar (↑(s^2)) 0 := by
    simp [Polar,Real.norm_eq_abs]
  rw [e]
  have b := a.mul ((polar_arctan ((v-c)/s)).mul (polar_arctan (c/s)))
  rw [zero_add] at b
  exact b

end Voros
end KiwiLean.R406
