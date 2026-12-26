import KiwiLean.R406.VorosRoots
import KiwiLean.R406.VorosSimple
import Mathlib.Analysis.Complex.RealDeriv

/-! The rotated sum crosses zero with nonzero derivative. An entire quotient cannot vanish there again. -/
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


theorem transverse {t : ℝ} (q : cos (total θ E t-δ) = 0) :
    ¬ HasDerivAt (numerator θ δ E) 0 (t:ℂ) := by
  intro b
  have H := b.real_of_complex
  let R := fun x : ℝ => 2 * ‖canonical E (rot (-θ)*x)‖
  have a : Differentiable ℂ (fun z : ℂ => canonical E (rot (-θ)*z)) := by
    have := canonical_entire s.pos s.sum
    fun_prop
  have D : DifferentiableAt ℝ R t :=
    (((a (t:ℂ)).hasDerivAt.comp_ofReal.differentiableAt.norm ℝ (s.lower_ne p t)).const_mul 2)
  obtain ⟨v,vp,dv⟩ := s.velocity p t
  have B := D.hasDerivAt.mul (dv.sub_const δ).cos
  have L : HasDerivAt (fun x => R x * cos (total θ E x - δ)) 0 t := by
    have e : (fun x : ℝ => (numerator θ δ E x).re) =
        (fun x : ℝ => R x * cos (total θ E x - δ)) := by
      funext x
      rw [s.real_value p,Complex.ofReal_re]
    rwa [e,Complex.zero_re] at H
  have E' := B.unique L
  have n : sin (total θ E t - δ) ≠ 0 := by
    rcases (cos_eq_zero_iff_sin_eq.mp q) with h|h <;> rw [h] <;> norm_num
  have rp : 0 < R t := mul_pos (by norm_num) (norm_pos_iff.mpr (s.lower_ne p t))
  rw [q,mul_zero,zero_add] at E'
  exact mul_ne_zero rp.ne' (mul_ne_zero (neg_ne_zero.mpr n) vp.ne') E'

theorem omit_ray {C : ℂ → ℂ} (dc : Differentiable ℂ C)
    (eq : ∀ z, C z * canonical E z = numerator θ δ E z)
    (dl : δ ≤ π/5) (t : ℝ) (tp : 0 ≤ t) : C t ≠ 0 := by
  intro b
  have n : numerator θ δ E t = 0 := by rw [←eq,b,zero_mul]
  have h := (s.numerator_zero p tp dl).mp n
  apply s.transverse p ((s.level p tp dl).mpr h)
  obtain ⟨i,rfl⟩ := h
  have m := (dc (E i)).hasDerivAt.mul ((canonical_entire s.pos s.sum (E i)).hasDerivAt)
  rw [show numerator θ δ E = C * canonical E from (funext eq).symm]
  simpa only [b,s.root i,zero_mul,mul_zero,add_zero] using m

end Solution
end Voros
end KiwiLean.R406
