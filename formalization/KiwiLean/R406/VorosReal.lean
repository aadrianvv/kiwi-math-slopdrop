import KiwiLean.R406.VorosTotal

/-! On the real axis the rotated sum is twice the product modulus times the cosine of its shifted phase. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Fold

def numerator (θ δ : ℝ) (E : ℕ → ℝ) (z : ℂ) :=
  rot δ * canonical E (rot θ*z) + rot (-δ) * canonical E (rot (-θ)*z)

namespace Solution
variable {θ δ : ℝ} {E : ℕ → ℝ} (s : Solution (arc θ) δ E) (p : 0 < sin θ)
include s p

omit p in
theorem canonical_conj (z : ℂ) : canonical E (conj z) = conj (canonical E z) := by
  have B := (canonical_prod s.pos s.sum z).map (starRingEnd ℂ) Complex.continuous_conj
  apply (canonical_prod s.pos s.sum _).unique
  simpa [Function.comp_def] using B

theorem real_value (t : ℝ) : numerator θ δ E t =
    ↑(2*‖canonical E (rot (-θ)*t)‖*cos (total θ E t-δ) : ℝ) := by
  let v := rot (-δ) * canonical E (rot (-θ)*t)
  have e : numerator θ δ E t = conj v + v := by
    unfold numerator v
    rw [map_mul,←s.canonical_conj,map_mul,rot_neg,rot_neg,starRingEnd_self_apply,
      starRingEnd_self_apply,Complex.conj_ofReal]
  have b : v = ↑‖canonical E (rot (-θ)*t)‖ * rot (total θ E t-δ) := by
    unfold v
    conv_lhs => rw [s.phase_product p t]
    rw [sub_eq_add_neg,rot_add]
    ring
  rw [e,b,add_comm,Complex.add_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have re (x : ℝ) : (rot x).re = cos x := by
    rw [rot,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
      zero_mul,mul_zero,sub_zero,add_zero]
  rw [re,mul_assoc]

end Solution
end Voros
end KiwiLean.R406
