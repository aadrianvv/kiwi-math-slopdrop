import KiwiLean.R406.FactorRotation
import KiwiLean.R406.FactorExclude

/-! Reduction to conjugate pairs for a nonreal phase. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Continuant
variable {c u : ℂ} {g H C : ℂ → ℂ}

theorem quad_split (unit : ‖c‖ = 1) (w : ℂ) :
    quadratic (c+conj c) w = (1-c*w)*(1-conj c*w) := by
  have inv : c * conj c = 1 := by rw [mul_conj,normSq_eq_norm_sq,unit];simp
  unfold quadratic
  linear_combination -(w^2) * inv

theorem quad_zero (unit : ‖c‖ = 1) (e : ∀ z, g z = c * H z)
    (s : ∀ z, H (conj z) = conj (H z)) (z : ℂ) :
    quadratic (c+conj c) (H z) = 0 ↔ g z = 1 ∨ g (conj z) = 1 := by
  rw [quad_split unit, mul_eq_zero,sub_eq_zero,sub_eq_zero,e,e,s]
  have aux : 1 = conj c * H z ↔ c * conj (H z) = 1 := by
    conv_lhs => rw [←(starRingEnd ℂ).injective.eq_iff]
    rw [map_one,map_mul,starRingEnd_self_apply,eq_comm]
  rw [aux,eq_comm (a:=(1:ℂ))]

theorem quad_separate (unit : ‖c‖ = 1) (nr : c ≠ conj c) (un : ‖u‖ = 1)
    (s : ∀ z, H (conj z) = conj (H z))
    (axis : ∀ z, C z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (fold : ∀ z, C (u*z) * C (conj u*z) = quadratic (c+conj c) (H z)^2)
    (z : ℂ) (hz : C z = 0) : H (u*z) ≠ H (conj u*z) := by
  obtain ⟨t,_,rfl⟩ := axis z hz
  intro eq
  have inv : conj u * u = 1 := by rw [mul_comm,mul_conj,normSq_eq_norm_sq,un];simp
  have real : conj (H (u*t)) = H (u*t) := by rw [←s,map_mul,conj_ofReal,←eq]
  have F := fold (u*t)
  rw [←mul_assoc (conj u),inv,one_mul,hz,mul_zero] at F
  have a := eq_zero_of_pow_eq_zero F.symm
  rw [quad_split unit,mul_eq_zero,sub_eq_zero,sub_eq_zero] at a
  have ee : c * H (u*t) = 1 := by
    rcases a with h|h
    · exact h.symm
    · apply_fun (starRingEnd ℂ) at h
      rw [map_one,map_mul,starRingEnd_self_apply,real] at h
      exact h.symm
  have w := congrArg (starRingEnd ℂ) ee
  rw [map_one,map_mul,real] at w
  exact nr (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one ee) (ee.trans w.symm))

end Continuant
end KiwiLean.R406
