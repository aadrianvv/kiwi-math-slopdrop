import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Ring

/-! Exact cancellation of the finite sample size in the truncated
rank-one argument's upper bound. -/
namespace KiwiLean.S0012
open scoped ENNReal

theorem centered_quotient_budget_cleanup
    (β k R B E C : ℝ≥0∞)
    (hβ0 : β≠0) (hβf : β≠∞) (hk0 : k≠0) (hkf : k≠∞)
    (hsmall : k*E≤C) :
    (β*k)⁻¹*(k*(R*B))+k*(B*E)≤(β⁻¹*R+C)*B := by
  have H : (β*k)⁻¹*(k*(R*B))=(β⁻¹*R)*B := by
    rw [ENNReal.mul_inv (Or.inl hβ0) (Or.inl hβf)]
    calc
      _ = (k⁻¹*k)*(β⁻¹*(R*B)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hk0 hkf,one_mul,mul_assoc]
  rw [H]
  calc
    _ = (β⁻¹*R)*B+(k*E)*B := by ac_rfl
    _ ≤ (β⁻¹*R)*B+C*B := add_le_add (le_refl _) (mul_le_mul_left hsmall B)
    _ = _ := (add_mul _ _ _).symm

#print axioms centered_quotient_budget_cleanup
end KiwiLean.S0012
