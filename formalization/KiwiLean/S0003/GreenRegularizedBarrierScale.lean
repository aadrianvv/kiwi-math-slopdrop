import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace KiwiLean.S0003
open Real

/-- The softened derivative error loses at most `q^((1−α)/2)`, where
`q = r²+ε²`, uniformly in the regularization scale. This is the basic
comparison of the O(r q^(−d/2)) geometric defect with the Hölder barrier. -/
theorem regularized_barrier_dominates (r ε α d : ℝ) (hr : 0 ≤ r) (he : 0 < ε) :
    r * (r^2+ε^2)^(-d/2) ≤
      (r^2+ε^2)^((1-α)/2) * (r^2+ε^2)^((α-d)/2) := by
  let q := r^2+ε^2
  have hq : 0 < q := by unfold q; positivity
  have R : r ≤ Real.sqrt q := by
    have H := Real.sq_sqrt hq.le
    have H' := Real.sqrt_nonneg q
    have E : r^2 ≤ q := by unfold q; nlinarith [sq_nonneg ε]
    nlinarith
  change r*q^(-d/2) ≤ q^((1-α)/2)*q^((α-d)/2)
  calc
    _ ≤ Real.sqrt q*q^(-d/2) := mul_le_mul_of_nonneg_right R (Real.rpow_nonneg hq.le _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_add hq,←Real.rpow_add hq]
      congr 1
      ring

/-- Exact positivity and lower bound of the regularized correction density. -/
theorem regularized_barrier_charge_floor (d α r ε : ℝ) (had : α ≤ d) (hb : 0 ≤ d-2-α) (he : 0 < ε) :
      α*(d-2-α)*(r^2+ε^2)^((α-d)/2) ≤
      (d-2-α)*(α*r^2+d*ε^2)*(r^2+ε^2)^((α-d)/2-1) := by
  let q := r^2+ε^2
  have hq : 0 < q := by unfold q; positivity
  have H : α*q ≤ α*r^2+d*ε^2 := by
    unfold q
    nlinarith [mul_le_mul_of_nonneg_right had (sq_nonneg ε)]
  have E : q^((α-d)/2) = q*q^((α-d)/2-1) := by
    calc
      _ = q^(1+((α-d)/2-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hq,Real.rpow_one]
  change α*(d-2-α)*q^((α-d)/2) ≤ (d-2-α)*(α*r^2+d*ε^2)*q^((α-d)/2-1)
  rw [E,show α*(d-2-α)*(q*q^((α-d)/2-1)) = (d-2-α)*(α*q)*q^((α-d)/2-1) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hb) (Real.rpow_nonneg hq.le _)

#print axioms regularized_barrier_dominates
#print axioms regularized_barrier_charge_floor
end KiwiLean.S0003
