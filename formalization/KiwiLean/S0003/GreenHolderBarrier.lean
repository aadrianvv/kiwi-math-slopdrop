import KiwiLean.S0003.GreenParametrixDefect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KiwiLean.S0003
open scoped BigOperators
noncomputable section
variable {d : ℕ}

def shiftedRadialHessian (d : ℕ) (α : ℝ) (u : Fin d → ℝ) (i j : Fin d) : ℝ :=
  ((d:ℝ)-α)*u i*u j - if i=j then 1 else 0

/-- The order-α radial correction has negative Euclidean trace. -/
theorem shifted_radial_trace (α : ℝ) (u : Fin d → ℝ) (hu : ∑ i, (u i)^2=1) :
  ∑ i, shiftedRadialHessian d α u i i = -α := by
  simp only [shiftedRadialHessian,Finset.sum_sub_distrib]
  have E : (∑ i : Fin d, ((d:ℝ)-α)*u i*u i) = ((d:ℝ)-α)*(∑ i, (u i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [E,hu]
  simp

/-- The actual Newtonian correction `r^(α-(d-2))` has the signed trace
coefficient −α(d−2−α); the radial scale is independent of the direction. -/
theorem holder_radial_laplacian_coefficient (α : ℝ) (u : Fin d → ℝ)
    (hu : ∑ i, (u i)^2=1) :
    ∑ i, ((d:ℝ)-2-α)*shiftedRadialHessian d α u i i = -α*((d:ℝ)-2-α) := by
  rw [←Finset.mul_sum,shifted_radial_trace α u hu]
  ring

theorem holder_barrier_scale (α r C D : ℝ) (hr : 0 < r)
    (hsmall : C*r^(1-α) + D*r ≤ α/2) :
    C*r + D*r^(1+α) ≤ (α/2)*r^α := by
  have h := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hr.le α)
  rw [add_mul] at h
  have E : r^(1-α)*r^α = r := by rw [←Real.rpow_add hr,sub_add_cancel,Real.rpow_one]
  have F : r*r^α = r^(1+α) := by rw [Real.rpow_add hr,Real.rpow_one]
  rw [mul_assoc,E,mul_assoc,F] at h
  exact h

#print axioms holder_radial_laplacian_coefficient
#print axioms holder_barrier_scale
end
end KiwiLean.S0003
