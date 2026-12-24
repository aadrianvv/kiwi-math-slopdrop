import KiwiLean.S0005.AxisSecond
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The angular variance in a Euclidean orthonormal frame -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Finset
open scoped RealInnerProductSpace
set_option autoImplicit false

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {e z : Space d}

def basis (j : Fin d) : Space d := EuclideanSpace.single j 1

@[simp] theorem basis_inner (j : Fin d) (v : Space d) : ⟪basis j,v⟫ = v j := by
  simp [basis,EuclideanSpace.inner_single_left]

@[simp] theorem inner_basis (v : Space d) (j : Fin d) : ⟪v,basis j⟫ = v j := by
  rw [real_inner_comm,basis_inner]

theorem dot (e z : Space d) : ∑ j, e j * z j = ⟪z,e⟫ := by
  simp [PiLp.inner_apply]

theorem sum_proj_sq (nz : z ≠ 0) : ∑ j, proj (basis j) z ^ 2 = 1 := by
  simp only [proj,inner_basis,div_pow,← Finset.sum_div,← EuclideanSpace.real_norm_sq_eq]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))

theorem sum_cross (e : Space d) (nz : z ≠ 0) :
    ∑ j, proj (basis j) z * tangent e (basis j) z = 0 := by
  have a : ∑ j, proj (basis j) z * e j = proj e z := by
    simp only [proj,inner_basis,div_mul_eq_mul_div,← Finset.sum_div]
    rw [dot,real_inner_comm]
  simp only [tangent,basis_inner,mul_sub,sum_sub_distrib,a]
  have b (j : Fin d) : proj (basis j) z * (proj e z * proj (basis j) z) =
      proj e z * proj (basis j) z ^ 2 := by ring
  simp_rw [b,← mul_sum,sum_proj_sq nz,mul_one,sub_self]

theorem sum_tangent_sq (he : ‖e‖ = 1) (nz : z ≠ 0) :
    ∑ j, tangent e (basis j) z ^ 2 = weight (proj e z) := by
  have h (j : Fin d) : tangent e (basis j) z ^ 2 = (e j)^2 -
      (proj e z)^2 * proj (basis j) z ^ 2 -
      2 * proj e z * (proj (basis j) z * tangent e (basis j) z) := by
    rw [tangent,basis_inner]
    ring
  simp only [h,sum_sub_distrib,← mul_sum,sum_proj_sq nz,sum_cross e nz,
    ← EuclideanSpace.real_norm_sq_eq,he,weight]
  ring

theorem sum_tangent (nz : z ≠ 0) :
    ∑ j, tangent (basis j) (basis j) z = (d:ℝ) - 1 := by
  have h (j : Fin d) : tangent (basis j) (basis j) z = 1 - proj (basis j) z ^ 2 := by
    rw [tangent,basis_inner,sq]
    simp [basis]
  simp [h,sum_sub_distrib,sum_proj_sq nz]

#print axioms sum_tangent_sq
end KiwiLean.S0005.Axis.Polar
