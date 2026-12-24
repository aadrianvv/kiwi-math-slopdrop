import KiwiLean.S0005.AxisProcess

/-! # Summing the diagonal second derivatives in any dimension -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Finset
set_option autoImplicit false

variable {d : ℕ} {e z : Space d}

theorem expand (e : Space d) (i : Mode) (v z : Space d) :
    quadratic e i v z =
      ((order i:ℂ)-1) * order i * (proj v z:ℂ)^2 +
      (2*((order i:ℂ)-1)*(i.k*Complex.I)) * ((proj v z:ℂ) * tangent e v z) -
      (i.k:ℂ)^2 * (tangent e v z:ℂ)^2 +
      ((order i:ℂ)-i.k*Complex.I*proj e z) * (tangent v v z:ℂ) := by
  unfold quadratic variation linear
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem sum_quadratic (i : Mode) (he : ‖e‖ = 1) (nz : z ≠ 0) :
    ∑ j, quadratic e i (basis j) z =
      (order i:ℂ)*(2*(i.p:ℂ)+d) - ((d:ℂ)-1)*i.k*Complex.I*proj e z -
      (i.k:ℂ)^2 * weight (proj e z) := by
  have a : ∑ j, (proj (basis j) z:ℂ)^2 = 1 := by exact_mod_cast sum_proj_sq nz
  have b : ∑ j, (proj (basis j) z:ℂ) * tangent e (basis j) z = 0 := by
    exact_mod_cast sum_cross e nz
  have c : ∑ j, (tangent e (basis j) z:ℂ)^2 = weight (proj e z) := by
    exact_mod_cast sum_tangent_sq he nz
  have f : ∑ j, (tangent (basis j) (basis j) z:ℂ) = (d:ℂ)-1 := by
    exact_mod_cast sum_tangent nz
  simp only [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,a,b,c,f]
  unfold order
  push_cast
  ring

theorem laplace (i : Mode) (he : ‖e‖ = 1) (nz : z ≠ 0) :
    ∑ j, second e i (basis j) z = 2 * drift e i z := by
  simp only [second,← mul_sum,sum_quadratic i he nz,drift,lap,value,Test.eval]
  push_cast
  ring

#print axioms laplace
end KiwiLean.S0005.Axis.Polar
