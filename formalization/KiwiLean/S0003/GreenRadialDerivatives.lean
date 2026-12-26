import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.FDeriv.Congr

namespace KiwiLean.S0003
open scoped RealInnerProductSpace Topology
open Real Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative formula for arbitrary real powers, away from the pole.
Unlike the everywhere-differentiable library theorem, no p>1 is needed. -/
theorem radial_fderiv_off_pole (x : E) (p : ℝ) (hx : x ≠ 0) :
  HasFDerivAt (fun z : E ↦ ‖z‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p / 2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- Differentiate the genuine directional gradient in an arbitrary direction,
including negative Newtonian exponents. -/
theorem radial_directional_gradient_deriv (x v : E) (p : ℝ) (hx : x ≠ 0) :
  HasFDerivAt (fun z : E => p * ‖z‖^(p-2) * ⟪z,v⟫)
    (((p*‖x‖^(p-2)) • innerSL ℝ v) +
      ((p*(p-2)*‖x‖^(p-4)*⟪x,v⟫) • innerSL ℝ x)) x := by
  have H := (radial_fderiv_off_pole x (p-2) hx).const_mul p
  have V : HasFDerivAt (fun z : E => ⟪z,v⟫) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt using 1
    funext z
    exact real_inner_comm _ _
  have M := H.mul V
  convert M using 1
  ext z
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
  rw [show p-2-2=p-4 by ring]
  ring

/-- The literal Hessian obtained by differentiating the actual first derivative
on the punctured neighborhood, not an independently stipulated matrix. -/
theorem radial_true_hessian_read (x v : E) (p : ℝ) (hx : x ≠ 0) :
  HasFDerivAt (fun z : E => fderiv ℝ (fun y : E => ‖y‖^p) z v)
    (((p*‖x‖^(p-2)) • innerSL ℝ v) +
      ((p*(p-2)*‖x‖^(p-4)*⟪x,v⟫) • innerSL ℝ x)) x := by
  apply (radial_directional_gradient_deriv x v p hx).congr_of_eventuallyEq
  have h : ∀ᶠ z : E in 𝓝 x, z ≠ 0 := (isOpen_ne.mem_nhds hx : {z : E | z ≠ 0} ∈ 𝓝 x)
  filter_upwards [h] with z hz
  rw [(radial_fderiv_off_pole z p hz).fderiv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply]

#print axioms radial_fderiv_off_pole
#print axioms radial_true_hessian_read
end
end KiwiLean.S0003
