import Mathlib.Analysis.InnerProductSpace.Calculus
/-! Genuine physical tangent projection, separated from its quadratic norm estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real
open scoped RealInnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def starTangent (e v:H):H:=v-⟪e,v⟫ • e

theorem star_pythagoras {e:H} (unit:‖e‖=1) (v:H):
    ‖starTangent e v‖^2+⟪e,v⟫^2=‖v‖^2:=by
  unfold starTangent
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v e,norm_smul,
    Real.norm_eq_abs,unit,mul_one,sq_abs]
  ring

#print axioms star_pythagoras
end KiwiLean.S0003
