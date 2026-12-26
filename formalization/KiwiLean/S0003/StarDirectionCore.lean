import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of the unit direction and its value along each positive physical ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set
open scoped RealInnerProductSpace ContDiff Topology
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def starDirection (x:H):H:=‖x‖⁻¹ • x

theorem starDirection_ray {r:ℝ} (rp:0<r) {e:H} (unit:‖e‖=1) :
    starDirection (r • e)=e:=by
  simp [starDirection,norm_smul,Real.norm_eq_abs,abs_of_pos rp,unit,smul_smul,rp.ne']

theorem star_direction_norm {x:H} (hx:x≠0):‖starDirection x‖=1:=by
  simp [starDirection,norm_smul,norm_ne_zero_iff.mpr hx]

theorem star_direction_contDiffAt {x:H} (hx:x≠0):ContDiffAt ℝ ∞ (starDirection:H→H) x:=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

#print axioms star_direction_contDiffAt
#print axioms star_direction_norm
end KiwiLean.S0003
