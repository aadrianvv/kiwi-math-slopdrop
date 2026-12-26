import KiwiLean.S0003.StarTangent
import KiwiLean.S0003.StarDirectionCore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Genuine directional derivative of a nonconstant star radius on Euclidean space.
The variation of direction is the projection onto the tangent hyperplane,
divided by the radius. No angular differentiability assumption is hidden. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set
open scoped RealInnerProductSpace ContDiff Topology
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem star_ray_norm_fderiv {r:ℝ} (rp:0<r) {e:H} (unit:‖e‖=1) :
    HasFDerivAt (fun x:H=>‖x‖) (innerSL ℝ e) (r • e):=by
  have nr:‖r • e‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,unit,mul_one]
  have sqd:=(hasStrictFDerivAt_norm_sq (r • e)).hasFDerivAt.sqrt
    (by rw [nr];positivity)
  convert sqd using 1
  · funext y;exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext v
    simp only [nr,Real.sqrt_sq rp.le,smul_apply,smul_eq_mul,two_smul,
      add_apply,innerSL_apply_apply,real_inner_smul_left]
    field_simp [rp.ne']
    ring

def starLine (x v:H) (t:ℝ):H:=x+t • v

@[simp] theorem starLine_zero (x v:H): starLine x v 0=x:=by simp [starLine]

theorem star_line_hasDerivAt (x v:H): HasDerivAt (starLine x v) v 0:=by
  change HasDerivAt (fun t:ℝ=>x+t • v) v 0
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

theorem star_ray_direction_read {r:ℝ} (rp:0<r) {e:H} (unit:‖e‖=1) (v:H) :
    HasDerivAt (fun t:ℝ=>starDirection (starLine (r • e) v t))
      (r⁻¹ • starTangent e v) 0:=by
  let ℓ:=starLine (r • e) v
  have z:ℓ 0=r • e:=starLine_zero _ _
  have nr:‖ℓ 0‖=r:=by rw [z,norm_smul,Real.norm_eq_abs,abs_of_pos rp,unit,mul_one]
  have dl:HasDerivAt ℓ v 0:=star_line_hasDerivAt _ _
  have dn:HasDerivAt (fun t=>‖ℓ t‖) ⟪e,v⟫ 0:=
    (star_ray_norm_fderiv rp unit).comp_hasDerivAt_of_eq 0 dl z.symm
  have D:=(dn.inv (by change ‖ℓ 0‖≠0;rw [nr];exact rp.ne')).smul dl
  change HasDerivAt (fun t=>‖ℓ t‖⁻¹ • ℓ t) _ 0
  convert D using 1
  change r⁻¹ • starTangent e v=‖ℓ 0‖⁻¹ • v+(-⟪e,v⟫/‖ℓ 0‖^2) • ℓ 0
  rw [nr,z,starTangent,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,←neg_smul]
  congr 2
  field_simp [rp.ne']

#print axioms star_ray_norm_fderiv
#print axioms star_ray_direction_read
end KiwiLean.S0003
