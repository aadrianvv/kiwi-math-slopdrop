import KiwiLean.R400.FixedAnnularCoordinate
import KiwiLean.R400.FixedHalfPlaneSchwarz
import KiwiLean.R400.ThetaLambdaCovering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual annular Schwarz–Pick handoff to the Hempel density bound

Lift F composed with the explicit annulus covering through the
checked theta-lambda covering. Half-plane Schwarz–Pick and the
exact scale at radius 23 yield (103) from just the target density
bound, in its equivalent theta-derivative form. No source annular
Schwarz–Pick inequality or lift is supplied.
-/

namespace KiwiLean.R400.FixedAnnularSchwarzLift

open Set Filter Metric Complex UpperHalfPlane
open scoped Topology ContinuousMap
open JacobiProduct ThetaLambdaLaw ThetaLambdaCovering LambdaCompactReduction
open FixedAnnularCoordinate FixedBoundaryConstants FixedHalfPlaneSchwarz
noncomputable section

/-- Hempel–Jenkins for the actual theta covering. Its normalization
is curvature −1: the cover has source density 1/Im τ. -/
def HempelThetaBound : Prop :=
  ∀ τ ∈ upper, ‖deriv thetaLambda τ‖*τ.im ≤
    ‖thetaLambda τ‖*(hempelK+|Real.log ‖thetaLambda τ‖|)

/-- A genuine holomorphic upper-half-plane lift of F after the
explicit annulus covering, obtained by based lifting on the
contractible upper half-plane. No monodromy input is needed. -/
theorem exists_upper_lift_of_annular_map {F : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ F sourceAnnulus)
    (omits : ∀ z ∈ sourceAnnulus, F z ≠ 0 ∧ F z ≠ 1) :
    ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T upper ∧ (∀ u ∈ upper, T u ∈ upper) ∧
      ∀ u ∈ upper, thetaLambda (T u)=F (fromUpper u) := by
  classical
  have upperConvex : Convex ℝ upper := (convex_Ioi (0:ℝ)).linear_preimage Complex.imCLM.toLinearMap
  let base : upper := ⟨Complex.I, by simp [upper]⟩
  let _ : ContractibleSpace upper := upperConvex.contractibleSpace ⟨Complex.I,base.property⟩
  let _ : LocallyPathConnectedSpace upper := isOpen_upper.locallyPathConnectedSpace
  have fa : AnalyticOnNhd ℂ (fun u => F (fromUpper u)) upper :=
    fun u hu => (analytic _ (fromUpper_in_annulus hu)).comp (fromUpper_analytic hu)
  let G : C(upper, PuncturedPlane) :=
    ⟨fun u => ⟨F (fromUpper u.1), omits _ (fromUpper_in_annulus u.property)⟩,
      by
        apply Continuous.subtype_mk
        exact continuousOn_iff_continuous_domRestrict.1 fa.continuousOn⟩
  obtain ⟨τ,eτ⟩ := lambdaMap_surjective (G base)
  obtain ⟨lift, ⟨_,fac⟩, _⟩ := existsUnique_lambda_lift G base τ eτ
  let T : ℂ → ℂ := fun u => if hu : u ∈ upper then (lift ⟨u,hu⟩:ℂ) else Complex.I
  have tVal (u : ℂ) (hu : u ∈ upper) : T u = (lift ⟨u,hu⟩:ℂ) := by simp [T,hu]
  have tUp (u : ℂ) (hu : u ∈ upper) : T u ∈ upper := by
    rw [tVal u hu]
    exact (lift ⟨u,hu⟩).im_pos
  have tEq (u : ℂ) (hu : u ∈ upper) : thetaLambda (T u)=F (fromUpper u) := by
    rw [tVal u hu]
    exact congrArg Subtype.val (congrFun fac ⟨u,hu⟩)
  have tCont : ContinuousOn T upper := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert UpperHalfPlane.continuous_coe.comp lift.continuous using 1
    funext u
    exact tVal u.1 u.property
  refine ⟨T,?_,tUp,tEq⟩
  intro u hu
  have ev : thetaLambda ∘ T =ᶠ[nhds u] (fun z => F (fromUpper z)) := by
    filter_upwards [isOpen_upper.mem_nhds hu] with z hz
    exact tEq z hz
  exact analyticAt_of_continuous_lambda_lift (tUp u hu)
    (tCont.continuousAt (isOpen_upper.mem_nhds hu)) (fa u hu) ev

/-- The literal radius-23 derivative comparison (103) for any such
annular map, with the actual theta density as its only geometric
input. -/
theorem pointwise_log_deriv_of_hempel {F : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ F sourceAnnulus)
    (omits : ∀ z ∈ sourceAnnulus, F z ≠ 0 ∧ F z ≠ 1)
    (hempel : HempelThetaBound) {z : ℂ} (circle : ‖z‖=23) :
    23*‖deriv F z/F z‖ ≤ annularB*(hempelK+|Real.log ‖F z‖|) := by
  have zIn : z ∈ sourceAnnulus := by
    change 1<‖z‖ ∧ ‖z‖<39
    rw [circle]
    norm_num
  have fnz := (omits z zIn).1
  have fpos := norm_pos_iff.mpr fnz
  obtain ⟨T,Ta,Tu,eq⟩ := exists_upper_lift_of_annular_map analytic omits
  let p := upperAtCircle z
  have pUp : p ∈ upper := upperAtCircle_upper circle
  have img : fromUpper p=z := fromUpper_at_circle circle
  have eqF : thetaLambda (T p)=F z := by rw [← img]; exact eq p pUp
  have schwarz : ‖deriv T p‖*p.im ≤ (T p).im :=
    halfPlane_deriv_norm Ta.differentiableOn Tu pUp
  have sourceGeometry : ‖deriv fromUpper p‖*p.im*annularB=23 := annular_density_identity circle
  have composeLeft : HasDerivAt (fun u => thetaLambda (T u))
      (deriv thetaLambda (T p)*deriv T p) p :=
    (thetaLambda_analyticAt (Tu p pUp)).differentiableAt.hasDerivAt.comp p
      (Ta p pUp).differentiableAt.hasDerivAt
  have composeRight : HasDerivAt (fun u => F (fromUpper u))
      (deriv F (fromUpper p)*deriv fromUpper p) p :=
    (analytic _ (fromUpper_in_annulus pUp)).differentiableAt.hasDerivAt.comp p
      (fromUpper_analytic pUp).differentiableAt.hasDerivAt
  have glue : (fun u => thetaLambda (T u)) =ᶠ[nhds p] (fun u => F (fromUpper u)) :=
    Filter.eventually_of_mem (isOpen_upper.mem_nhds pUp) (fun u h => eq u h)
  have derivativeEq :
      ‖deriv thetaLambda (T p)‖*‖deriv T p‖ = ‖deriv F z‖*‖deriv fromUpper p‖ := by
    have e := congrArg norm (composeLeft.deriv.symm.trans
      (glue.deriv_eq.trans composeRight.deriv))
    simpa only [norm_mul, img] using e
  have target := hempel (T p) (Tu p pUp)
  rw [eqF] at target
  have comparison : ‖deriv F z‖*(‖deriv fromUpper p‖*p.im) ≤
      ‖F z‖*(hempelK+|Real.log ‖F z‖|) := by
    calc
      _ = (‖deriv F z‖*‖deriv fromUpper p‖)*p.im := by ring
      _ = ‖deriv thetaLambda (T p)‖*(‖deriv T p‖*p.im) := by rw [← derivativeEq,mul_assoc]
      _ ≤ ‖deriv thetaLambda (T p)‖*(T p).im := mul_le_mul_of_nonneg_left schwarz (norm_nonneg _)
      _ ≤ _ := target
  rw [norm_div]
  calc
    _ = (annularB*(‖deriv F z‖*(‖deriv fromUpper p‖*p.im)))/‖F z‖ := by
      rw [← sourceGeometry]
      ring
    _ ≤ (annularB*(‖F z‖*(hempelK+|Real.log ‖F z‖|)))/‖F z‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left comparison annularB_pos.le) fpos.le
    _ = _ := by field_simp [fpos.ne']

end
end KiwiLean.R400.FixedAnnularSchwarzLift
