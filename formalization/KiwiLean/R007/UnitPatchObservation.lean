import KiwiLean.R007.UnitPatchGram
/-! Pointwise evaluation of the unit-window Gaussian patch. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
theorem patch_observation (l r x : ℝ) :
    ⇑(J (patchLoad l r x)) =ᵐ[P] fun w => J (interior 1 x) w +
      shrink l * exp (-x/2) * J beginNoise w + shrink r * exp (-(1-x)/2) * J (endNoise 1) w := by
  let A := J (interior 1 x)
  let B := J beginNoise
  let C := J (endNoise 1)
  let b := shrink l * exp (-x/2)
  let c := shrink r * exp (-(1-x)/2)
  rw [patchLoad,map_add,map_add,map_smul,map_smul]
  filter_upwards [Lp.coeFn_add (A+b • B) (c • C),Lp.coeFn_add A (b • B),
    Lp.coeFn_smul b B,Lp.coeFn_smul c C] with w h i j k
  change ((A + b • B)+ c • C) w = _
  rw [h];change (A+b • B) w+(c • C) w = _
  rw [i,k];change (A w+(b • B) w)+c*C w=_
  rw [j];rfl


#print axioms patch_observation
end KiwiLean.R007.Gaussian
