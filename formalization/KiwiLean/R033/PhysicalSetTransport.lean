import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Exact transport of a marked expectation restricted to a rare event,
without any injectivity or density assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory
theorem physical_set_transport {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {W:Measure X}{μ:Measure Y}{f:X→Y}(law:MeasurePreserving f W μ){A:Set Y}(ma:MeasurableSet A)
    {g:Y→ℝ}(mg:Measurable g):
    (∫x in f ⁻¹' A,g (f x) ∂W)=∫y in A,g y ∂μ:=by
  rw [←law.map_eq]
  exact (setIntegral_map ma mg.aestronglyMeasurable law.measurable.aemeasurable).symm
#print axioms physical_set_transport
end KiwiLean.R033
