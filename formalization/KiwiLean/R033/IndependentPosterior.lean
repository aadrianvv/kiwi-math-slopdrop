import KiwiLean.R033.PhysicalSetTransport
import Mathlib.MeasureTheory.Integral.Prod
/-! Appending an independent remote survival constraint cannot worsen a
normalized local expectation. This statement remains true at zero total
mass and the local mark may be completely coupled to its own survival event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real
theorem independent_posterior_left {Y X V:Type}[MeasurableSpace Y][MeasurableSpace X][MeasurableSpace V]
    {W:Measure Y}{μ:Measure X}{ν:Measure V}[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {p:Y→X×V}(law:MeasurePreserving p W (μ.prod ν)){A:Set X}{B:Set V}(ma:MeasurableSet A)(mb:MeasurableSet B)
    (f:X→ℝ)(mf:Measurable f){C:ℝ}(c0:0≤C)
    (h:(∫x in A,f x ∂μ)/μ.real A≤C):
    (∫y in p ⁻¹' (A×ˢ B),f (p y).1 ∂W)/W.real (p ⁻¹' (A×ˢ B))≤C:=by
  have E:(∫x in A×ˢ B,f x.1 ∂μ.prod ν)=(∫x in A,f x ∂μ)*ν.real B:=by
    have H:=setIntegral_prod_mul (μ:=μ) (ν:=ν) f (fun _:V=>(1:ℝ)) A B
    simpa only [mul_one,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] using H
  have I:(∫y in p ⁻¹' (A×ˢ B),f (p y).1 ∂W)=∫x in A×ˢ B,f x.1 ∂μ.prod ν:=physical_set_transport law (ma.prod mb) (mf.comp measurable_fst)
  have mass:W.real (p ⁻¹' (A×ˢ B))=(μ.prod ν).real (A×ˢ B):=congrArg ENNReal.toReal (law.measure_preimage (ma.prod mb).nullMeasurableSet)
  rw [I,mass,measureReal_prod_prod,E]
  by_cases z:ν.real B=0
  · simp only [z,mul_zero,div_zero];exact c0
  · simpa only [mul_div_mul_right _ _ z] using h
#print axioms independent_posterior_left
end KiwiLean.R033
