import Mathlib.MeasureTheory.Measure.Prod
/-! Integrating two independent private residual sheets does not change the
shared middle event: it prices the two raw cap marks separately at their
endpoint parameters. No continuity of the marks or point disintegration
is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory
open scoped ENNReal
theorem private_cap_factor {X Y Z L R : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace L] [MeasurableSpace R]
    (μ : Measure X) (ν : Measure Y) (κ : Measure Z) [SFinite μ] [SFinite κ]
    (M : Y → ℝ≥0∞) (l : Y → L) (r : Y → R) (H : L×X → ℝ≥0∞) (K : R×Z → ℝ≥0∞)
    (mM : Measurable M) (ml : Measurable l) (mr : Measurable r) (mH : Measurable H) (mK : Measurable K) :
    (∫⁻ w : Y × (X × Z), M w.1 * (H (l w.1,w.2.1)*K (r w.1,w.2.2)) ∂ν.prod (μ.prod κ)) =
      ∫⁻ y, M y*((∫⁻ x, H (l y,x) ∂μ)*(∫⁻ z, K (r y,z) ∂κ)) ∂ν := by
  rw [lintegral_prod _ (by fun_prop)]
  apply lintegral_congr
  intro y
  have h : Measurable (fun x => H (l y,x)) := mH.comp (measurable_const.prodMk measurable_id)
  have k : Measurable (fun z => K (r y,z)) := mK.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ v : X × Z, M y*(H (l y,v.1)*K (r y,v.2)) ∂μ.prod κ) = _
  rw [lintegral_const_mul _ (by fun_prop),lintegral_prod_mul h.aemeasurable k.aemeasurable]

#print axioms private_cap_factor
end KiwiLean.R007.Gaussian
