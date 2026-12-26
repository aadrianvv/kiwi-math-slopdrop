import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! No chosen coupling of the two limiting rooms and no continuum
scale invariance is assumed. Matching finite laws on two (possibly
different) cofinal arithmetic progressions suffice for equality of
the limiting ensemble laws. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Filter
open scoped Topology
variable {Ω E:Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [HasOuterApproxClosed E]

theorem limit_laws_from_aligned_microscopic_scales (μ:Measure Ω)[IsProbabilityMeasure μ]
    (X Y:ℕ→Ω→E)(K L:Ω→E)(scale:E→E)(continuous:Continuous scale)
    (u v:ℕ→ℕ)(uInf:Tendsto u atTop atTop)(vInf:Tendsto v atTop atTop)
    (mx:∀n,Measurable (X n))(my:∀n,Measurable (Y n))
    (xlim:TendstoInMeasure μ X atTop K)(ylim:TendstoInMeasure μ Y atTop L)
    (same:∀n,μ.map (Y (v n))=μ.map (scale ∘ X (u n))):
    μ.map L=μ.map (scale ∘ K):=by
  have hx:=(xlim.comp uInf).tendstoInDistribution (fun n=>(mx (u n)).aemeasurable)
  have hy:=(ylim.comp vInf).tendstoInDistribution (fun n=>(my (v n)).aemeasurable)
  have hsc:=hx.continuous_comp continuous
  apply tendstoInDistribution_unique (fun n=>Y (v n)) hy
  refine ⟨fun n=>(my (v n)).aemeasurable,hsc.aemeasurable_limit,?_⟩
  apply hsc.tendsto.congr
  intro n
  exact Subtype.ext (same n).symm

#print axioms limit_laws_from_aligned_microscopic_scales
end KiwiLean.R404.GPSRoom
end
