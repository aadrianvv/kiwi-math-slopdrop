import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
/-! Global measurable representative of a partial geometric chart; every
weighted volume supported on its true local domain has exactly the same
pushforward. Values outside that domain are never used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set Filter
open scoped ENNReal
variable {H X:Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem local_chart_totalization (V:Set H) (vm:MeasurableSet V) (φ:H→X)
    (fc:ContinuousOn φ V) (fallback:X) : ∃Φ:H→X,
    Measurable Φ ∧ EqOn Φ φ V ∧ ∀(μ:Measure H) (J:H→ℝ≥0∞),
      ((μ.restrict V).withDensity J).map Φ=((μ.restrict V).withDensity J).map φ :=by
  classical
  let Φ:=V.piecewise φ (fun _=>fallback)
  have fmeas:Measurable Φ:=fc.measurable_piecewise continuousOn_const vm
  have eq:EqOn Φ φ V:=fun x hx=>piecewise_eq_of_mem V φ (fun _=>fallback) hx
  refine ⟨Φ,fmeas,eq,?_⟩
  intro μ J
  have ae:Φ=ᵐ[μ.restrict V]φ:=(ae_restrict_mem vm).mono (fun x hx=>eq hx)
  exact Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le ae)

#print axioms local_chart_totalization
end KiwiLean.S0003
