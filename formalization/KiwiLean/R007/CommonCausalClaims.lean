import KiwiLean.R007.MarkedFuture
import KiwiLean.R007.FiniteEndpointLaw
import KiwiLean.P4a.WindowGrid
/-! The two readouts whose positive rate must be chosen only once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal KiwiLean.P4a.Moving
open scoped ENNReal Topology

def HasCausalBoxes {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (Z:ℝ→Ω→State) (θ:ℝ):Prop:=
    ∀ {A B:Set State},MeasurableSet A→MeasurableSet B→
    0<((noise (Fin 2)).restrict ({z:State|z 0<0})) A→0<((noise (Fin 2)).restrict ({z:State|z 0<0})) B→
    ∃ c:ℝ,0<c ∧ Tendsto (fun t=>exp (θ*t)*(P.restrict (window Z readout (grid t) 0)).real
       ((Z 0 ⁻¹' A)∩(Z t ⁻¹' B))) atTop (𝓝 c)

def HasCausalMarks {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (Z:ℝ→Ω→State)
    (θ:ℝ) (left right:Set Ω→ℝ):Prop:=
    ∀{A:Set (Prior State)},MeasurableSet A→∀{ι:Type} [Countable ι] (q:ι→ℝ), (∀i,0≤q i)→
    ∀{B:Set (ι→State)},MeasurableSet B→
    Tendsto (fun t=>exp (θ*t)*P.real (((prior Z 0 ⁻¹' A)∩window Z readout (grid t) 0)∩afterMark Z q t B))
      atTop (𝓝 (right (afterMark Z q 0 B)*left (prior Z 0 ⁻¹' A)))
end KiwiLean.R007.Gaussian
