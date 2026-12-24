import KiwiLean.S0005.Angular
import KiwiLean.S0005.Compensated
import KiwiLean.S0005.RawGenerator
import KiwiLean.S0005.Trace

/-! # Recovering planar Brownian occupation and trace from angular occupation

Both decoders are Borel for the weak topology on probability measures.
The trace is viewed as a nonempty compact subset of the complex plane. -/
namespace KiwiLean.S0005
open MeasureTheory Set
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ → Ω → ℂ}

theorem Brownian.recover (h : Brownian μ W) :
    ∃ D : AngularLaw → PlaneLaw, @Measurable _ _ (borel AngularLaw) (borel PlaneLaw) D ∧
      ∀ᵐ ω ∂μ, D (angular (fun s => W s ω)) = occupation (fun s => W s ω) :=
  h.recover_of_dynkin (h.dynkin_of_compensated h.compensated)

theorem Brownian.recover_trace (h : Brownian μ W) :
    ∃ T : AngularLaw → Trace, @Measurable _ _ (borel AngularLaw) (borel Trace) T ∧
      ∀ᵐ ω ∂μ, (T (angular (fun s => W s ω)) : Set ℂ) = (fun t => W t ω) '' Icc (0:ℝ) 1 := by
  let : MeasurableSpace AngularLaw := borel AngularLaw
  exact trace_of_occupation (μ := μ) (g := fun ω => angular (fun s => W s ω)) (W := W)
    h.path_measurable h.continuous h.recover

#print axioms Brownian.recover
#print axioms Brownian.recover_trace
end KiwiLean.S0005
