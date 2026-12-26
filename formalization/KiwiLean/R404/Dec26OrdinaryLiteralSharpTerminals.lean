import KiwiLean.R404.Dec26OrdinaryLiteralWeakRooms
import KiwiLean.R404.Dec26RegularAperturePrice

/-! Any finite zero-width mixed-colour program on the raw Bernoulli
field, from genuine single-colour unconditioned red cluster graph limits.
No probability bound involving two colours, holes or forced banks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead TopologicalSpace CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem finite_sharp_from_literal_red_law {I : Type*} [Fintype I] (ν : Measure E) [IsProbabilityMeasure ν]
    (compactify : (ℝ × ℝ)→X) (loops : ℕ → Config → E) (J : E → E)
    (native : ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source : ∀ (a b o : ℝ × ℝ), aboutKernel o a b → OrdinaryRedRoom ν loops a b)
    (Q : I → Query) (accept : (I → Bool) → Prop) :
    ∃ c : ℝ, Tendsto (fun n => (siteLaw critical).real
      {x | accept fun i => decide (x ∈ (Q i).hit n)}) atTop (𝓝 c) := by
  apply finite_prices_from_arbitrarily_thin_ports Q accept
  intro ε pos
  obtain ⟨d,w,lim⟩ := finite_open_from_literal_red_law ν compactify loops J native source Q accept pos
  exact ⟨d,d,(fun i => ⟨(w i).1,(w i).2.le,(w i).1,(w i).2.le⟩),lim⟩

#print axioms finite_sharp_from_literal_red_law
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

