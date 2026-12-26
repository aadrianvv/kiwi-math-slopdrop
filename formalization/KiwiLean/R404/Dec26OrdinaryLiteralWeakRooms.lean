import KiwiLean.R404.Dec26OrdinaryWeakSourceRooms
import KiwiLean.R404.Dec26OrdinaryClippedPresentation

/-! Source-facing assembly on the original oriented honeycomb object. No
colour transport, stochastic coupling, measurability of the mesh-to-loop
map, identification of two quad topologies, or macroscopic sharp terminal
law is an input. The outstanding probabilistic prior is single-colour,
unconditioned, local and at criticality. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead TopologicalSpace CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem finite_open_from_literal_red_law {I : Type*} [Fintype I] (ν : Measure E) [IsProbabilityMeasure ν]
    (compactify : (ℝ × ℝ)→X) (loops : ℕ → Config → E) (J : E → E)
    (native : ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source : ∀ (a b o : ℝ × ℝ), aboutKernel o a b → OrdinaryRedRoom ν loops a b)
    (Q : I → Query) (accept : (I → Bool) → Prop) {h : ℝ} (pos : 0 < h) :
    ∃ d : I → ℝ, (∀ i, 0 < d i ∧ d i < h) ∧ ∃ c : ℝ, Tendsto (fun n => (siteLaw critical).real
      {x | accept fun i => decide (x ∈ (Q i).openAt (d i) (d i) n)}) atTop (𝓝 c) := by
  apply finite_open_from_red_graphs_alone ν loops native.measurable J native.isometry
    (fun n => Filter.Eventually.of_forall (native.flip n)) source Q accept pos

#print axioms finite_open_from_literal_red_law
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
