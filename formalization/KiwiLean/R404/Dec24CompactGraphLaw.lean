import Mathlib.MeasureTheory.Measure.Prokhorov
/-! An ordinary law already determines the *joint* lifted law for records
on a compact functional graph. This includes arbitrary dependent pairs:
make the domain the square of the one-record graph, not the product of
the two marginal probability measures. -/
noncomputable section
namespace KiwiLean.R404.PhysicalGraphLaw
open Set Filter MeasureTheory Topology
open scoped ENNReal Topology
variable {A B I : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
theorem lift_compact_sensing (f : B → A) (cf : Continuous f) (inj : Function.Injective f)
    {l : Filter I} [NeBot l] (p : I → ProbabilityMeasure B) (u : ProbabilityMeasure A)
    (weak : Tendsto (fun n => (p n).map f) l (𝓝 u)) :
    ∃ v : ProbabilityMeasure B, v.map f = u ∧ Tendsto p l (𝓝 v) := by
  let G := fun ν : ProbabilityMeasure B => ν.map f
  have C : Continuous G := ProbabilityMeasure.continuous_map cf
  have injG : Function.Injective G := by
    intro x y eq
    apply Subtype.ext
    apply (cf.isClosedEmbedding inj).measurableEmbedding.map_injective
    exact congrArg (fun m : ProbabilityMeasure A => (m:Measure A)) eq
  have embed := C.isClosedEmbedding injG
  have hu : u ∈ range G := embed.isClosed_range.mem_of_tendsto weak
    (Eventually.of_forall (fun n => mem_range_self (p n)))
  obtain ⟨v,hv⟩ := hu
  refine ⟨v,hv,embed.isEmbedding.tendsto_nhds_iff.mpr ?_⟩
  change Tendsto (fun n => (p n).map f) l (𝓝 (G v))
  rw [hv]
  exact weak

#print axioms lift_compact_sensing
end KiwiLean.R404.PhysicalGraphLaw
