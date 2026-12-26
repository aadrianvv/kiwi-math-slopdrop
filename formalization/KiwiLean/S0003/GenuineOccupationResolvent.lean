import KiwiLean.S0003.StrongObservationResolvent
import KiwiLean.S0003.OriginalOccupationPenalty
import KiwiLean.S0003.RellichGenuineSublevel
import KiwiLean.S0003.GenuineKilledQuadratic
/-! The original physical occupation-penalty resolvents converge in the original Riemannian L² to the zero-on-the-open-region resolvent. No process/heat identification or regularity of the obstacle boundary is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology RealInnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M]

theorem genuine_occupation_resolvent_limit (ν:Measure M) [IsFiniteMeasure ν]
    (vol:HasRiemannianChartVolume I ν) (U:Set M) :
    let h:=full_smooth_quadratic_core I ν
    let L:=originalOccupationRestrict ν U
    ∃R:ActualShiftedResolvent (hardObservationCore h.closed L).effectiveEnergy,
    ∃S:(n:ℕ)→ActualShiftedResolvent (softObservationCore h.closed L n (Nat.cast_nonneg n)).effectiveEnergy,
      ∀f:Lp ℝ 2 ν, Tendsto (fun n=>(S n).R f) atTop (𝓝 (R.R f)) := by
  intro h L
  have comp (a:ℝ) (an:0≤a) := true_compact_energy_sublevels ν vol an
  obtain ⟨⟨R⟩,soft⟩:=observation_resolvents_exist h L comp
  let S:=fun n=>(soft n).some
  exact ⟨R,S,observed_strong_resolvent_limit h L comp R S⟩

#print axioms genuine_occupation_resolvent_limit
end KiwiLean.S0003

