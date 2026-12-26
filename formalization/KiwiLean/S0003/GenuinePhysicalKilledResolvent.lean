import KiwiLean.S0003.ClosedCoreShiftedResolvent
import KiwiLean.S0003.GenuineKilledQuadratic
import KiwiLean.S0003.RellichGenuineSublevel
/-! Genuine compact positive self-adjoint shifted variational resolvent of the
killed Laplacian: original Riemannian volume, true gradient majorants and
functions vanishing on a neighborhood of the obstacle. Its range is in the
original killed domain, its kernel inside the orthogonal complement of
that domain is accounted for exactly. No identification with a killed
Brownian transition law is asserted. -/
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

theorem true_physical_killed_resolvent (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν)
    (A:Set M) :
    Nonempty (ActualShiftedResolvent (true_killed_quadratic_core I ν A).effectiveEnergy) := by
  apply construct_closed_core_resolvent (G:=closure (smoothMajorantEpigraph I ν))
  · apply closure_mono
    rintro z ⟨f,h,mf,sm,it,maj,read,budget,_⟩
    exact ⟨f,h,mf,sm,it,maj,read,budget⟩
  · exact fun _ _ z=>(true_majorant_core I ν).closed_rules.nn _ z
  · exact fun _ h=>true_compact_energy_sublevels ν vol h

#print axioms true_physical_killed_resolvent
end KiwiLean.S0003
