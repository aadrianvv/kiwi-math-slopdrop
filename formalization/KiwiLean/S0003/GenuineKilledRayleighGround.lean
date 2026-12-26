import KiwiLean.S0003.SmoothAvoidingCore
import KiwiLean.S0003.BoundedPhysicalEpigraph
import KiwiLean.S0003.RellichGenuineSublevel

/-! A killed core uses tests *zero in a neighborhood* of the actual obstacle:
not just zero almost everywhere on it. Minimize the resulting relaxed
Dirichlet energy at unit L² norm. Nothing here identifies an arbitrary
semigroup with Brownian motion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
theorem true_killed_rayleigh_minimizer (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν)
    (A:Set M) (feas:∃u:Lp ℝ 2 ν,‖u‖=1 ∧ ∃s,(u,s)∈smoothAvoidingEpigraph I ν A):
    let B:=closure (smoothAvoidingEpigraph I ν A)
    ∃u:Lp ℝ 2 ν,‖u‖=1 ∧ (u,closedEnergy B u)∈B ∧
      ∀v:Lp ℝ 2 ν,‖v‖=1→(energyFiber B v).Nonempty→closedEnergy B u≤closedEnergy B v:=by
  intro B
  have sub:smoothAvoidingEpigraph I ν A⊆smoothMajorantEpigraph I ν:=by
    rintro z ⟨f,h,hf,sm,hi,nn,v,c,_⟩
    exact ⟨f,h,hf,sm,hi,nn,v,c⟩
  apply normalized_subgraph_minimizer (closure (smoothMajorantEpigraph I ν)) B
    (closure_mono sub) isClosed_closure (fun _ _ h=>(true_majorant_core I ν).closed_rules.nn _ h)
    (fun _ h=>true_compact_energy_sublevels ν vol h)
  obtain ⟨u,nn,s,hs⟩:=feas
  exact ⟨u,nn,s,subset_closure hs⟩

#print axioms true_killed_rayleigh_minimizer
end KiwiLean.S0003
