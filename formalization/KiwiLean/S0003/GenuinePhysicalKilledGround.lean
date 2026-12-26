import KiwiLean.S0003.GenuineProperKilledGround
import KiwiLean.S0003.GenuineKilledAffineData
import KiwiLean.S0003.KilledGroundFromAffineMinimum
/-! Genuine weak Dirichlet ground state for each proper closed physical
obstacle of positive volume, with exact original L² normalization and
the true zero-neighborhood killed-core energy. This is a variational
ground state, not an identification of a stochastic path law. -/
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
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M] [ConnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
theorem true_physical_killed_ground (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν)
    (A:Set M) (closed:IsClosed A) (proper:A≠univ) (price:0<ν A):
    let G:=smoothAvoidingEpigraph I ν A
    let K:Submodule ℝ (Lp ℝ 2 ν):=(true_killed_quadratic_core I ν A).domain
    let e:=Lp.const 2 ν (1:ℝ)
    ∃D:AffineKilledData K e,Nonempty (Rayleigh.Ground D.form (AffineKilledData.traceSpace K e)) ∧
      D.mass=ν.real univ ∧ ∀v:K,D.E v=closedEnergy (closure G) (v:Lp ℝ 2 ν):=by
  intro G K e
  obtain ⟨D,m,energy⟩:=genuine_affine_killed_data I ν vol A price
  obtain ⟨u,nrm,att,best⟩:=true_proper_killed_ground I ν vol A closed proper
  let v:K:=⟨u,closedEnergy (closure G) u,att⟩
  have least (w:K) (nw:‖w‖=1):D.E v≤D.E w:=by
    rw [energy,energy]
    exact best (w:Lp ℝ 2 ν) nw w.property
  have par (w z:K): D.E (w+z)+D.E (w-z)=2*D.E w+2*D.E z:=by
    simp only [energy]
    have h:=(true_killed_quadratic_core I ν A).energy_par w z
    simpa only [Submodule.coe_add,Submodule.coe_sub,mul_add] using h
  exact ⟨D,⟨D.ground_of_true_killed_minimum v nrm least par⟩,m,energy⟩

#print axioms true_physical_killed_ground
end KiwiLean.S0003
