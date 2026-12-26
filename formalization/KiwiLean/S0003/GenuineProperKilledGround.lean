import KiwiLean.S0003.GenuineKilledRayleighGround
import KiwiLean.S0003.GenuineAvoidingBump
import KiwiLean.S0003.GenuineKilledQuadratic
import KiwiLean.S0003.GenuineVolumeSupport
/-! An actual normalized minimizer of relaxed physical Dirichlet energy
away from a proper closed obstacle. The nonzero feasible state comes from
a genuine smooth bump in the complement; no feasible-state assumption. -/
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
theorem true_proper_killed_ground (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν)
    (A:Set M) (closed:IsClosed A) (proper:A≠univ):
    let B:=closure (smoothAvoidingEpigraph I ν A)
    ∃u:Lp ℝ 2 ν,‖u‖=1 ∧ (u,closedEnergy B u)∈B ∧
      ∀v:Lp ℝ 2 ν,‖v‖=1→(energyFiber B v).Nonempty→closedEnergy B u≤closedEnergy B v:=by
  apply true_killed_rayleigh_minimizer I ν vol A
  obtain ⟨o,oh⟩:=(Set.ne_univ_iff_exists_notMem A).mp proper
  let : Measure.IsOpenPosMeasure ν:=(true_volume_regular ν vol).2
  obtain ⟨z,nz,s,hs⟩:=genuine_avoiding_finite_bump (I:=I) ν A closed o oh
  let c:ℝ:=‖z‖⁻¹
  have np:0<‖z‖:=norm_pos_iff.mpr nz
  have u:‖c • z‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr np.le),inv_mul_cancel₀ np.ne']
  exact ⟨c • z,u,c^2*s,(true_killed_quadratic_core I ν A).smul c hs⟩

#print axioms true_proper_killed_ground
end KiwiLean.S0003
