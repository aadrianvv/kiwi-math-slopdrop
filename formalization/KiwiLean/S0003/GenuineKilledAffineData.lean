import KiwiLean.S0003.GenuineKilledQuadratic
import KiwiLean.S0003.GenuineKilledTrace
import KiwiLean.S0003.KilledAffineForm
import KiwiLean.S0003.PhysicalMassOfOne
import KiwiLean.S0003.GenuineCompactPoincare
import KiwiLean.S0003.PoincareLpClosure
/-! Construct the form of the actual killed Dirichlet problem plus its
physical constant. A genuine positive-volume obstacle excludes the
constant from the killed Sobolev domain. Variance on the enlargement is
the original Gram-volume L² variance; the killed energy remains exact. -/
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
theorem genuine_affine_killed_data (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν)
    (A:Set M) (price:0<ν A):
    let G:=smoothAvoidingEpigraph I ν A
    let K:Submodule ℝ (Lp ℝ 2 ν):=(true_killed_quadratic_core I ν A).domain
    ∃D:AffineKilledData K (Lp.const 2 ν (1:ℝ)),
      D.mass=ν.real univ ∧ ∀v:K,D.E v=closedEnergy (closure G) (v:Lp ℝ 2 ν):=by
  intro G K
  let _ : Measure.IsOpenPosMeasure ν:=(true_volume_regular ν vol).2
  have vp:0<ν.real univ:=ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne' (measure_ne_top ν univ)
  let one:=Lp.const 2 ν (1:ℝ)
  let Q:=true_killed_quadratic_core I ν A
  have apart:one∉K:=by
    rintro ⟨s,hs⟩
    exact true_killed_constant_excluded I ν A price s hs
  obtain ⟨C,cp,gap⟩:=true_compact_majorant_poincare ν vol
  let g:=(2*C)⁻¹
  have gp:0<g:=by dsimp only [g];positivity
  have cOne:constantOneL2 ν=one:=by simp only [one,constantOneL2,indicatorConstLp_univ]
  have low:∀z∈G,g*(‖z.1‖^2-(inner ℝ one z.1)^2/ν.real univ)≤z.2:=by
    rintro z ⟨f,h,hf,sm,hi,maj,zf,ze,_⟩
    have fi:Integrable f ν:=by rw [←integrableOn_univ];exact sm.continuous.continuousOn.integrableOn_compact isCompact_univ
    rw [zf,←cOne,←true_l2_variance ν vp f hf fi]
    change (2*C)⁻¹*_≤_
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
    nlinarith [gap f h sm hi maj,mul_le_mul_of_nonneg_left ze cp.le]
  have all:∀u:K,g*(‖(u:Lp ℝ 2 ν)‖^2-(inner ℝ one (u:Lp ℝ 2 ν))^2/ν.real univ)
      ≤closedEnergy (closure G) (u:Lp ℝ 2 ν):=by
    intro u
    rw [←cOne]
    apply actual_closed_core_gap ν G (g:=g)
    · simpa only [cOne] using low
    · exact u.property
  exact ⟨⟨apart,ν.real univ,vp,mass_of_one ν,g,gp,
    fun u=>closedEnergy (closure G) (u:Lp ℝ 2 ν),
    fun u=>Q.closed.pos _ (Q.attained u),fun c u=>Q.energy_smul c u,all⟩,rfl,fun _=>rfl⟩

omit [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M] in
theorem physical_obstacle_positive (ν:Measure M) (vol:HasRiemannianChartVolume I ν)
    {A:Set M} {p:M} {r:ℝ} (hr:0<r) (inc:ball p r⊆A):0<ν A:=by
  let _ : Measure.IsOpenPosMeasure ν:=(true_volume_regular ν vol).2
  exact (Metric.measure_ball_pos ν p hr).trans_le (measure_mono inc)

#print axioms genuine_affine_killed_data
#print axioms physical_obstacle_positive
end KiwiLean.S0003
