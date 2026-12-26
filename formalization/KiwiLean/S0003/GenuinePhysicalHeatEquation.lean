import KiwiLean.S0003.GenuinePhysicalKilledResolvent
import KiwiLean.S0003.PhysicalClosedResolventHeat
import KiwiLean.S0003.ResolventHeatRange
/-! Genuine weak heat on the original Riemannian volume and killed
quadratic form. Membership in the original (nonclosed in L²) energy
domain is obtained at every positive time by the exact resolvent range
identity, not by limit closure of the domain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K:Submodule ℝ H} {Q:NonnegativeQuadraticEnergy K}
local instance completePhysicalHeatClosure : CompleteSpace K.topologicalClosure :=
  K.isClosed_topologicalClosure.completeSpace_coe

theorem ActualShiftedResolvent.physical_positive_weak (S:ActualShiftedResolvent Q) {t:ℝ} (tp:0<t)
    (x:K.topologicalClosure):
    let u:=S.physicalHeat (Real.toNNReal t) x
    let du:=resolventHeatVelocity S.closedR S.closedR_compact S.closedR_selfadjoint t tp x
    ∃v:K,(v:H)=(u:H) ∧ ∀w:K,⟪(du:H),(w:H)⟫= -energyPolar Q.E v w:=by
  intro u du
  have pos (f:K.topologicalClosure):0≤⟪f,S.closedR f⟫:=by
    change 0 ≤ ⟪(f:H),S.R (f:H)⟫
    simpa only [real_inner_comm (S.R (f:H)) (f:H)] using S.positive (f:H)
  have range:S.closedR (u-du)=u:=resolvent_heat_range S.closedR S.closedR_compact
    S.closedR_selfadjoint S.closedR_injective pos S.closedR_contract tp x
  have trace:S.R ((u:H)-(du:H))=(u:H):=congrArg (fun z:K.topologicalClosure=>(z:H)) range
  let v:K:=⟨S.R ((u:H)-(du:H)),S.range_mem _⟩
  refine ⟨v,trace,?_⟩
  intro w
  have weak:=S.weak ((u:H)-(du:H)) w
  change ⟪S.R ((u:H)-(du:H)),(w:H)⟫+energyPolar Q.E v w=⟪(u:H)-(du:H),(w:H)⟫ at weak
  rw [trace,inner_sub_left] at weak
  linarith

section Original
variable {E F M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] (I:ModelWithCorners ℝ E F)
    [I.Boundaryless] [MetricSpace M] [ChartedSpace F M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M]

/-- Every obstacle in the actual compact Riemannian manifold has the positive-time
weak heat of its literal relaxed C¹-avoiding form. This assertion has no compactness,
spectral or semigroup assumptions and makes no Brownian identification. -/
theorem genuine_weak_heat_off_obstacle (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν)
    (A:Set M) :
    let Q:=true_killed_quadratic_core I ν A
    ∃ S:ActualShiftedResolvent Q.effectiveEnergy,∀(t:ℝ)(tp:0<t)(x:Q.domain.topologicalClosure),
      let u:=S.physicalHeat (Real.toNNReal t) x
      let du:=resolventHeatVelocity S.closedR S.closedR_compact S.closedR_selfadjoint t tp x
      ∃v:Q.domain,(v:Lp ℝ 2 ν)=(u:Lp ℝ 2 ν) ∧ ∀w:Q.domain,
        ⟪(du:Lp ℝ 2 ν),(w:Lp ℝ 2 ν)⟫= -energyPolar Q.effectiveEnergy.E v w:=by
  intro Q
  obtain ⟨S⟩:=true_physical_killed_resolvent I ν vol A
  exact ⟨S,fun _ tp x=>S.physical_positive_weak tp x⟩
end Original

#print axioms genuine_weak_heat_off_obstacle
#print axioms ActualShiftedResolvent.physical_positive_weak
end KiwiLean.S0003


