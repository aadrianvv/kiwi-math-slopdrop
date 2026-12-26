import KiwiLean.S0003.GenuineChartPatchMass
import KiwiLean.S0003.RiemannianCoreSelection
/-! Full support and local finiteness of the unnormalized Riemannian
volume from its defining Gram-Jacobian charts, not additional hypotheses.
Every prescribed neighborhood contains a strictly positive, finite
compact neighborhood of its base point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem finite_positive_volume_core (ν:Measure M) (vol:HasRiemannianChartVolume I ν)
    (o:M) {S:Set M} (hs:S∈𝓝 o) :
    ∃ V∈𝓝 o,IsCompact V ∧ V⊆S ∧ 0<ν V ∧ ν V<⊤:=by
  let e:=extChartAt I o
  obtain ⟨R,K,L,rp,_,lp,tg,fw,bk,_,_⟩:=bounded_physical_chart_core (I:=I) o
  have inv:e.symm (e o)=o:=e.left_inv (mem_extChartAt_source o)
  have sh:S∈𝓝 (e.symm (e o)):=inv.symm ▸ hs
  have ee:ContinuousAt e.symm (e o):=continuousAt_extChartAt_symm (I:=I) o
  have ss:e.symm ⁻¹' S∈𝓝 (e o):=ee.preimage_mem_nhds sh
  obtain ⟨s,sp,si⟩:=Metric.mem_nhds_iff.mp ss
  let r:=min R (s/2)
  have pos:0<r:=lt_min rp (half_pos sp)
  let C:=closedBall (e o) r
  let V:=e.symm '' C
  have cmp:IsCompact C:=isCompact_closedBall _ _
  have small:C⊆ball (e o) (2*R):=fun x hx=>mem_ball.mpr ((mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have tiny:C⊆ball (e o) s:=fun x hx=>mem_ball.mpr ((mem_closedBall.mp hx).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have tgt:=small.trans tg
  have read:=true_chart_patch_mass ν vol o C cmp tgt lp
    (fun x hx=>fw x (small hx)) (fun x hx=>bk x (small hx))
  have C0:0<(volume:Measure E) C:=Metric.measure_closedBall_pos volume _ pos
  have Cfin:(volume:Measure E) C<⊤:=cmp.measure_lt_top
  have around:V∈𝓝 o:=by
    have H:(e.source ∩ e ⁻¹' ball (e o) r)∈𝓝 o:=Filter.inter_mem (extChartAt_source_mem_nhds (I:=I) o)
      ((continuousAt_extChartAt (I:=I) o).preimage_mem_nhds (Metric.ball_mem_nhds _ pos))
    exact Filter.mem_of_superset H (fun x hx=>⟨e x,ball_subset_closedBall hx.2,e.left_inv hx.1⟩)
  refine ⟨V,around,cmp.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono tgt),
    ?_,?_,read.2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top Cfin)⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact si (tiny hx)
  · apply lt_of_lt_of_le _ read.1
    exact ENNReal.mul_pos (by exact_mod_cast (inv_pos.mpr (pow_pos lp _)).ne') C0.ne'

theorem true_volume_regular (ν:Measure M) (vol:HasRiemannianChartVolume I ν):
    IsLocallyFiniteMeasure ν ∧ Measure.IsOpenPosMeasure ν:=by
  constructor
  · refine ⟨fun x=>?_⟩
    obtain ⟨V,hV,_,_,_,fin⟩:=finite_positive_volume_core ν vol x (S:=univ) Filter.univ_mem
    exact ⟨V,hV,fin⟩
  · refine ⟨fun O o nn=>?_⟩
    obtain ⟨x,hx⟩:=nn
    obtain ⟨V,_,_,sub,pos,_⟩:=finite_positive_volume_core ν vol x (o.mem_nhds hx)
    exact (pos.trans_le (measure_mono sub)).ne'

#print axioms finite_positive_volume_core
#print axioms true_volume_regular
end KiwiLean.S0003
