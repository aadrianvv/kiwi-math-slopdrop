import KiwiLean.S0003.RiemannianVolumePatch
/-! Uniqueness of the actual Gram-density volume on a compact boundaryless
manifold. No global chart, orientation, full-support assumption, chosen
partition of unity, or a-priori normalization constant enters. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold Filter
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [CompactSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)]

theorem chart_volume_unique (ν μ:Measure M) (hν:HasRiemannianChartVolume I ν)
    (hμ:HasRiemannianChartVolume I μ):ν=μ:=by
  classical
  have one (o:M):∃U:Set M,U∈𝓝 o ∧ ν.restrict U=μ.restrict U:=by
    let e:=extChartAt I o
    have H:e.target∈𝓝 (e o):=extChartAt_target_mem_nhds o
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp H
    let C:=closedBall (e o) (r/2)
    have cp:IsCompact C:=isCompact_closedBall _ _
    have tg:C⊆e.target:=fun x hx=>sub (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith)))
    have nh:e.symm '' C∈𝓝 o:=by
      have hh:(e.source ∩ e ⁻¹' ball (e o) (r/2))∈𝓝 o:=Filter.inter_mem (extChartAt_source_mem_nhds (I:=I) o)
        ((continuousAt_extChartAt (I:=I) o).preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith)))
      exact Filter.mem_of_superset hh (fun x hx=>⟨e x,ball_subset_closedBall hx.2,e.left_inv hx.1⟩)
    exact ⟨e.symm '' C,nh,(hν o C cp tg).symm.trans (hμ o C cp tg)⟩
  choose U nh eq using one
  obtain ⟨S,_,cover⟩:=isCompact_univ.elim_nhds_subcover U (fun x _=>nh x)
  have both:ν.restrict (⋃i∈S,U i)=μ.restrict (⋃i∈S,U i):=
    Measure.restrict_biUnion_finset_congr.2 (fun i _=>eq i)
  rwa [Set.eq_univ_of_univ_subset cover,Measure.restrict_univ,Measure.restrict_univ] at both

#print axioms chart_volume_unique
end KiwiLean.S0003

