import KiwiLean.S0003.GenuineGramOverlap
import KiwiLean.S0003.GenuineVolumeUniqueness
import KiwiLean.S0003.VolumeAtlasGlue
/-! Construction of the actual unnormalized Riemannian volume on every
nonempty compact boundaryless finite-dimensional smooth manifold. The
density is the physical square-root Gram determinant, and the coordinate
law holds on *every* compact patch, not just patches selected to glue.
The global law is unique; no Hausdorff-normalization identification is
used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
    [I.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [CompactSpace M] [Nonempty M]

set_option backward.isDefEq.respectTransparency false in
theorem true_compact_chart_volume_exists_unique : ∃!ν:Measure M,HasRiemannianChartVolume I ν:=by
  classical
  have one (o:M):∃C:Set E,IsCompact C ∧ C⊆(extChartAt I o).target ∧ (extChartAt I o).symm '' C∈𝓝 o:=by
    let e:=extChartAt I o
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (show e.target∈𝓝 (e o) from extChartAt_target_mem_nhds o)
    let C:=closedBall (e o) (r/2)
    refine ⟨C,isCompact_closedBall _ _,fun x hx=>sub (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))),?_⟩
    have hh:(e.source ∩ e ⁻¹' ball (e o) (r/2))∈𝓝 o:=Filter.inter_mem (extChartAt_source_mem_nhds (I:=I) o)
      ((continuousAt_extChartAt (I:=I) o).preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith)))
    exact Filter.mem_of_superset hh (fun x hx=>⟨e x,ball_subset_closedBall hx.2,e.left_inv hx.1⟩)
  choose C cp ct nh using one
  let V:=fun o:M=>(extChartAt I o).symm '' C o
  have vm:∀o,MeasurableSet (V o):=fun o=>((cp o).image_of_continuousOn
    ((continuousOn_extChartAt_symm o).mono (ct o))).measurableSet
  obtain ⟨S,_,cover⟩:=isCompact_univ.elim_nhds_subcover V (fun o _=>nh o)
  have covers (x:M):∃o:S,x∈V o.val:=by
    obtain ⟨z,hz,hx⟩:=mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨z,hz⟩,hx⟩
  have : Nonempty S:=⟨(covers (Classical.choice ‹Nonempty M›)).choose⟩
  obtain ⟨idx,sur⟩:=exists_surjective_nat S
  let a:=fun i:ℕ=>(idx i).val
  let U:=fun i:ℕ=>V (a i)
  let m:=fun i:ℕ=>compactGramPatch I (a i) (C (a i))
  have uc:(⋃i,U i)=univ:=by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨o,ho⟩:=covers x
    obtain ⟨i,hi⟩:=sur o
    exact mem_iUnion.mpr ⟨i,show x∈V (idx i).val from hi.symm ▸ ho⟩
  let ν:=gluedAtlasMeasure U m
  have hv:HasRiemannianChartVolume I ν:=by
    intro o D dp dt
    let B:=(extChartAt I o).symm '' D
    have bm:MeasurableSet B:=(dp.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono dt)).measurableSet
    exact (glued_atlas_patch U (fun i=>vm (a i)) uc m B bm (compactGramPatch I o D)
      (fun i=>true_compact_gram_overlap (a i) o (cp _) (ct _) dp dt)).symm
  exact ⟨ν,hv,fun μ hμ=>chart_volume_unique μ ν hμ hv⟩

#print axioms true_compact_chart_volume_exists_unique
end KiwiLean.S0003

