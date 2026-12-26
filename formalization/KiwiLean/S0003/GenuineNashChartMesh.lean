import KiwiLean.S0003.RellichChartNet
import KiwiLean.S0003.RellichGenuineCell
import KiwiLean.S0003.GenuineNashCellMass
/-! Genuine physical-coordinate mesh with a uniform energy inequality and
overlap independent of the number of cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Classical Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem true_nash_chart_mesh (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν) (o:M):
    ∃ B:Set M,B∈𝓝 o ∧ ∃ R P c:ℝ,0<R ∧ 0≤P ∧ 0<c ∧ ∀τ:ℝ,0<τ→τ<R→
      ∃ (A:Finset E) (U:E→Set M),B⊆⋃i∈A,U i ∧ (∀i∈A,IsCompact (U i)) ∧
        (∀i∈A,c*τ^Module.finrank ℝ E≤ν.real (U i)) ∧
        (∀p:M,(A.filter (fun i=>p∈U i)).card≤3^Module.finrank ℝ E) ∧
        ∀(f h:M→ℝ),ContMDiff I 𝓘(ℝ,ℝ) 1 f → Integrable h ν →
          (∀p,‖mvfderiv I f p‖^2≤h p) →
          ∀i∈A,∃u:ℝ,(∫x in U i,(f x-u)^2 ∂ν)≤P*τ^2*(∫p in U i,h p ∂ν):=by
  classical
  let e:=extChartAt I o
  obtain ⟨R₁,P,p1,p0,sub,_,localGap⟩:=genuine_uniform_cell_gap ν vol o
  obtain ⟨R₂,c,p2,cp,localMass⟩:=true_chart_cell_volume_floor ν vol o
  let R:=min R₁ R₂
  have rp:0<R:=lt_min p1 p2
  have r1:R≤R₁:=min_le_left _ _
  have r2:R≤R₂:=min_le_right _ _
  let C:=closedBall (e o) R
  have nh:e.symm '' C∈𝓝 o:=by
    have H:(e.source ∩ e ⁻¹' ball (e o) R)∈𝓝 o:=Filter.inter_mem (extChartAt_source_mem_nhds (I:=I) o)
      ((continuousAt_extChartAt (I:=I) o).preimage_mem_nhds (Metric.ball_mem_nhds _ rp))
    exact Filter.mem_of_superset H (fun x hx=>⟨e x,ball_subset_closedBall hx.2,e.left_inv hx.1⟩)
  refine ⟨e.symm '' C,nh,R,P,c,rp,p0,cp,?_⟩
  intro τ tp tr
  let s:ℝ≥0:=⟨τ,tp.le⟩
  obtain ⟨A,asc,cover,separated⟩:=finite_separated_compact_net (E:=E) (S:=C)
    (isCompact_closedBall _ _) (r:=s) (by exact_mod_cast tp)
  let U:=fun a:E=>e.symm '' closedBall a τ
  have cmp (i:E) (hi:i∈A):IsCompact (U i):=(localGap i (closedBall_subset_closedBall r1 (asc hi)) τ tp (tr.trans_le r1)).1
  refine ⟨A,U,?_,cmp,fun i hi=>localMass i (closedBall_subset_closedBall r2 (asc hi)) τ tp (tr.trans_le r2),?_,fun f h df hi maj i ai=>(localGap i (closedBall_subset_closedBall r1 (asc ai)) τ tp (tr.trans_le r1)).2 f h df hi maj⟩
  · rintro p ⟨v,hv,rfl⟩
    obtain ⟨i,hi,dist⟩:=cover v hv
    exact Set.mem_iUnion₂.mpr ⟨i,hi,v,dist,rfl⟩
  · intro p
    have read:A.filter (fun i=>p∈U i)⊆A.filter (fun i=>dist (e p) i≤τ):=by
      intro i hi
      obtain ⟨ai,hp⟩:=Finset.mem_filter.mp hi
      obtain ⟨v,vb,ep⟩:=hp
      have vt: v∈e.target:=by
        apply sub
        have di:dist i (e o)≤R:=asc ai
        have dv:dist v i≤τ:=vb
        change dist v (e o)<2*R₁
        linarith [dist_triangle v i (e o)]
      refine Finset.mem_filter.mpr ⟨ai,?_⟩
      rw [←ep,e.right_inv vt]
      exact vb
    exact (Finset.card_le_card read).trans (separated_net_overlap volume A tp separated (e p))

#print axioms true_nash_chart_mesh
end KiwiLean.S0003
