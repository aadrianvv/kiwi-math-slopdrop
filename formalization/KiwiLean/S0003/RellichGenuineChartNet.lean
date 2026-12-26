import KiwiLean.S0003.RellichChartNet
import KiwiLean.S0003.RellichGenuineCell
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
theorem true_chart_rank_mesh (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M):
    ∃ B:Set M,B∈𝓝 o ∧ ∃ R P:ℝ,0<R ∧ 0≤P ∧ ∀τ:ℝ,0<τ→τ<R→
      ∃ (A:Finset E) (U:E→Set M),B⊆⋃i∈A,U i ∧ (∀i∈A,IsCompact (U i)) ∧
        (∀p:M,(A.filter (fun i=>p∈U i)).card≤3^Module.finrank ℝ E) ∧
        ∀(f h:M→ℝ),ContMDiff I 𝓘(ℝ,ℝ) 1 f → Integrable h ν →
          (∀p,‖mvfderiv I f p‖^2≤h p) →
          ∀i∈A,∃u:ℝ,(∫x in U i,(f x-u)^2 ∂ν)≤P*τ^2*(∫p in U i,h p ∂ν):=by
  classical
  let e:=extChartAt I o
  obtain ⟨R,P,rp,p0,sub,nh,localGap⟩:=genuine_uniform_cell_gap ν vol o
  let C:=closedBall (e o) R
  refine ⟨e.symm '' C,nh,R,P,rp,p0,?_⟩
  intro τ tp tr
  let s:ℝ≥0:=⟨τ,tp.le⟩
  obtain ⟨A,asc,cover,separated⟩:=finite_separated_compact_net (E:=E) (S:=C)
    (isCompact_closedBall _ _) (r:=s) (by exact_mod_cast tp)
  let U:=fun a:E=>e.symm '' closedBall a τ
  have cmp (i:E) (hi:i∈A):IsCompact (U i):=(localGap i (asc hi) τ tp tr).1
  refine ⟨A,U,?_,cmp,?_,fun f h df hi maj i ai=>(localGap i (asc ai) τ tp tr).2 f h df hi maj⟩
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
        change dist v (e o)<2*R
        linarith [dist_triangle v i (e o)]
      refine Finset.mem_filter.mpr ⟨ai,?_⟩
      rw [←ep,e.right_inv vt]
      exact vb
    exact (Finset.card_le_card read).trans (separated_net_overlap volume A tp separated (e p))

#print axioms true_chart_rank_mesh
end KiwiLean.S0003
