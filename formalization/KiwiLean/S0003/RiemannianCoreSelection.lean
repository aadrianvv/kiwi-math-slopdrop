import Mathlib.Geometry.Manifold.Riemannian.Basic
/-! Honest local constants and coordinate balls, chosen from the
continuous Riemannian bundle itself. Each physical core is a compact
neighborhood; bounded forward and reverse differentials hold on the
strictly larger concentric coordinate ball. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I:ModelWithCorners ℝ E H} [I.Boundaryless]
    [PseudoMetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem bounded_physical_chart_core (o:M) :
    let e:=extChartAt I o
    ∃ (R:ℝ) (K L:ℝ≥0),0<R ∧ 0<K ∧ 0<L ∧ ball (e o) (2*R)⊆e.target ∧
      (∀y∈ball (e o) (2*R),‖mfderivWithin 𝓘(ℝ,E) I e.symm (range I) y‖₊≤K) ∧
      (∀y∈ball (e o) (2*R),‖mfderiv I 𝓘(ℝ,E) e (e.symm y)‖₊≤L) ∧
      IsCompact (e.symm '' closedBall (e o) R) ∧ e.symm '' closedBall (e o) R∈𝓝 o:=by
  intro e
  obtain ⟨K,kp,hK⟩:=eventually_norm_mfderivWithin_symm_extChartAt_lt I o
  obtain ⟨L,lp,hL⟩:=eventually_norm_mfderiv_extChartAt_lt I o
  let k:ℝ≥0:=⟨K,kp.le⟩
  let l:ℝ≥0:=⟨L,lp.le⟩
  have nh:𝓝[range I] (e o)=𝓝 (e o):=by rw [I.range_eq_univ,nhdsWithin_univ]
  rw [nh] at hK
  have op: e.symm (e o)=o:=e.left_inv (mem_extChartAt_source o)
  have hc:ContinuousAt e.symm (e o):=continuousAt_extChartAt_symm o
  have hback:∀ᶠ y in 𝓝 (e o),‖mfderiv I 𝓘(ℝ,E) e (e.symm y)‖<L:=by
    have hL' : ∀ᶠ z in 𝓝 (e.symm (e o)),‖mfderiv I 𝓘(ℝ,E) e z‖<L := by rw [op]; exact hL
    exact hc.preimage_mem_nhds hL'
  let S:=e.target ∩ {y|‖mfderivWithin 𝓘(ℝ,E) I e.symm (range I) y‖<K} ∩
    {y|‖mfderiv I 𝓘(ℝ,E) e (e.symm y)‖<L}
  have goodNhds:S∈𝓝 (e o):=Filter.inter_mem (Filter.inter_mem (extChartAt_target_mem_nhds (I:=I) o) hK) hback
  obtain ⟨b,bp,bin⟩:=Metric.mem_nhds_iff.mp goodNhds
  let R:=b/3
  have rp:0<R:=by dsimp only [R];linarith
  have lt0:2*R<b:=by dsimp only [R];linarith
  have good:ball (e o) (2*R)⊆S:=fun x hx=>bin (mem_ball.mpr ((mem_ball.mp hx).trans lt0))
  have tgt:closedBall (e o) R⊆e.target:=fun x hx=>(good (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith)))).1.1
  refine ⟨R,k,l,rp,kp,lp,fun x hx=>(good hx).1.1,fun x hx=>(good hx).1.2.le,
    fun x hx=>(good hx).2.le,?_,?_⟩
  · exact (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm (I:=I) o).mono tgt)
  · have H:(e.source ∩ e ⁻¹' ball (e o) R)∈𝓝 o:=Filter.inter_mem (extChartAt_source_mem_nhds (I:=I) o)
      ((continuousAt_extChartAt (I:=I) o).preimage_mem_nhds (Metric.ball_mem_nhds _ rp))
    exact Filter.mem_of_superset H (fun x hx=>⟨e x,ball_subset_closedBall hx.2,e.left_inv hx.1⟩)

#print axioms bounded_physical_chart_core
end KiwiLean.S0003
