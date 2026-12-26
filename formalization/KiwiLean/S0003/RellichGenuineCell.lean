import KiwiLean.S0003.RiemannianCoreSelection
import KiwiLean.S0003.RiemannianVolumePatch
import KiwiLean.S0003.GenuinePhysicalChartRead
import KiwiLean.S0003.PoincareVolumeTransfer

/-! A coordinate core comes with a Poincaré estimate at *every smaller cell*,
with the physical energy integrated on that cell, and a single distortion
constant for all its centers and radii. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem genuine_uniform_cell_gap (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M):
    let e:=extChartAt I o
    ∃R P:ℝ,0<R ∧ 0≤P ∧ ball (e o) (2*R)⊆e.target ∧
      e.symm '' closedBall (e o) R∈𝓝 o ∧
      ∀ a∈closedBall (e o) R,∀τ:ℝ,0<τ→τ<R→
      let U:=e.symm '' closedBall a τ
      IsCompact U ∧ ∀(f h:M→ℝ),ContMDiff I 𝓘(ℝ,ℝ) 1 f →
      Integrable h ν → (∀p,‖mvfderiv I f p‖^2≤h p) →
      ∃u:ℝ,(∫x in U,(f x-u)^2 ∂ν)≤P*τ^2*(∫p in U,h p ∂ν):=by
  intro e
  let d:=Module.finrank ℝ E
  obtain ⟨R,K,L,rp,_,lp,rt,fb,bb,_,nh⟩:=bounded_physical_chart_core (I:=I) o
  let j:ℝ≥0:=(L^d)⁻¹
  let w:ℝ≥0:=K^d
  let Q:ℝ:=(K:ℝ)^2
  have jp:0<j:=by exact inv_pos.mpr (pow_pos lp _)
  let P:ℝ:=(w:ℝ)*(4*2^d)*(Q/(j:ℝ))
  have p0:0≤P:=by dsimp only [P,Q];positivity
  refine ⟨R,P,rp,p0,rt,nh,?_⟩
  intro a ha τ tp tr U
  let C:=closedBall a τ
  let Ω:=ball (e o) (2*R)
  have cs:C⊆Ω:=by
    intro x hx
    have d1:dist x a≤τ:=hx
    have d2:dist a (e o)≤R:=ha
    change dist x (e o)<2*R
    linarith [dist_triangle x a (e o)]
  have Cc:IsCompact C:=isCompact_closedBall _ _
  refine ⟨Cc.image_of_continuousOn ((continuousOn_extChartAt_symm (I:=I) o).mono (cs.trans rt)),?_⟩
  intro f h df gi major
  have nn (p:M):0≤h p:=(sq_nonneg _).trans (major p)
  have dens (x:E) (hx:x∈C) :
      (j:ℝ≥0∞)≤chartGramDensity I o x ∧ chartGramDensity I o x≤(w:ℝ≥0∞):=
    true_chart_density_window o x (rt (cs hx)) lp (fb x (cs hx)) (bb x (cs hx))
  obtain ⟨Φ,F,fm,fc,_,_,same,grad,push⟩:=true_local_riemannian_chart o Cc cs
    Metric.isOpen_ball (convex_ball _ _) rt f df fb
  let D:=fun x:E=>fderiv ℝ F x
  have hd:∀x,HasFDerivAt F (D x) x:=fun x=>(fc.differentiable one_ne_zero x).hasFDerivAt
  have dc:Continuous D:=fc.continuous_fderiv one_ne_zero
  have id:((volume.restrict C).withDensity (chartGramDensity I o)).map Φ=ν.restrict U:=
    (push volume (chartGramDensity I o)).trans (vol o C Cc (cs.trans rt))
  refine ⟨(∫x in C,F x ∂volume)/volume.real C,?_⟩
  have le:=actual_chart_poincare_transfer (volume:Measure E) ν a tp U Φ fm
    (chartGramDensity I o) j w jp (fun x hx=>(dens x hx).1) (fun x hx=>(dens x hx).2) id f
    df.continuous.measurable F D hd dc (fun x hx=>(same hx).symm)
    h gi.integrableOn nn (sq_nonneg _) (fun x hx=>(grad x hx).trans
      (mul_le_mul_of_nonneg_left (major (Φ x)) (sq_nonneg _)))
  exact le.trans_eq (by dsimp only [P,d];ring)

#print axioms genuine_uniform_cell_gap
end KiwiLean.S0003
