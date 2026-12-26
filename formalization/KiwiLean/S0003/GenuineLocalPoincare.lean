import KiwiLean.S0003.RiemannianCoreSelection
import KiwiLean.S0003.RiemannianVolumePatch
import KiwiLean.S0003.GenuinePhysicalChartRead
import KiwiLean.S0003.PoincareVolumeTransfer
/-! Local Poincaré for the actual manifold covector and the unnormalized
Riemannian volume in its defining Gram-Jacobian charts. Chart radius,
derivative ratios, smooth extension and anchor are all selected, not
assumed. Different chart centers may have unrelated constants. -/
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
theorem genuine_local_smooth_majorant_gap (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M):
    ∃ U:Set M, IsCompact U ∧ U∈𝓝 o ∧ ∃ P:ℝ,0≤P ∧ ∀(f h:M→ℝ),
      ContMDiff I 𝓘(ℝ,ℝ) 1 f → Integrable h ν → (∀p,‖mvfderiv I f p‖^2≤h p) →
      ∃u:ℝ,(∫x in U,(f x-u)^2 ∂ν)≤P*(∫p,h p ∂ν):=by
  let e:=extChartAt I o
  let d:=Module.finrank ℝ E
  obtain ⟨R,K,L,rp,kp,lp,rt,fb,bb,cmp,nh⟩:=bounded_physical_chart_core (I:=I) o
  let C:=closedBall (e o) R
  let Ω:=ball (e o) (2*R)
  let U:=e.symm '' C
  have Cc:IsCompact C:=isCompact_closedBall _ _
  have cs:C⊆Ω:=fun x hx=>mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  let j:ℝ≥0:=(L^d)⁻¹
  let w:ℝ≥0:=K^d
  let Q:ℝ:=(K:ℝ)^2
  have jp:0<j:=by exact inv_pos.mpr (pow_pos lp _)
  let P:ℝ:=(w:ℝ)*(4*(R^2*2^d))*(Q/(j:ℝ))
  have p0:0≤P:=by dsimp only [P,Q];positivity
  have dens (x:E) (hx:x∈C) :
      (j:ℝ≥0∞)≤chartGramDensity I o x ∧ chartGramDensity I o x≤(w:ℝ≥0∞):=
    true_chart_density_window o x (rt (cs hx)) lp (fb x (cs hx)) (bb x (cs hx))
  refine ⟨U,cmp,nh,P,p0,?_⟩
  intro f h df gi major
  have nn (p:M):0≤h p:=(sq_nonneg _).trans (major p)
  obtain ⟨Φ,F,fm,fc,_,_,same,grad,push⟩:=true_local_riemannian_chart o Cc cs
    (Metric.isOpen_ball) (convex_ball _ _) rt f df fb
  let D:=fun x:E=>fderiv ℝ F x
  have hd:∀x,HasFDerivAt F (D x) x:=fun x=>(fc.differentiable one_ne_zero x).hasFDerivAt
  have dc:Continuous D:=fc.continuous_fderiv one_ne_zero
  have id:((volume.restrict C).withDensity (chartGramDensity I o)).map Φ=ν.restrict U:=
    (push volume (chartGramDensity I o)).trans (vol o C Cc (cs.trans rt))
  refine ⟨(∫x in C,F x ∂volume)/volume.real C,?_⟩
  have le:=actual_chart_poincare_transfer (volume:Measure E) ν (e o) rp U Φ fm
    (chartGramDensity I o) j w jp (fun x hx=>(dens x hx).1) (fun x hx=>(dens x hx).2) id f
    df.continuous.measurable F D hd dc (fun x hx=>(same hx).symm)
    h gi.integrableOn nn (sq_nonneg _) (fun x hx=>(grad x hx).trans
      (mul_le_mul_of_nonneg_left (major (Φ x)) (sq_nonneg _)))
  exact le.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral gi 
    (Filter.Eventually.of_forall nn)) p0)

set_option backward.isDefEq.respectTransparency false in
theorem genuine_local_smooth_volume_gap (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M):
    ∃ U:Set M, IsCompact U ∧ U∈𝓝 o ∧ ∃ P:ℝ,0≤P ∧ ∀(f:M→ℝ),
      ContMDiff I 𝓘(ℝ,ℝ) 1 f → Integrable (fun x=>‖mvfderiv I f x‖^2) ν →
      ∃u:ℝ,(∫x in U,(f x-u)^2 ∂ν)≤P*(∫p,‖mvfderiv I f p‖^2 ∂ν):=by
  obtain ⟨U,cp,nh,P,p,each⟩:=genuine_local_smooth_majorant_gap ν vol o
  exact ⟨U,cp,nh,P,p,fun f df gi=>each f _ df gi (fun _=>le_rfl)⟩

#print axioms genuine_local_smooth_majorant_gap
#print axioms genuine_local_smooth_volume_gap
end KiwiLean.S0003
