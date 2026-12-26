import KiwiLean.S0003.GenuineCovectorMeasure
import KiwiLean.S0003.SmoothCoreMajorant
import Mathlib.Analysis.InnerProductSpace.Dual
/-! Genuine physical polarization. The *original* covectors of the two test
functions are duals of one and the same Riemannian tangent Hilbert space.
Their two output energies are simultaneously attainable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter MeasureTheory Manifold
open scoped Bundle Manifold ContDiff Topology RealInnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace

theorem covector_parallelogram {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (f g:StrongDual ℝ V):
    ‖f+g‖^2+‖f-g‖^2=2*(‖f‖^2+‖g‖^2):=by
  let T:=(InnerProductSpace.toDual ℝ V).symm
  have P:=parallelogram_law_with_norm ℝ (T f) (T g)
  simpa only [←map_add,←map_sub,LinearIsometryEquiv.norm_map] using P

variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I:ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [OpensMeasurableSpace M] [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem true_two_smooth_heights (ν:Measure M) {f g h k:M→ℝ}
    (sf:ContMDiff I 𝓘(ℝ,ℝ) 1 f) (sg:ContMDiff I 𝓘(ℝ,ℝ) 1 g)
    (hi:Integrable h ν) (ki:Integrable k ν) (fh:∀x,‖mvfderiv I f x‖^2≤h x)
    (gk:∀x,‖mvfderiv I g x‖^2≤k x):
    let p:=fun x=>‖mvfderiv I (f+g) x‖^2
    let m:=fun x=>‖mvfderiv I (f-g) x‖^2
    Integrable p ν ∧ Integrable m ν ∧
      (∫x,p x ∂ν)+(∫x,m x ∂ν)≤2*((∫x,h x ∂ν)+(∫x,k x ∂ν)):=by
  intro p m
  have pp (x:M):0≤p x:=sq_nonneg _
  have mp (x:M):0≤m x:=sq_nonneg _
  have price (x:M):p x+m x≤2*(h x+k x):=by
    dsimp only [p,m]
    rw [mvfderiv_add (sf.mdifferentiable one_ne_zero x) (sg.mdifferentiable one_ne_zero x),
      mvfderiv_sub (sf.mdifferentiable one_ne_zero x) (sg.mdifferentiable one_ne_zero x),
      covector_parallelogram]
    linarith [fh x,gk x]
  have hi':Integrable (fun x=>2*(h x+k x)) ν:=(hi.add ki).const_mul _
  have pi:Integrable p ν:=true_covector_density_integrable ν (sf.add sg) hi'
    (fun x=>(le_add_of_nonneg_right (mp x)).trans (price x))
  have mi:Integrable m ν:=true_covector_density_integrable ν (sf.sub sg) hi'
    (fun x=>(le_add_of_nonneg_left (pp x)).trans (price x))
  refine ⟨pi,mi,?_⟩
  have bound:=integral_mono (pi.add mi) hi' price
  change (∫x,p x+m x ∂ν)≤∫x,2*(h x+k x) ∂ν at bound
  rwa [integral_add pi mi,integral_const_mul,integral_add hi ki] at bound

set_option backward.isDefEq.respectTransparency false in
theorem genuine_smooth_paired_heights (ν:Measure M) [IsFiniteMeasure ν]
    (z w:Lp ℝ 2 ν × ℝ) (hz:z∈smoothMajorantEpigraph I ν) (hw:w∈smoothMajorantEpigraph I ν):
    ∃s t:ℝ,(z.1+w.1,s)∈smoothMajorantEpigraph I ν ∧
      (z.1-w.1,t)∈smoothMajorantEpigraph I ν ∧ s+t≤2*(z.2+w.2):=by
  obtain ⟨f,h,hf,sf,hi,fh,zf,zh⟩:=hz
  obtain ⟨g,k,hg,sg,ki,gk,wg,wk⟩:=hw
  let p:=fun x=>‖mvfderiv I (f+g) x‖^2
  let m:=fun x=>‖mvfderiv I (f-g) x‖^2
  obtain ⟨pi,mi,price⟩:=true_two_smooth_heights ν sf sg hi ki fh gk
  refine ⟨(1/2:ℝ)*(∫x,p x ∂ν),(1/2:ℝ)*(∫x,m x ∂ν),?_,?_,?_⟩
  · refine ⟨f+g,p,hf.add hg,sf.add sg,pi,fun _=>le_rfl,?_,le_rfl⟩
    change z.1+w.1=(hf.add hg).toLp (f+g)
    rw [MemLp.toLp_add hf hg,zf,wg]
  · refine ⟨f-g,m,hf.sub hg,sf.sub sg,mi,fun _=>le_rfl,?_,le_rfl⟩
    change z.1-w.1=(hf.sub hg).toLp (f-g)
    rw [MemLp.toLp_sub hf hg,zf,wg]
  · change (∫x,p x ∂ν)+(∫x,m x ∂ν)≤_ at price
    linarith

#print axioms covector_parallelogram
#print axioms true_two_smooth_heights
#print axioms genuine_smooth_paired_heights
end KiwiLean.S0003

