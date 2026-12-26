import KiwiLean.S0003.ClosedQuadraticDomain
import KiwiLean.S0003.GenuineSmoothPolarization
import KiwiLean.S0003.SmoothAvoidingCore
/-! Genuine physical quadratic energy both before and after killing by any
fixed obstacle. The smooth tests vanish on an open neighborhood. In particular
the parallelogram law is an equality on each real effective domain, not an
inequality for surrogate majorant costs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter MeasureTheory Manifold
open scoped Bundle Manifold ContDiff Topology RealInnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] (I:ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [OpensMeasurableSpace M] [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

theorem full_smooth_quadratic_core (ν:Measure M) [IsFiniteMeasure ν]:
    QuadraticCore (smoothMajorantEpigraph I ν):=by
  let h:=true_majorant_core I ν
  exact ⟨h.zero,h.nn,h.smul,fun z hz w hw=>genuine_smooth_paired_heights ν z w hz hw⟩

set_option backward.isDefEq.respectTransparency false in
theorem true_killed_paired_heights (ν:Measure M) [IsFiniteMeasure ν] (A:Set M):
    PairedHeights (smoothAvoidingEpigraph I ν A):=by
  rintro z ⟨f,h,hf,sf,hi,fh,zf,zh,U,uo,au,uz⟩ w ⟨g,k,hg,sg,ki,gk,wg,wk,V,vo,av,vz⟩
  let p:=fun x=>‖mvfderiv I (f+g) x‖^2
  let m:=fun x=>‖mvfderiv I (f-g) x‖^2
  obtain ⟨pi,mi,val⟩:=true_two_smooth_heights ν sf sg hi ki fh gk
  refine ⟨(1/2:ℝ)*(∫x,p x ∂ν),(1/2:ℝ)*(∫x,m x ∂ν),?_,?_,?_⟩
  · refine ⟨f+g,p,hf.add hg,sf.add sg,pi,fun _=>le_rfl,?_,le_rfl,
      U∩V,uo.inter vo,fun x hx=>⟨au hx,av hx⟩,?_⟩
    · change z.1+w.1=(hf.add hg).toLp (f+g)
      rw [MemLp.toLp_add hf hg,zf,wg]
    · intro x hx
      change f x+g x=0
      rw [uz hx.1,vz hx.2]
      simp
  · refine ⟨f-g,m,hf.sub hg,sf.sub sg,mi,fun _=>le_rfl,?_,le_rfl,
      U∩V,uo.inter vo,fun x hx=>⟨au hx,av hx⟩,?_⟩
    · change z.1-w.1=(hf.sub hg).toLp (f-g)
      rw [MemLp.toLp_sub hf hg,zf,wg]
    · intro x hx
      change f x-g x=0
      rw [uz hx.1,vz hx.2]
      simp
  · change (∫x,p x ∂ν)+(∫x,m x ∂ν)≤_ at val
    linarith

set_option backward.isDefEq.respectTransparency false in
theorem true_killed_quadratic_core (ν:Measure M) [IsFiniteMeasure ν] (A:Set M):
    QuadraticCore (smoothAvoidingEpigraph I ν A):=by
  refine ⟨?_,?_,?_,true_killed_paired_heights I ν A⟩
  · refine ⟨0,0,MemLp.zero,contMDiff_const,integrable_zero _ _ _,?_,?_,?_,
      univ,isOpen_univ,subset_univ A,fun _ _=>rfl⟩
    · intro x
      change ‖mvfderiv I (fun _:M=>(0:ℝ)) x‖^2≤0
      rw [mvfderiv_const,ContinuousLinearMap.opNorm_zero]
      norm_num
    · simp
    · simp
  · rintro z ⟨_,_,_,_,_,maj,_,ze,_⟩
    exact (mul_nonneg (by norm_num) (integral_nonneg (fun x=>(sq_nonneg _).trans (maj x)))).trans ze
  · rintro c z ⟨f,h,hf,sm,hi,maj,zf,ze,U,uo,au,zero⟩
    refine ⟨c • f,fun x=>c^2*h x,hf.const_smul c,?_,hi.const_mul _,?_,?_,?_,U,uo,au,?_⟩
    · exact ((c • ContinuousLinearMap.id ℝ ℝ).contMDiff).comp sm
    · intro x
      have der:mvfderiv I (c • f) x=c • mvfderiv I f x:=by
        change mvfderiv I ((fun _:M=>c) • f) x=_
        rw [mvfderiv_smul mdifferentiableAt_const (sm.mdifferentiable one_ne_zero x),mvfderiv_const]
        simp
      rw [der]
      have comp:‖c • mvfderiv I f x‖^2≤(‖c‖*‖mvfderiv I f x‖)^2:=
        (sq_le_sq₀ (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (norm_nonneg c) (ContinuousLinearMap.opNorm_nonneg _))).mpr (ContinuousLinearMap.opNorm_smul_le c _)
      rw [mul_pow,Real.norm_eq_abs,sq_abs] at comp
      exact comp.trans (mul_le_mul_of_nonneg_left (maj x) (sq_nonneg c))
    · change c • z.1=(hf.const_smul c).toLp (c • f)
      rw [MemLp.toLp_const_smul,zf]
    · rw [integral_const_mul]
      change _≤c^2*z.2
      nlinarith [mul_le_mul_of_nonneg_left ze (sq_nonneg c)]
    · intro x hx
      change c • f x = (0:ℝ)
      rw [zero hx]
      exact smul_zero _

#print axioms full_smooth_quadratic_core
#print axioms true_killed_paired_heights
#print axioms true_killed_quadratic_core
end KiwiLean.S0003

