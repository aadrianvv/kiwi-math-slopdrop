import KiwiLean.S0003.SobolevCoreClosure
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Geometry.Manifold.Algebra.LieGroup
/-! Genuine finite-energy smooth functions in the physical manifold's
ambient L² space. Integrable pointwise majorants let the closed epigraph
be formed without postulating measurability of a coordinate choice of
gradient. For any integrable squared gradient its least majorant is
exactly itself. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I:ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    (ν:Measure M) [IsFiniteMeasure ν]

def smoothMajorantEpigraph : Set (Lp ℝ 2 ν × ℝ):=
  {z|∃ (f h:M→ℝ) (hf:MemLp f 2 ν),ContMDiff I 𝓘(ℝ,ℝ) 1 f ∧ Integrable h ν ∧
   (∀x,‖mvfderiv I f x‖^2≤h x) ∧ z.1=hf.toLp f ∧ (1/2:ℝ)*(∫x,h x ∂ν)≤z.2}


set_option backward.isDefEq.respectTransparency false in
theorem true_majorant_core : CoreEpigraph (smoothMajorantEpigraph I ν) (Lp.const 2 ν (1:ℝ)):=by
  constructor
  · refine ⟨0,0,MemLp.zero,contMDiff_const,integrable_zero _ _ _,?_,?_,?_⟩
    · intro x
      change ‖mvfderiv I (fun _:M=>(0:ℝ)) x‖^2≤0
      rw [mvfderiv_const,ContinuousLinearMap.opNorm_zero]
      norm_num
    · simp
    · simp
  · rintro z ⟨f,h,hf,sm,hi,maj,zf,ze⟩
    exact (mul_nonneg (by norm_num) (integral_nonneg (fun x=>(sq_nonneg _).trans (maj x)))).trans ze
  · rintro c z ⟨f,h,hf,sm,hi,maj,zf,ze⟩
    refine ⟨c • f,fun x=>c^2*h x,hf.const_smul c,?_,hi.const_mul _,?_,?_,?_⟩
    · exact ((c • ContinuousLinearMap.id ℝ ℝ).contMDiff).comp sm
    · intro x
      have der:mvfderiv I (c • f) x=c • mvfderiv I f x:=by
        change mvfderiv I ((fun _:M=>c) • f) x=_
        rw [mvfderiv_smul mdifferentiableAt_const (sm.mdifferentiable one_ne_zero x),
          mvfderiv_const]
        simp
      rw [der]
      have comp:‖c • mvfderiv I f x‖^2≤(‖c‖*‖mvfderiv I f x‖)^2:=
        (sq_le_sq₀ (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (norm_nonneg c) (ContinuousLinearMap.opNorm_nonneg _))).mpr (ContinuousLinearMap.opNorm_smul_le c _)
      rw [mul_pow,Real.norm_eq_abs,sq_abs] at comp
      exact comp.trans (mul_le_mul_of_nonneg_left (maj x) (sq_nonneg _))
    · change c • z.1=(hf.const_smul c).toLp (c • f)
      rw [MemLp.toLp_const_smul,zf]
    · rw [integral_const_mul]
      change _ ≤ c^2*z.2
      nlinarith [mul_le_mul_of_nonneg_left ze (sq_nonneg c)]
  · rintro z ⟨f,h,hf,sm,hi,maj,zf,ze⟩
    let j:M→ℝ:=fun _=>1
    have hj:MemLp j 2 ν:=memLp_const _
    have jm:ContMDiff I 𝓘(ℝ,ℝ) 1 j:=contMDiff_const
    refine ⟨j-f,h,hj.sub hf,jm.sub sm,hi,?_,?_,ze⟩
    · intro x
      rw [mvfderiv_sub mdifferentiableAt_const (sm.mdifferentiable one_ne_zero x)]
      simpa only [j,mvfderiv_const,zero_sub,ContinuousLinearMap.opNorm_neg] using maj x
    · change Lp.const 2 ν (1:ℝ)-z.1=(hj.sub hf).toLp (j-f)
      rw [MemLp.toLp_sub hj hf,zf]
      rfl
  · rintro ⟨z,w⟩ ⟨⟨f,h,hf,sm,hi,maj,zf,ze⟩,⟨j,k,hj,sj,ki,minj,wj,we⟩⟩
    refine ⟨f+j,fun x=>2*(h x+k x),hf.add hj,sm.add sj,(hi.add ki).const_mul _,?_,?_,?_⟩
    · intro x
      rw [mvfderiv_add (sm.mdifferentiable one_ne_zero x) (sj.mdifferentiable one_ne_zero x)]
      have b:=ContinuousLinearMap.opNorm_add_le (mvfderiv I f x) (mvfderiv I j x)
      have sq:=sq_le_sq₀ (norm_nonneg (mvfderiv I f x+mvfderiv I j x)) (add_nonneg (norm_nonneg (mvfderiv I f x)) (norm_nonneg (mvfderiv I j x)))
      nlinarith [sq.mpr b,sq_nonneg (‖mvfderiv I f x‖-‖mvfderiv I j x‖),maj x,minj x]
    · change z.1+w.1=(hf.add hj).toLp (f+j)
      change z.1=hf.toLp f at zf
      change w.1=hj.toLp j at wj
      rw [MemLp.toLp_add hf hj,zf,wj]
    · rw [integral_const_mul,integral_add hi ki]
      change _≤2*(z.2+w.2)
      linarith

#print axioms true_majorant_core
end KiwiLean.S0003
