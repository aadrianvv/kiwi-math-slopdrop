import KiwiLean.R405.UniversalFlowFibers
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # The entire abelian affine deck group has one genuine real flow
The positive slopes of the actual deck maps either all equal one, or one
nontrivial slope forces every member to share *the same* boundary center.
Transitivity plus discreteness then identifies every fiber, not merely a
suborbit, with one cyclic translation/dilation orbit. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex
open scoped UpperHalfPlane
noncomputable section

def horizontalStep (t:ℝ) (z:UpperHalfPlane):UpperHalfPlane:=⟨(z:ℂ)+t,by
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,UpperHalfPlane.coe_im];exact z.im_pos⟩

def dilatingStep (c t:ℝ) (z:UpperHalfPlane):UpperHalfPlane:=⟨(Real.exp t:ℂ)*z+((1-Real.exp t)*c:ℝ),by
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
    UpperHalfPlane.coe_im]
  exact mul_pos (Real.exp_pos _) z.im_pos⟩

/-- Algebraic alternatives are deduced from commutation at just one point,
not supplied as global structural assumptions. -/
theorem affine_deck_fibers {X:Type*} [TopologicalSpace X] (p:UpperHalfPlane→X) (hp:IsCoveringMap p)
    (a b:deck p→ℝ) (pos:∀d,0<a d)
    (read:∀d:deck p,∀z:UpperHalfPlane,(((d:UpperHalfPlane ≃ₜ UpperHalfPlane) z):ℂ)=(a d:ℂ)*z+b d)
    (comm:∀d e:deck p,∀z:UpperHalfPlane,(d:UpperHalfPlane≃ₜUpperHalfPlane) ((e:UpperHalfPlane≃ₜUpperHalfPlane) z)=
      (e:UpperHalfPlane≃ₜUpperHalfPlane) ((d:UpperHalfPlane≃ₜUpperHalfPlane) z)) :
    Injective p ∨ (∃T:ℝ,0<T ∧ ∀x y,p x=p y ↔ ∃k:ℤ,horizontalStep (k*T) x=y) ∨
      ∃c T:ℝ,0<T ∧ ∀x y,p x=p y ↔ ∃k:ℤ,dilatingStep c (k*T) x=y := by
  classical
  have rr (d:deck p) (z:UpperHalfPlane):((d:UpperHalfPlane≃ₜUpperHalfPlane) z).re=a d*z.re+b d := by
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      UpperHalfPlane.coe_re] using congrArg Complex.re (read d z)
  have law (s d:deck p):a s*b d+b s=a d*b s+b d:=by
    have h:=congrArg UpperHalfPlane.re (comm s d UpperHalfPlane.I)
    simpa only [rr,UpperHalfPlane.I_re,mul_zero,zero_add] using h
  rcases affine_family_common_center a b law with tr|⟨c,bill⟩
  · have e:=universal_one_parameter_fibers p hp horizontalStep
      (fun z=>UpperHalfPlane.ext (by change (z:ℂ)+(0:ℝ)=z;push_cast;ring))
      (fun s t z=>UpperHalfPlane.ext (by change (z:ℂ)+((s+t:ℝ):ℂ)=((z:ℂ)+t)+s;push_cast;ring))
      UpperHalfPlane.I (by
        apply UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr
        change ContinuousAt (fun t:ℝ=>(UpperHalfPlane.I:ℂ)+(t:ℂ)) 0
        fun_prop)
      (fun t eq=>by
        have h:=congrArg (fun z:UpperHalfPlane=>(z:ℂ)) eq
        change (UpperHalfPlane.I:ℂ)+(t:ℂ)=UpperHalfPlane.I at h
        have hz:(t:ℂ)=0:=by linear_combination h
        exact_mod_cast hz)
      (fun d=>⟨b d,fun z=>UpperHalfPlane.ext (by
        simpa only [horizontalStep,tr,Complex.ofReal_one,one_mul] using read d z)⟩)
    exact e.elim Or.inl (fun h=>Or.inr (Or.inl h))
  · have e:=universal_one_parameter_fibers p hp (dilatingStep c)
      (fun z=>UpperHalfPlane.ext (by simp [dilatingStep]))
      (fun s t z=>UpperHalfPlane.ext (by
        change (Real.exp (s+t):ℂ)*z+(((1-Real.exp (s+t))*c:ℝ):ℂ)=
          (Real.exp s:ℂ)*((Real.exp t:ℂ)*z+(((1-Real.exp t)*c:ℝ):ℂ))+(((1-Real.exp s)*c:ℝ):ℂ)
        rw [Real.exp_add];push_cast;ring))
      UpperHalfPlane.I (by
        apply UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr
        change ContinuousAt (fun t:ℝ=>(Real.exp t:ℂ)*(UpperHalfPlane.I:ℂ)+(((1-Real.exp t)*c:ℝ):ℂ)) 0
        fun_prop)
      (fun t eq=>by
        have h:=congrArg (fun z:UpperHalfPlane=>(z:ℂ).im) eq
        change ((Real.exp t:ℂ)*(UpperHalfPlane.I:ℂ)+(((1-Real.exp t)*c:ℝ):ℂ)).im=(UpperHalfPlane.I:ℂ).im at h
        simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
          add_zero,UpperHalfPlane.coe_im,UpperHalfPlane.I_im,mul_one,Real.exp_eq_one_iff] using h)
      (fun d=>⟨Real.log (a d),fun z=>UpperHalfPlane.ext (by
        change _=(Real.exp (Real.log (a d)):ℂ)*z+(((1-Real.exp (Real.log (a d)))*c:ℝ):ℂ)
        rw [read,Real.exp_log (pos d),bill d])⟩)
    exact e.elim Or.inl (fun h=>Or.inr (Or.inr ⟨c,h⟩))

#print axioms affine_deck_fibers
end
end KiwiLean.R405
