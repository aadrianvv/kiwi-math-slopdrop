import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Extension of a dominated Gram kernel

A second Gram kernel witnesses the domination. Put the three families
on one linear span; the resulting estimate factors the second projection
through the first. No independence of the generators is needed.
-/

set_option autoImplicit false

open Set Filter
open scoped Classical Topology ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Joint

variable {F H ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ι → F} {g : ι → H} {h : ι → F} {c : ℝ}

private theorem gram_slack
    (he : ∀ i j, ⟪g i,g j⟫ + ⟪h i,h j⟫ = (c:ℂ) * ⟪f i,f j⟫)
    {x y : F × H × F}
    (hx : x ∈ Submodule.span ℂ (range (fun i => (f i,g i,h i))))
    (hy : y ∈ Submodule.span ℂ (range (fun i => (f i,g i,h i)))) :
    ⟪x.2.1,y.2.1⟫ + ⟪x.2.2,y.2.2⟫ = (c:ℂ) * ⟪x.1,y.1⟫ := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact he i j
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ a b =>
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left,mul_add,← a,← b]
    abel
  | add_right x y z _ _ _ a b =>
    simp only [Prod.fst_add,Prod.snd_add,inner_add_right,mul_add,← a,← b]
    abel
  | smul_left r x y _ _ a =>
    simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,← mul_add,a]
    ring
  | smul_right r x y _ _ a =>
    simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,← mul_add,a]
    ring

theorem dominated_extension [CompleteSpace H]
    (hd : (Submodule.span ℂ (range f)).topologicalClosure = ⊤)
    (hc : 0 ≤ c) (he : ∀ i j, ⟪g i,g j⟫ + ⟪h i,h j⟫ = (c:ℂ) * ⟪f i,f j⟫) :
    ∃ U : F →L[ℂ] H, ∀ i, U (f i) = g i := by
  let V := Submodule.span ℂ (range (fun i => (f i,g i,h i)))
  let e := (LinearMap.fst ℂ F (H × F)).comp V.subtype
  let p := (LinearMap.fst ℂ H F).comp ((LinearMap.snd ℂ F (H × F)).comp V.subtype)
  have hi (i : ι) : (f i,g i,h i) ∈ V := Submodule.subset_span (mem_range_self i)
  have ha : Submodule.span ℂ (range f) ≤ e.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨(f i,g i,h i),hi i⟩,rfl⟩
  have hd' : DenseRange e := by
    intro x
    have hh : x ∈ (Submodule.span ℂ (range f)).topologicalClosure := by rw [hd]; trivial
    exact closure_mono (show (Submodule.span ℂ (range f) : Set F) ⊆ range e from ha) hh
  have hn (x : V) : ‖p x‖ ≤ Real.sqrt c * ‖e x‖ := by
    have hh := congrArg (RCLike.re : ℂ → ℝ) (gram_slack he x.property x.property)
    rw [map_add,inner_self_eq_norm_sq,inner_self_eq_norm_sq,
      show RCLike.re ((c:ℂ) * ⟪x.val.1,x.val.1⟫) =
        c * RCLike.re ⟪x.val.1,x.val.1⟫ by change (_ : ℂ).re = c * (_ : ℂ).re; simp [Complex.mul_re],
      inner_self_eq_norm_sq] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hc]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hh
  exact ⟨p.extendOfNorm e,fun i =>
    LinearMap.extendOfNorm_eq (f := p) hd' ⟨_,hn⟩ ⟨(f i,g i,h i),hi i⟩⟩

end KiwiLean.R403.Joint
