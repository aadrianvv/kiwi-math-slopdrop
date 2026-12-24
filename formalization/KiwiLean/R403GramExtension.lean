import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Isometric extension from matching Gram kernels

The closed linear span of pairs (fᵢ,gᵢ) is a graph: on it both
coordinate projections have the same norm. When the fᵢ span densely
the first projection is surjective, so the second gives the desired
isometric embedding. No independence of the families is needed.
-/

set_option autoImplicit false

open Set Filter
open scoped Classical Topology ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Joint

variable {F H ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ι → F} {g : ι → H}

private theorem gram_span (h : ∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫)
    {x y : F × H}
    (hx : x ∈ Submodule.span ℂ (range (fun i => (f i, g i))))
    (hy : y ∈ Submodule.span ℂ (range (fun i => (f i, g i)))) :
    ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫ := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact h i j
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ a b => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, a, b]
  | add_right x y z _ _ _ a b => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, a, b]
  | smul_left r x y _ _ a => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, a]
  | smul_right r x y _ _ a => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, a]

theorem gram_extension [CompleteSpace F] [CompleteSpace H]
    (hd : (Submodule.span ℂ (range f)).topologicalClosure = ⊤)
    (h : ∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫) :
    ∃ U : F →ₗᵢ[ℂ] H, ∀ i, U (f i) = g i := by
  let V := Submodule.span ℂ (range (fun i => (f i, g i)))
  let W := V.topologicalClosure
  have he : ∀ x ∈ W, ‖x.1‖ = ‖x.2‖ := by
    have hc : IsClosed {x : F × H | ‖x.1‖ = ‖x.2‖} :=
      isClosed_eq continuous_fst.norm continuous_snd.norm
    have ha : (V : Set (F × H)) ⊆ {x | ‖x.1‖ = ‖x.2‖} := by
      intro x hx
      have hh := congrArg (RCLike.re : ℂ → ℝ) (gram_span h hx hx)
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hh
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
    exact fun _ hx => closure_minimal ha hc hx
  let q : W →ₗᵢ[ℂ] F := {
    toLinearMap := (LinearMap.fst ℂ F H).comp W.subtype
    norm_map' := by
      intro x
      change ‖x.val.1‖ = max ‖x.val.1‖ ‖x.val.2‖
      rw [he _ x.property, max_self] }
  have hm (i : ι) : (f i, g i) ∈ W :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))
  have hs : Function.Surjective q := by
    have ha : Submodule.span ℂ (range f) ≤ q.toLinearMap.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(f i,g i), hm i⟩, rfl⟩
    have hb : (Submodule.span ℂ (range f)).topologicalClosure ≤ q.toLinearMap.range :=
      closure_minimal ha q.isometry.isClosedEmbedding.isClosed_range
    rw [hd, top_le_iff] at hb
    exact LinearMap.range_eq_top.mp hb
  let e := LinearIsometryEquiv.ofSurjective q hs
  let p : W →ₗᵢ[ℂ] H := {
    toLinearMap := (LinearMap.snd ℂ F H).comp W.subtype
    norm_map' := by
      intro x
      change ‖x.val.2‖ = max ‖x.val.1‖ ‖x.val.2‖
      rw [he _ x.property, max_self] }
  refine ⟨p.comp e.symm.toLinearIsometry, fun i => ?_⟩
  have hx : e.symm (f i) = ⟨(f i, g i), hm i⟩ := e.symm_apply_eq.mpr rfl
  change p (e.symm (f i)) = g i
  rw [hx]
  rfl

end KiwiLean.R403.Joint

