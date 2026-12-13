import KiwiLean.P9a.AxisTangency

/-! A supporting unit normal at each vertex, including for lower-dimensional
hulls and singleton hulls. -/
namespace KiwiLean.P9a.Geometry
open Set
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {v n : E}

private theorem normalize_support (hn : n ≠ 0) (hv : v ∈ F)
    (h : ∀ x ∈ F, ⟪n,x-v⟫ ≤ 0) :
    ∃ m, Supports (convexHull ℝ F) v m := by
  have hh : convexHull ℝ F ⊆ {x : E | ⟪n,x⟫ ≤ ⟪n,v⟫} := by
    refine convexHull_min ?_ (convex_halfSpace_le (innerₗ E n).isLinear _)
    intro x hx
    have hh' := h x hx
    rw [inner_sub_right] at hh'
    exact sub_nonpos.mp hh'
  have hp := norm_pos_iff.mpr hn
  refine ⟨‖n‖⁻¹ • n, subset_convexHull ℝ _ hv, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  intro x hx
  rw [real_inner_smul_left, inner_sub_right]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hh hx))

theorem exists_support [Nontrivial E] (hf : F.Finite)
    (hv : v ∈ (convexHull ℝ F).extremePoints ℝ) :
    ∃ m, Supports (convexHull ℝ F) v m := by
  have hvF := extremePoints_convexHull_subset hv
  rcases (F \ {v}).eq_empty_or_nonempty with hem | hne
  · obtain ⟨n, hn⟩ := exists_ne (0 : E)
    refine normalize_support hn hvF ?_
    intro x hx
    have he : x = v := by
      by_contra hxv
      exact Set.notMem_empty x (hem ▸ (show x ∈ F \ {v} from ⟨hx, hxv⟩))
    simp [he]
  have hc := convex_convexHull ℝ (F \ {v})
  have hk := (hf.subset (sdiff_subset (s := F) (t := {v}))).isCompact_convexHull ℝ
  obtain ⟨p, hp, h⟩ := closest_point hc hk (hne.mono (subset_convexHull ℝ _)) v
  have hd : v ∉ convexHull ℝ (F \ {v}) := by
    have hs := ((convex_convexHull ℝ F).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hv).2
    exact fun hv' ↦ hs (convexHull_mono (sdiff_subset_sdiff_left (subset_convexHull ℝ F)) hv')
  have hn : v-p ≠ 0 := sub_ne_zero.mpr (fun he ↦ hd (he.symm ▸ hp))
  refine normalize_support hn hvF ?_
  intro x hx
  by_cases he : x = v
  · simp [he]
  have hh := h x (subset_convexHull ℝ _ (show x ∈ F \ {v} from ⟨hx, he⟩))
  rw [show x-v = (x-p) - (v-p) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  exact sub_nonpos.mpr (hh.trans (sq_nonneg _))

#print axioms exists_support
end
end KiwiLean.P9a.Geometry
