import KiwiLean.Nill.Wave1_1ActiveFaces

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem small_positive_step {I : Type*} (S : Finset I) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 < r i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ≤ r i := by
  classical
  obtain h | h := S.eq_empty_or_nonempty
  · subst S; exact ⟨1,zero_lt_one,by simp⟩
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S r h
    exact ⟨r i,hr i hi,hmin⟩

/-- Every direction respecting the exact active equations at a point in
a section can be followed for a short positive step within the face. -/
theorem activeFace_can_step [Fintype I] (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) {x z : E}
    (hx : x ∈ halfspacePolytope l b ∩ {x | f x = c})
    (hz : f z = 0) (hlz : ∀ i, l i x = b i → l i z = 0) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • z ∈ activeFace l b (halfspacePolytope l b ∩ {x | f x = c}) x := by
  classical
  let N := Finset.univ.filter (fun i => l i x < b i)
  let r (i : I) := (b i - l i x) / (|l i z|+1)
  obtain ⟨ε,hε,hbound⟩ := small_positive_step N r (fun i hi =>
    div_pos (sub_pos.mpr (Finset.mem_filter.mp hi).2) (by positivity))
  have he (i : I) : l i (x+ε • z) = l i x + ε*l i z := by simp
  refine ⟨ε,hε,⟨⟨fun i => ?_,?_⟩,fun i hi => ?_⟩⟩
  · rw [he]
    rcases lt_or_eq_of_le (hx.1 i) with hi | hi
    · have H := (le_div_iff₀ (show 0 < |l i z|+1 by positivity)).mp
        (hbound i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      have H' := mul_le_mul_of_nonneg_left (le_abs_self (l i z)) hε.le
      nlinarith
    · rw [hlz i hi,mul_zero,add_zero,hi]
  · change f (x+ε • z) = c
    rw [map_add,map_smul,hz,smul_zero,add_zero]
    exact hx.2
  · rw [he,hlz i hi,mul_zero,add_zero,hi]

theorem activeFace_vectorSpan_section [Fintype I] (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) {x : E}
    (hx : x ∈ halfspacePolytope l b ∩ {x | f x = c}) :
    vectorSpan ℝ (activeFace l b (halfspacePolytope l b ∩ {x | f x = c}) x) =
      (⨅ i : {i : I // l i x = b i}, (l i).ker) ⊓ f.ker := by
  let F := activeFace l b (halfspacePolytope l b ∩ {x | f x = c}) x
  have hxF : x ∈ F := ⟨hx,fun _ h => h⟩
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hxF]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨(Submodule.mem_iInf _).mpr (fun i => ?_),?_⟩
    · change l i (y-x) = 0
      rw [map_sub,hy.2 i i.property,i.property,sub_self]
    · change f (y-x) = 0
      rw [map_sub,show f y = c from hy.1.2,show f x = c from hx.2,sub_self]
  · rintro z ⟨hzL,hzf⟩
    obtain ⟨ε,hε,hy⟩ := activeFace_can_step l b f c hx hzf
      (fun i hi => ((Submodule.mem_iInf _).mp hzL) ⟨i,hi⟩)
    have H : (x + ε • z)-x ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hy hxF
    rw [show (x+ε • z)-x = ε • z by abel] at H
    have H' := (vectorSpan ℝ F).smul_mem ε⁻¹ H
    rwa [smul_smul,inv_mul_cancel₀ hε.ne',one_smul] at H'

/-- Cutting an active face by a transverse hyperplane reduces its intrinsic
dimension by exactly one. A constant functional does not change it. -/
theorem section_activeFace_rank [Fintype I] [FiniteDimensional ℝ E]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (f : E →ₗ[ℝ] ℝ)
    {x : E} (hx : x ∈ halfspacePolytope l b)
    (hnon : ∃ z ∈ vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x), f z ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ
      (activeFace l b (halfspacePolytope l b ∩ {y | f y = f x}) x)) + 1 =
    Module.finrank ℝ (vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x)) := by
  let W := vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x)
  have hW : W = ⨅ i : {i : I // l i x = b i}, (l i).ker := by
    have H := activeFace_vectorSpan_section l b (0 : E →ₗ[ℝ] ℝ) 0
      (show x ∈ halfspacePolytope l b ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} from ⟨hx,rfl⟩)
    simpa [W] using H
  rw [activeFace_vectorSpan_section l b f (f x) ⟨hx,rfl⟩, ← hW]
  let g := f.comp W.subtype
  have hR : LinearMap.range g = ⊤ := by
    obtain ⟨z,hz,hf⟩ := hnon
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / f z) • (⟨z,hz⟩ : W),?_⟩
    change f ((r / f z) • z) = r
    simp only [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ hf
  have H := g.finrank_range_add_finrank_ker
  rw [hR,finrank_top,Module.finrank_self,add_comm] at H
  have hk : (W ⊓ f.ker).comap W.subtype = g.ker := by
    ext z
    exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩
  have he := (Submodule.comapSubtypeEquivOfLe (show W ⊓ f.ker ≤ W from inf_le_left)).finrank_eq
  rw [hk] at he
  rw [← he]
  exact H

#print axioms activeFace_vectorSpan_section
#print axioms section_activeFace_rank
end KiwiLean.Wave1_1
