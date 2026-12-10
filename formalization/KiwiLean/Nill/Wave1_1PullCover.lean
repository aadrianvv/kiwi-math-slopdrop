import KiwiLean.Nill.Wave1_1PullComplex
import KiwiLean.Nill.Wave1_1FacetRestriction

open Set
namespace KiwiLean.Wave1_1

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder I]

def vertexHull (v : I → E) (V : Finset I) : Set E :=
  convexHull ℝ (v '' (V : Set I))

noncomputable def incidence (v : I → E) (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (V : Finset I) (j : J) : Finset I :=
  open Classical in V.filter (fun i => l j (v i) = b j)

omit [LinearOrder I] in
theorem coneAt_convexHull (a : E) (S : Set E) :
    coneAt a (convexHull ℝ S) = convexHull ℝ (insert a S) := by
  obtain rfl | hn := S.eq_empty_or_nonempty
  · simp [coneAt]
  · rw [convexHull_insert hn]
    apply union_eq_right.mpr
    exact subset_convexJoin_left (hn.mono (subset_convexHull ℝ _))

theorem vertexHull_insert (v : I → E) (a : I) (S : Finset I) :
    vertexHull v (insert a S) = coneAt (v a) (vertexHull v S) := by
  unfold vertexHull
  rw [Finset.coe_insert, Set.image_insert_eq,coneAt_convexHull]

omit [LinearOrder I] in
theorem vertexHull_mono (v : I → E) {S T : Finset I} (h : S ⊆ T) :
    vertexHull v S ⊆ vertexHull v T := convexHull_mono (image_mono h)

theorem vertexHull_restrict (v : I → E) (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (V W : Finset I) (hWV : W ⊆ V)
    (hP : vertexHull v V = halfspacePolytope l b) (j : J) :
    vertexHull v (W ∩ incidence v l b V j) = vertexHull v W ∩ supportedFacet l b j := by
  have hS : vertexHull v W ⊆ halfspacePolytope l b := hP ▸ vertexHull_mono v hWV
  unfold vertexHull
  have he : v '' (↑(W ∩ incidence v l b V j) : Set I) =
      (v '' (W : Set I)) ∩ {x | l j x = b j} := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := Finset.mem_inter.mp hi
      exact ⟨⟨i,h.1,rfl⟩,(Finset.mem_filter.mp h.2).2⟩
    · rintro ⟨⟨i,hi,rfl⟩,hc⟩
      exact ⟨i,Finset.mem_inter.mpr ⟨hi,Finset.mem_filter.mpr ⟨hWV hi,hc⟩⟩,rfl⟩
  rw [he,convexHull_exposed_eq _ (l j) (b j)
    (by rintro _ ⟨i,hi,rfl⟩; exact hS (subset_convexHull ℝ _ ⟨i,hi,rfl⟩) j)]
  ext x
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,⟨hS hx,h⟩⟩,fun ⟨hx,h⟩ => ⟨hx,h.2⟩⟩

omit [LinearOrder I] in
theorem exposed_supportedFacet [FiniteDimensional ℝ E] (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) (j : J) :
    IsExposed ℝ (halfspacePolytope l b) (supportedFacet l b j) := by
  rintro ⟨a,ha⟩
  have ha' : l j a = b j := ha.2
  refine ⟨(l j).toContinuousLinearMap,?_⟩
  ext x
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,fun y hy => (hy j).trans_eq h.symm⟩,
    fun ⟨hx,h⟩ => ⟨hx,(hx j).antisymm (ha' ▸ h a ha.1)⟩⟩

theorem pullComplex_covers [Fintype J] [FiniteDimensional ℝ E]
    (v : I → E) (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (hbounded : ∃ R : ℝ, ∀ x ∈ halfspacePolytope l b, ‖x‖ ≤ R)
    (V W : Finset I) (hWV : W ⊆ V) (hP : vertexHull v V = halfspacePolytope l b)
    (hface : IsExposed ℝ (halfspacePolytope l b) (vertexHull v W)) :
    vertexHull v W = ⋃ σ : pullComplex (incidence v l b V) W, vertexHull v σ.1 := by
  classical
  let A := incidence v l b V
  apply Subset.antisymm
  swap
  · apply iUnion_subset
    rintro ⟨σ,hσ⟩
    exact vertexHull_mono v (pullComplex_vertices A hσ)
  obtain rfl | h := W.eq_empty_or_nonempty
  · simp [vertexHull]
  let a := W.min' h
  have ha : a ∈ W := Finset.min'_mem _ _
  have hva : v a ∈ vertexHull v W := subset_convexHull ℝ _ ⟨a,ha,rfl⟩
  obtain ⟨f,c,hf,he⟩ := exposed_normal_form hface ⟨_,hva⟩
  have hPyr := coning_exposed_sections l b hbounded f.toLinearMap c he hva
  rw [hPyr]
  apply union_subset
  · intro x hx
    have hσ : ({a} : Finset I) ∈ pullComplex A W :=
      (mem_pullComplex_nonempty A W h _).mpr (Or.inl (Finset.Subset.refl _))
    apply mem_iUnion.mpr
    refine ⟨⟨{a},hσ⟩,?_⟩
    simpa [vertexHull] using hx
  · apply iUnion_subset
    rintro ⟨j,hj⟩ x hx
    have hAj : a ∉ A j := fun H => hj.ne ((Finset.mem_filter.mp H).2)
    have hrestrict := vertexHull_restrict v l b V W hWV hP j
    have hface' : IsExposed ℝ (halfspacePolytope l b) (vertexHull v (W ∩ A j)) :=
      hrestrict ▸ hface.inter (exposed_supportedFacet l b j)
    have ih := pullComplex_covers v l b hbounded V (W ∩ A j)
      (Finset.inter_subset_left.trans hWV) hP hface'
    have hw : vertexHull v W ∩ supportedFacet l b j =
      ⋃ τ : pullComplex A (W ∩ A j), vertexHull v τ.1 := hrestrict.symm.trans ih
    have hσ (τ : Finset I) (hτ : τ ∈ pullComplex A (W ∩ A j)) :
        insert a τ ∈ pullComplex A W :=
      (mem_pullComplex_nonempty A W h _).mpr (Or.inr ⟨j,hAj,τ,hτ,Finset.Subset.refl _⟩)
    by_cases H : x = v a
    · subst x
      let τ : Finset I := ∅
      have ht : τ ∈ pullComplex A (W ∩ A j) := empty_mem_pullComplex _ _
      exact mem_iUnion.mpr ⟨⟨insert a τ,hσ τ ht⟩, by rw [vertexHull_insert]; simp [coneAt]⟩
    · obtain ⟨y,hy,s,hs,hs'⟩ := (nonapex_mem_cone H).mp hx
      rw [hw] at hy
      obtain ⟨⟨τ,hτ⟩,hy⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨⟨insert a τ,hσ τ hτ⟩,?_⟩
      rw [vertexHull_insert]
      exact (nonapex_mem_cone H).mpr ⟨y,hy,s,hs,hs'⟩
termination_by W.card
decreasing_by exact strip_card_lt ha hAj

#print axioms pullComplex_covers
end KiwiLean.Wave1_1
