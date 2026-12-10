import KiwiLean.Nill.Wave1_1CrossingCriterion
import KiwiLean.Nill.Wave1_1EulerSweep

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

theorem finrank_zero_nonempty_iff_singleton {F : Set E} (hn : F.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ F) = 0 ↔ ∃ x : E, F = {x} := by
  constructor
  · intro H
    obtain ⟨a,ha⟩ := hn
    have HB : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp H
    refine ⟨a,?_⟩
    ext x
    refine ⟨fun hx => ?_,fun h => (Set.mem_singleton_iff.mp h) ▸ ha⟩
    have HS : x-a ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx ha
    rw [HB,Submodule.mem_bot] at HS
    exact sub_eq_zero.mp HS
  · rintro ⟨x,rfl⟩
    simp

/-- Heights of the two extrema of any exposed face are heights of
generators of the hull. A generic height has equal endpoints only on
zero-dimensional faces. -/
theorem generic_height_face_extrema {S F : Set E}
    (hS : S.Finite) (hF : IsExposed ℝ (convexHull ℝ S) F) (hn : F.Nonempty)
    (f : E →ₗ[ℝ] ℝ) (hf : Set.InjOn f S) :
    ∃ u ∈ S, ∃ v ∈ S, u ∈ F ∧ v ∈ F ∧ (∀ x ∈ F, f u ≤ f x ∧ f x ≤ f v) ∧
      (f u = f v ↔ Module.finrank ℝ (vectorSpan ℝ F) = 0) := by
  classical
  obtain ⟨T,hT,hTS,hTF⟩ := finite_generators_exposed_face hS hF hn
  have hTn : T.Nonempty := by
    by_contra! H
    rw [H,convexHull_empty] at hTF
    exact not_nonempty_empty (hTF ▸ hn)
  obtain ⟨z,hz⟩ := hTn
  have hFin : hT.toFinset.Nonempty := ⟨z,hT.mem_toFinset.mpr hz⟩
  obtain ⟨u,hu,huM⟩ := Finset.exists_min_image hT.toFinset f hFin
  obtain ⟨v,hv,hvM⟩ := Finset.exists_max_image hT.toFinset f hFin
  have hu' := hT.mem_toFinset.mp hu
  have hv' := hT.mem_toFinset.mp hv
  have huF : u ∈ F := hTF ▸ subset_convexHull ℝ _ hu'
  have hvF : v ∈ F := hTF ▸ subset_convexHull ℝ _ hv'
  have hb : ∀ x ∈ F, f u ≤ f x ∧ f x ≤ f v := by
    intro x hx
    have hxc : x ∈ convexHull ℝ T := hTF ▸ hx
    exact ⟨convexHull_min (fun y hy => huM y (hT.mem_toFinset.mpr hy))
      (convex_halfSpace_ge f.isLinear _) hxc,
      convexHull_min (fun y hy => hvM y (hT.mem_toFinset.mpr hy))
        (convex_halfSpace_le f.isLinear _) hxc⟩
  refine ⟨u,hTS hu',v,hTS hv',huF,hvF,hb,?_⟩
  constructor
  · intro he
    have hTs : T = {u} := by
      ext x
      constructor
      · intro hx
        have H := hb x (hTF ▸ subset_convexHull ℝ _ hx)
        exact hf (hTS hx) (hTS hu') ((H.2.trans_eq he.symm).antisymm H.1)
      · intro hx
        exact (Set.mem_singleton_iff.mp hx) ▸ hu'
    apply (finrank_zero_nonempty_iff_singleton hn).mpr
    exact ⟨u,by rw [← hTF,hTs,convexHull_singleton]⟩
  · intro H
    obtain ⟨a,ha⟩ := (finrank_zero_nonempty_iff_singleton hn).mp H
    rw [ha,mem_singleton_iff] at huF hvF
    rw [huF,hvF]

/-- A height is transverse to every positive-dimensional face if it
separates the generating vertices. -/
theorem nonconstant_on_positive_dim_face {S F : Set E} (hS : S.Finite)
    (hF : IsExposed ℝ (convexHull ℝ S) F) (hn : F.Nonempty)
    (f : E →ₗ[ℝ] ℝ) (hf : Set.InjOn f S)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) ≠ 0) :
    ∃ z ∈ vectorSpan ℝ F, f z ≠ 0 := by
  obtain ⟨u,_,v,_,hu,hv,_,h⟩ := generic_height_face_extrema hS hF hn f hf
  exact ⟨u-v,vsub_mem_vectorSpan ℝ hu hv,by rw [map_sub,sub_ne_zero]; exact fun he => hd (h.mp he)⟩

omit [Fintype I] in
theorem crossing_face_is_exposed (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) [Fintype I] (z : sectionCrossingFaces l b f c) :
    IsExposed ℝ (halfspacePolytope l b) (z:Set E) ∧ (z:Set E).Nonempty := by
  obtain ⟨x,hx,he⟩ := z.property
  change (z:Set E) = _ at he
  rw [he]
  exact ⟨activeFace_isExposed l b (fun _ h => h) x,⟨x,hx.1,fun _ h => h⟩⟩

theorem zero_dim_face_crossing_iff
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hB : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) {F : Set E} {u : E} (hu : u ∈ F)
    (hF : IsExposed ℝ (halfspacePolytope l b) F)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) = 0) :
    F ∈ sectionCrossingFaces l b f c ↔ f u = c := by
  obtain ⟨a,hA⟩ := (finrank_zero_nonempty_iff_singleton ⟨u,hu⟩).mp hd
  have hu' : u = a := Set.mem_singleton_iff.mp (hA ▸ hu)
  have hs : F = {u} := by rw [hu']; exact hA
  constructor
  · rintro ⟨x,hx,he⟩
    have hxu : x = u := Set.mem_singleton_iff.mp (hs ▸
      (he ▸ (show x ∈ activeFace l b (halfspacePolytope l b) x from ⟨hx.1,fun _ h => h⟩)))
    exact hxu ▸ hx.2
  · intro hc
    refine ⟨u,⟨hF.subset hu,hc⟩,?_⟩
    have hr : halfspacePolytope l b = halfspacePolytope l b ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} := by simp
    refine Subset.antisymm ?_ (activeFace_minimal_in_section l b hB 0 0 hr hF hu)
    rw [hs]
    exact singleton_subset_iff.mpr ⟨hF.subset hu,fun _ h => h⟩

theorem crossing_face_rank
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) (F : sectionCrossingFaces l b f c)
    (hnon : Module.finrank ℝ (vectorSpan ℝ (F : Set E)) ≠ 0 →
      ∃ z ∈ vectorSpan ℝ (F:Set E), f z ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ ((F:Set E) ∩ {x | f x = c})) =
      Module.finrank ℝ (vectorSpan ℝ (F:Set E)) - 1 := by
  obtain ⟨x,hx,he⟩ := F.property
  change (F:Set E) = activeFace l b (halfspacePolytope l b) x at he
  by_cases hd : Module.finrank ℝ (vectorSpan ℝ (F : Set E)) = 0
  · have h := Submodule.finrank_mono (vectorSpan_mono ℝ
      (inter_subset_left : ((F : Set E) ∩ {x | f x = c}) ⊆ (F : Set E)))
    omega
  · obtain ⟨z,hz,hf⟩ := hnon hd
    rw [he] at hz ⊢
    have H := section_activeFace_rank l b f hx.1 ⟨z,hz,hf⟩
    rw [activeFace_section,show f x = c from hx.2] at H
    omega

#print axioms zero_dim_face_crossing_iff
#print axioms crossing_face_rank
#print axioms generic_height_face_extrema
#print axioms nonconstant_on_positive_dim_face
end KiwiLean.Wave1_1
