import KiwiLean.Nill.Wave1_1PullSimplex

open Set
namespace KiwiLean.Wave1_1
variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder I]

private theorem vertexHull_inter_in_simplex (v : I → E) (hv : Function.Injective v)
    {U S T : Finset I} (hi : AffineIndependent ℝ (fun u : U => v u))
    (hS : S ⊆ U) (hT : T ⊆ U) :
    vertexHull v S ∩ vertexHull v T = vertexHull v (S ∩ T) := by
  classical
  let F := U.image v
  let φ : U ≃ F := Equiv.ofBijective
    (fun i : U => (⟨v i,Finset.mem_image.mpr ⟨i,i.property,rfl⟩⟩ : F))
    ⟨fun _ _ h => Subtype.ext (hv (congrArg (fun y : F => y.val) h)),fun x => by
      obtain ⟨j,hj,hx⟩ := Finset.mem_image.mp x.property
      exact ⟨⟨j,hj⟩,Subtype.ext hx⟩⟩
  have HF : AffineIndependent ℝ (fun x : F => (x:E)) := by
    rw [← affineIndependent_equiv φ]
    exact hi
  have HS : S.image v ⊆ F := Finset.image_subset_image hS
  have HT : T.image v ⊆ F := Finset.image_subset_image hT
  have H := (HF.convexHull_inter HS HT).symm
  simpa only [vertexHull,Finset.coe_image,Finset.coe_inter,Set.image_inter hv] using H

theorem shrink_glued_simplices (v : I → E) (hv : Function.Injective v)
    {S T U W : Finset I} (hS : S ⊆ U) (hT : T ⊆ W)
    (hU : AffineIndependent ℝ (fun u : U => v u))
    (hW : AffineIndependent ℝ (fun u : W => v u))
    (he : vertexHull v U ∩ vertexHull v W = vertexHull v (U ∩ W)) :
    vertexHull v S ∩ vertexHull v T = vertexHull v (S ∩ T) := by
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ vertexHull v (U ∩ W) := he ▸ ⟨vertexHull_mono v hS hx.1,vertexHull_mono v hT hx.2⟩
    have hx'' : x ∈ vertexHull v (S ∩ (U ∩ W)) :=
      vertexHull_inter_in_simplex v hv hU hS Finset.inter_subset_left ▸ ⟨hx.1,hx'⟩
    have hsW : S ∩ (U ∩ W) ⊆ W := Finset.inter_subset_right.trans Finset.inter_subset_right
    have H := vertexHull_inter_in_simplex v hv hW hsW hT
    have hx''' : x ∈ vertexHull v ((S ∩ (U ∩ W)) ∩ T) := H ▸ ⟨hx'',hx.2⟩
    exact vertexHull_mono v (fun x h => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1,(Finset.mem_inter.mp h).2⟩) hx'''
  · exact fun _ hx => ⟨vertexHull_mono v Finset.inter_subset_left hx,
      vertexHull_mono v Finset.inter_subset_right hx⟩

theorem contains_apex_envelope (A : J → Finset I) {W S : Finset I} (h : W.Nonempty)
    (hS : S ∈ pullComplex A W) :
    ∃ U ∈ pullComplex A W, S ⊆ U ∧ W.min' h ∈ U ∧
      (U = {W.min' h} ∨ ∃ i, W.min' h ∉ A i ∧
        ∃ B ∈ pullComplex A (W ∩ A i), U = insert (W.min' h) B) := by
  rw [mem_pullComplex_nonempty A W h] at hS
  rcases hS with hS | ⟨i,hi,B,hB,hSB⟩
  · exact ⟨{W.min' h},(mem_pullComplex_nonempty A W h _).mpr (Or.inl fun _ h => h),
      hS,Finset.mem_singleton.mpr rfl,Or.inl rfl⟩
  · exact ⟨insert (W.min' h) B,(mem_pullComplex_nonempty A W h _).mpr
      (Or.inr ⟨i,hi,B,hB,fun _ h => h⟩),hSB,Finset.mem_insert_self _ _,Or.inr ⟨i,hi,B,hB,rfl⟩⟩

/-- Any two pulled simplices meet in the hull of their common vertices. -/
theorem pullComplex_face_to_face (v : I → E) (hv : Function.Injective v)
    (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) (V W S T : Finset I) (hWV : W ⊆ V)
    (hP : vertexHull v V = halfspacePolytope l b)
    (hS : S ∈ pullComplex (incidence v l b V) W)
    (hT : T ∈ pullComplex (incidence v l b V) W) :
    vertexHull v S ∩ vertexHull v T = vertexHull v (S ∩ T) := by
  classical
  let A := incidence v l b V
  obtain rfl | h := W.eq_empty_or_nonempty
  · have s' : S = ∅ := by simpa using hS
    have t' : T = ∅ := by simpa using hT
    subst S; subst T; simp
  let a := W.min' h
  have ha : a ∈ W := Finset.min'_mem _ _
  obtain ⟨U,hU,hSU,haU,hUe⟩ := contains_apex_envelope A h hS
  obtain ⟨K,hK,hTK,haK,hKe⟩ := contains_apex_envelope A h hT
  apply shrink_glued_simplices v hv hSU hTK
    (pullComplex_independent v l b V W U hWV hU)
    (pullComplex_independent v l b V W K hWV hK)
  have hsng (B : Finset I) (hB : a ∈ B) : {a} ∩ B = {a} :=
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hB)
  rcases hUe with hUe | ⟨i,hi,B,hB,hUe⟩
  · rw [hUe,hsng K haK,Set.inter_eq_left.mpr (vertexHull_mono v
      (Finset.singleton_subset_iff.mpr haK))]
  rcases hKe with hKe | ⟨j,hj,C,hC,hKe⟩
  · rw [hKe,Finset.inter_comm U _,hsng U haU,Set.inter_eq_right.mpr (vertexHull_mono v
      (Finset.singleton_subset_iff.mpr haU))]
  have hVa : v a ∈ halfspacePolytope l b := hP ▸
    (subset_convexHull ℝ _ ⟨a,hWV ha,rfl⟩ : v a ∈ vertexHull v V)
  have hlt (k : J) (h : a ∉ A k) : l k (v a) < b k :=
    lt_of_le_of_ne (hVa k) (fun H => h (Finset.mem_filter.mpr ⟨hWV ha,H⟩))
  have hBi : B ⊆ W ∩ A i := pullComplex_vertices A hB
  have hCj : C ⊆ W ∩ A j := pullComplex_vertices A hC
  have hBV : B ⊆ V := hBi.trans (Finset.inter_subset_left.trans hWV)
  have hCV : C ⊆ V := hCj.trans (Finset.inter_subset_left.trans hWV)
  have hBi' : vertexHull v B ⊆ supportedFacet l b i := by
    have h := vertexHull_restrict v l b V B hBV hP i
    rw [Finset.inter_eq_left.mpr (hBi.trans Finset.inter_subset_right)] at h
    exact h ▸ Set.inter_subset_right
  have hCj' : vertexHull v C ⊆ supportedFacet l b j := by
    have h := vertexHull_restrict v l b V C hCV hP j
    rw [Finset.inter_eq_left.mpr (hCj.trans Finset.inter_subset_right)] at h
    exact h ▸ Set.inter_subset_right
  rw [hUe,hKe,vertexHull_insert,vertexHull_insert,
    coneAt_inter_of_facet_subsets l b (hlt i hi) (hlt j hj) hBi' hCj']
  have hcommon : vertexHull v B ∩ vertexHull v C =
      vertexHull v (B ∩ A j) ∩ vertexHull v (C ∩ A i) := by
    rw [vertexHull_restrict v l b V B hBV hP j,vertexHull_restrict v l b V C hCV hP i]
    exact Set.Subset.antisymm (fun _ hx => ⟨⟨hx.1,hCj' hx.2⟩,⟨hx.2,hBi' hx.1⟩⟩)
      (fun _ hx => ⟨hx.1.1,hx.2.1⟩)
  have hB' : B ∩ A j ∈ pullComplex A ((W ∩ A i) ∩ A j) :=
    (pullComplex_restrict A _ _ _).mpr
      ⟨pullComplex_downward A hB Finset.inter_subset_left,Finset.inter_subset_right⟩
  have hC' : C ∩ A i ∈ pullComplex A ((W ∩ A i) ∩ A j) := by
    rw [show (W ∩ A i) ∩ A j = (W ∩ A j) ∩ A i by ext x; simp only [Finset.mem_inter]; tauto]
    exact (pullComplex_restrict A _ _ _).mpr
      ⟨pullComplex_downward A hC Finset.inter_subset_left,Finset.inter_subset_right⟩
  have ih := pullComplex_face_to_face v hv l b V ((W ∩ A i) ∩ A j) (B ∩ A j) (C ∩ A i)
    (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hWV)) hP hB' hC'
  rw [hcommon,ih]
  have hint : (B ∩ A j) ∩ (C ∩ A i) = B ∩ C := by
    apply Finset.Subset.antisymm
    · intro x hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ((Finset.mem_inter.mp hx).1)).1,
        (Finset.mem_inter.mp ((Finset.mem_inter.mp hx).2)).1⟩
    · intro x hx
      obtain ⟨hb,hc⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb,(Finset.mem_inter.mp (hCj hc)).2⟩,
        Finset.mem_inter.mpr ⟨hc,(Finset.mem_inter.mp (hBi hb)).2⟩⟩
  rw [hint,← vertexHull_insert]
  congr 1
  ext x
  simp only [Finset.mem_insert,Finset.mem_inter]
  tauto
termination_by W.card
decreasing_by exact (Finset.card_le_card Finset.inter_subset_left).trans_lt (strip_card_lt ha hi)

#print axioms pullComplex_face_to_face
end KiwiLean.Wave1_1
