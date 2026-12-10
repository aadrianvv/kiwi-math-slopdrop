import KiwiLean.Nill.Wave1_1EulerAssembly

open Set
namespace KiwiLean.Wave1_1
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem singleton_faceEulerSum (x : E) : faceEulerSum ({x} : Set E) = 1 := by
  classical
  let C := nonemptyExposedFaces ({x} : Set E)
  let y : C := ⟨{x},IsExposed.refl _,singleton_nonempty _⟩
  have h (F : C) : (F : Set E) = {x} := by
    obtain ⟨a,ha⟩ := F.property.2
    have hx : a = x := F.property.1.subset ha
    exact F.property.1.subset.antisymm (singleton_subset_iff.mpr (hx ▸ ha))
  have : Subsingleton C := ⟨fun p q => Subtype.ext ((h p).trans (h q).symm)⟩
  let : Unique C := ⟨⟨y⟩,fun z => Subsingleton.elim z y⟩
  let : Fintype C := Fintype.ofFinite C
  change (∑ᶠ F : C, sweepWeight (Module.finrank ℝ (vectorSpan ℝ (F:Set E)))) = 1
  rw [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_unique,h default]
  rw [sweepWeight,vectorSpan_singleton ℝ,finrank_bot,pow_zero]

private theorem section_finrank_lt (P : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hn : (P ∩ {x | f x = c}).Nonempty) (htrans : ∃ y ∈ vectorSpan ℝ P, f y ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (P ∩ {x | f x = c})) < Module.finrank ℝ (vectorSpan ℝ P) := by
  let D := P ∩ {x | f x = c}
  obtain ⟨a,ha⟩ := hn
  have Hker : vectorSpan ℝ D ≤ f.ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change f (x-a) = 0
    rw [map_sub,show f x = c from hx.2,show f a = c from ha.2,sub_self]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (vectorSpan_mono ℝ inter_subset_left) (fun h => ?_)
  obtain ⟨z,hz,hfz⟩ := htrans
  exact hfz (Hker (h ▸ hz))

omit [FiniteDimensional ℝ E] in
theorem section_Hrep {I : Type u} (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ∃ (l' : I ⊕ Bool → E →ₗ[ℝ] ℝ) (b' : I ⊕ Bool → ℝ),
      halfspacePolytope l' b' = halfspacePolytope l b ∩ {x | f x = c} := by
  let l' : I ⊕ Bool → E →ₗ[ℝ] ℝ := Sum.elim l (fun q => if q then f else -f)
  let b' : I ⊕ Bool → ℝ := Sum.elim b (fun q => if q then c else -c)
  refine ⟨l',b',?_⟩
  ext x
  constructor
  · intro hx
    have ha : f x ≤ c := hx (Sum.inr true)
    have hb : -f x ≤ -c := hx (Sum.inr false)
    exact ⟨fun i => hx (Sum.inl i),by change f x=c; linarith⟩
  · rintro ⟨hx,he⟩
    change f x = c at he
    intro j
    rcases j with i | q
    · exact hx i
    · cases q <;> simp [l',b',he]

/-- Euler–Poincaré for any nonempty bounded finite halfspace polytope,
in any intrinsic dimension, by sweeping over generic hyperplane slices. -/
theorem faceEulerSum_bounded_H_polytope (n : ℕ) :
    ∀ {I : Type u} [Fintype I] (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ),
      (∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R) →
      (halfspacePolytope l b).Nonempty →
      Module.finrank ℝ (vectorSpan ℝ (halfspacePolytope l b)) = n →
      faceEulerSum (halfspacePolytope l b) = 1 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ l b hbounded hn hd
    by_cases h0 : n = 0
    · rw [h0] at hd
      obtain ⟨x,he⟩ := (finrank_zero_nonempty_iff_singleton hn).mp hd
      rw [he,singleton_faceEulerSum]
    · have hrep := section_is_finite_hull l b (0 : E →ₗ[ℝ] ℝ) 0 hbounded
      obtain ⟨S,hS,he⟩ := hrep
      simp only [LinearMap.zero_apply,Set.ofPred_true,Set.inter_univ] at he
      have hS' : S.Nonempty := by
        by_contra! H
        rw [H,convexHull_empty] at he
        exact not_nonempty_empty (he ▸ hn)
      let T := hS.toFinset
      have hT : (T:Set E) = S := hS.coe_toFinset
      have hT' : T.Nonempty := ⟨hS'.choose,hS.mem_toFinset.mpr hS'.choose_spec⟩
      obtain ⟨f,hf⟩ := exists_injective_height_finset T
      have htrans : ∃ y ∈ vectorSpan ℝ (halfspacePolytope l b), f y ≠ 0 := by
        have hp : halfspacePolytope l b = convexHull ℝ (T:Set E) := by rwa [hT]
        exact nonconstant_on_positive_dim_face T.finite_toSet (hp ▸ IsExposed.refl _) hn f hf
          (fun H => h0 (hd ▸ H))
      refine faceEulerSum_of_section_values l b hbounded hT' (by rwa [hT]) f hf
        (fun c hc => ?_)
      obtain ⟨l',b',he'⟩ := section_Hrep l b f c
      have hsm := section_finrank_lt (halfspacePolytope l b) f c hc htrans
      rw [← he',hd] at hsm
      rw [← he']
      exact ih _ hsm l' b' (by
        obtain ⟨R,hR⟩ := hbounded
        exact ⟨R,fun y hy => hR y (he' ▸ hy).1⟩) (he' ▸ hc) rfl

/-- In particular, the complete face interval from the empty face to
any nonempty exposed face has Euler alternating sum. -/
theorem faceEulerSum_of_exposed_face_of_H_polytope {I : Type u} [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {F : Set E} (hF : IsExposed ℝ (halfspacePolytope l b) F) (hn : F.Nonempty) :
    faceEulerSum F = 1 := by
  obtain ⟨f,c,_,he⟩ := exposed_normal_form hF hn
  obtain ⟨l',b',hP⟩ := section_Hrep l b f.toLinearMap c
  have hh : halfspacePolytope l' b' = F := hP.trans he.symm
  rw [← hh]
  refine faceEulerSum_bounded_H_polytope _ l' b' ?_ (hh ▸ hn) rfl
  obtain ⟨R,hR⟩ := hbounded
  exact ⟨R,fun y hy => hR _ (hP ▸ hy).1⟩

theorem faceEulerSum_full_finite_hull {I : Type*} [Fintype I] [Nonempty I] (v : I → E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    faceEulerSum (convexHull ℝ (range v)) = 1 := by
  classical
  obtain ⟨J,_,l,b,he,_⟩ := exists_finite_facet_presentation v hspan
  have hV : (convexHull ℝ (range v)).Nonempty := (range_nonempty v).mono (subset_convexHull ℝ _)
  rw [he]
  exact faceEulerSum_bounded_H_polytope _ l b
    (he ▸ ((finite_range v).isCompact_convexHull ℝ).isBounded.exists_norm_le) (he ▸ hV) rfl

#print axioms faceEulerSum_full_finite_hull
#print axioms faceEulerSum_of_exposed_face_of_H_polytope
#print axioms faceEulerSum_bounded_H_polytope
end KiwiLean.Wave1_1
