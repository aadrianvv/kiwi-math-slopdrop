import KiwiLean.R001.PrimitiveFacetList
import KiwiLean.R001.ExactIndices

/-! Intersections used in signed inclusion-exclusion are actual exposed
faces, so their subfaces inherit admissible lattice multipliers. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

theorem exposed_transitive_rational_polytope {J : Type*} [Fintype J] {P F G : Set (J → ℝ)}
    (hP : IsRationalPolytope P) (hF : IsExposed ℝ P F) (hG : IsExposed ℝ F G) :
    IsExposed ℝ P G := by
  obtain ⟨V,hV⟩ := hP
  let v (i : V) := rationalPoint i.val
  have he : Set.range v = rationalPoint '' (V : Set (J → ℚ)) := by
    ext x
    exact ⟨by rintro ⟨⟨i,hi⟩,rfl⟩; exact ⟨i,hi,rfl⟩,
      by rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩⟩
  rw [hV,← he] at hF ⊢
  exact KiwiLean.Wave1_1.exposed_transitive_polytope v hF hG

theorem allFacesMeetLattice_of_exposed {J : Type*} [Fintype J] {P F : Set (J → ℝ)}
    (hP : IsRationalPolytope P) (hF : IsExposed ℝ P F) (i k : ℕ)
    (h : AllFacesMeetLattice P i k) : AllFacesMeetLattice F i k := by
  intro G hG hN hr
  exact h G (exposed_transitive_rational_polytope hP hF hG) hN hr

namespace PrimitiveFacetList

variable {J : Type*} [Fintype J] {P : Set (J → ℝ)} (L : PrimitiveFacetList P)

theorem intersection_exposed (S : Finset (Fin L.size)) (hN : S.Nonempty) :
    IsExposed ℝ P (⋂ i ∈ S, L.facet i) := by
  classical
  have hf (S : Finset (Fin L.size)) : IsExposed ℝ P (P ∩ ⋂ i ∈ S, L.facet i) := by
    induction S using Finset.induction_on with
    | empty => simpa using IsExposed.refl P
    | @insert i S _ ih =>
      have h := (L.facet_exposed i).inter ih
      convert h using 1
      ext x
      simp only [mem_inter_iff,mem_iInter]
      constructor
      · rintro ⟨hP,h⟩
        exact ⟨h i (Finset.mem_insert_self _ _),hP,fun j hj ↦ h j (Finset.mem_insert_of_mem hj)⟩
      · rintro ⟨hi,hP,hs⟩
        exact ⟨hP,fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hi) (hs j)⟩
  have he : P ∩ (⋂ i ∈ S, L.facet i) = ⋂ i ∈ S, L.facet i := by
    apply Set.inter_eq_right.mpr
    obtain ⟨i,hi⟩ := hN
    intro x hx
    exact (L.facet_exposed i).subset (mem_iInter.mp (mem_iInter.mp hx i) hi)
  simpa only [he] using hf S

/-- Two distinct retained facets can intersect only in smaller
dimension. This makes nonsingleton inclusion-exclusion terms irrelevant
to the fluctuation in the penultimate degree. -/
theorem intersection_dimension_lt (S : Finset (Fin L.size)) (i j : Fin L.size)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hN : (⋂ k ∈ S, L.facet k).Nonempty) :
    Module.finrank ℝ (affineSpan ℝ (⋂ k ∈ S, L.facet k)).direction + 1 <
      Fintype.card J := by
  let G := ⋂ k ∈ S, L.facet k
  have hGi : G ⊆ L.facet i := fun x hx ↦ mem_iInter.mp (mem_iInter.mp hx i) hi
  have hGj : G ⊆ L.facet j := fun x hx ↦ mem_iInter.mp (mem_iInter.mp hx j) hj
  have hG := L.intersection_exposed S ⟨i,hi⟩
  have hne : G ≠ L.facet i := by
    intro he
    have H : L.facet i ⊆ L.facet j := he ▸ hGj
    have hn : L.facet i ≠ L.facet j := L.different_faces i j hij
    have h := KiwiLean.Wave1_1.exposed_face_dimension_lt
      ((L.facet_exposed i).mono (L.facet_exposed j).subset H) (L.facet_nonempty i) hn
    rw [← direction_affineSpan,← direction_affineSpan] at h
    have h1 := L.facet_finrank i
    have h2 := L.facet_finrank j
    omega
  have hh := KiwiLean.Wave1_1.exposed_face_dimension_lt
    (hG.mono (L.facet_exposed i).subset hGi) hN hne
  rw [← direction_affineSpan,← direction_affineSpan] at hh
  have h1 := L.facet_finrank i
  omega

end PrimitiveFacetList

#print axioms PrimitiveFacetList.intersection_dimension_lt
#print axioms allFacesMeetLattice_of_exposed
end
end KiwiLean.R001
