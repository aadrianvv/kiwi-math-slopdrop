import KiwiLean.Nill.Wave1_1PullIntersection

open Set
namespace KiwiLean.Wave1_1

/-- A genuine pulling triangulation of an arbitrary full-dimensional finite
convex hull. Every selected simplex contains the same least vertex,
and each intersection is the hull of the common vertex indices. -/
theorem finite_hull_pulling_triangulation
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [LinearOrder I] (v : I → E) (hv : Function.Injective v) (V : Finset I) (hn : V.Nonempty)
    (hspan : vectorSpan ℝ (vertexHull v V) = ⊤) :
    ∃ T : Finset (Finset I), T.Nonempty ∧
      (∀ S ∈ T, V.min' hn ∈ S ∧ S ⊆ V ∧ AffineIndependent ℝ (fun i : S => v i)) ∧
      (vertexHull v V = ⋃ S ∈ T, vertexHull v S) ∧
      (∀ S ∈ T, ∀ U ∈ T, vertexHull v S ∩ vertexHull v U = vertexHull v (S ∩ U)) := by
  classical
  let w (i : V) := v i
  have he : range w = v '' (V : Set I) := by
    ext x
    exact ⟨by rintro ⟨⟨i,hi⟩,rfl⟩; exact ⟨i,hi,rfl⟩,
      by rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩⟩
  have : Nonempty V := hn.to_subtype
  obtain ⟨J,_,l,b,hP,_⟩ := exists_finite_facet_presentation w
    (show vectorSpan ℝ (convexHull ℝ (range w)) = ⊤ by rw [he]; exact hspan)
  rw [he] at hP
  change vertexHull v V = _ at hP
  have Hbound : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R :=
    hP ▸ (((V.finite_toSet.image v).isCompact_convexHull ℝ).isBounded.exists_norm_le :
      ∃ R : ℝ, ∀ y ∈ vertexHull v V, ‖y‖ ≤ R)
  let A := incidence v l b V
  let a := V.min' hn
  let T : Finset (Finset I) := V.powerset.filter fun S => S ∈ pullComplex A V ∧ a ∈ S
  have memT (S : Finset I) : S ∈ T ↔ S ∈ pullComplex A V ∧ a ∈ S := by
    simp only [T,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun H => ⟨pullComplex_vertices A H.1,H⟩⟩
  have hap : ({a} : Finset I) ∈ pullComplex A V :=
    (mem_pullComplex_nonempty A V hn _).mpr (Or.inl (Finset.Subset.refl _))
  have hcov := pullComplex_covers v l b Hbound V V (Finset.Subset.refl _) hP
    (hP.symm ▸ (IsExposed.refl (halfspacePolytope l b)) :
      IsExposed ℝ (halfspacePolytope l b) (vertexHull v V))
  refine ⟨T,⟨{a},(memT _).mpr ⟨hap,Finset.mem_singleton.mpr rfl⟩⟩,?_,?_,?_⟩
  · intro S hS
    have h := (memT S).mp hS
    exact ⟨h.2,pullComplex_vertices A h.1,pullComplex_independent v l b V V S
      (Finset.Subset.refl _) h.1⟩
  · apply Subset.antisymm
    · intro x hx
      rw [hcov] at hx
      obtain ⟨⟨S,hS⟩,hxS⟩ := mem_iUnion.mp hx
      obtain ⟨U,hU,hSU,haU,_⟩ := contains_apex_envelope A hn hS
      exact mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨(memT U).mpr ⟨hU,haU⟩,vertexHull_mono v hSU hxS⟩⟩
    · intro x hx
      obtain ⟨S,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hS,hx⟩ := mem_iUnion.mp hx
      exact vertexHull_mono v (pullComplex_vertices A ((memT S).mp hS).1) hx
  · intro S hS U hU
    exact pullComplex_face_to_face v hv l b V V S U (Finset.Subset.refl _) hP
      ((memT S).mp hS).1 ((memT U).mp hU).1

#print axioms finite_hull_pulling_triangulation
end KiwiLean.Wave1_1
