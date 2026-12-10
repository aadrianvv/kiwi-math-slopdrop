import KiwiLean.Nill.Wave1_1PullCover

open Set
namespace KiwiLean.Wave1_1

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder I]

omit [LinearOrder I] in
theorem independent_on_finset_mono {v : I → E} {S T : Finset I}
    (hT : AffineIndependent ℝ (fun i : T => v i)) (hST : S ⊆ T) :
    AffineIndependent ℝ (fun i : S => v i) :=
  hT.comp_embedding (⟨fun (i : S) => (⟨i.val,hST i.property⟩ : T),fun _ _ h =>
    Subtype.ext (congrArg (fun x : T => x.val) h)⟩ : S ↪ T)

omit [LinearOrder I] in
theorem independent_on_finset_of_le_singleton [DecidableEq I] {v : I → E} {S : Finset I}
    (i : I) (h : S ⊆ {i}) : AffineIndependent ℝ (fun j : S => v j) := by
  have : Subsingleton S := ⟨fun x y => Subtype.ext
    ((Finset.mem_singleton.mp (h x.property)).trans ((Finset.mem_singleton.mp (h y.property)).symm))⟩
  exact affineIndependent_of_subsingleton ℝ _

omit [LinearOrder I] in
theorem independent_insert_apex [DecidableEq I] {v : I → E} {S : Finset I}
    (a : I) (u : E →ₗ[ℝ] ℝ) (b : ℝ)
    (ha : u (v a) ≠ b) (hu : ∀ i ∈ S, u (v i) = b)
    (hS : AffineIndependent ℝ (fun i : S => v i)) :
    AffineIndependent ℝ (fun i : (insert a S : Finset I) => v i) := by
  let T := insert a S
  let i₀ : T := ⟨a,Finset.mem_insert_self _ _⟩
  apply AffineIndependent.affineIndependent_of_notMem_span (i := i₀)
  · let χ : {i : T // i ≠ i₀} ↪ S :=
      ⟨fun j => ⟨j.val.val, by
        have H : j.val.val ≠ a := fun h => j.property (Subtype.ext h)
        exact (Finset.mem_insert.mp j.val.property).resolve_left H⟩,
        fun j k h => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) h))⟩
    exact hS.comp_embedding χ
  · let H := (affineSpan ℝ ({b} : Set ℝ)).comap u.toAffineMap
    have hH : ∀ x : E, x ∈ H ↔ u x = b := by
      intro x
      change u x ∈ affineSpan ℝ ({b} : Set ℝ) ↔ u x = b
      exact AffineSubspace.mem_affineSpan_singleton _ _
    have h : affineSpan ℝ ((fun i : T => v i) '' {i | i ≠ i₀}) ≤ H := by
      apply affineSpan_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hj' : j.val ≠ a := fun he => hj (Subtype.ext he)
      exact (hH _).mpr (hu _ ((Finset.mem_insert.mp j.property).resolve_left hj'))
    intro hc'
    exact ha ((hH _).mp (h hc'))

theorem pullComplex_independent (v : I → E) (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (V W σ : Finset I) (hWV : W ⊆ V)
    (hs : σ ∈ pullComplex (incidence v l b V) W) :
    AffineIndependent ℝ (fun i : σ => v i) := by
  classical
  let A := incidence v l b V
  obtain rfl | h := W.eq_empty_or_nonempty
  · have h' : σ = ∅ := by simpa using hs
    subst σ
    exact affineIndependent_of_subsingleton ℝ _
  let a := W.min' h
  have ha : a ∈ W := Finset.min'_mem _ _
  rw [mem_pullComplex_nonempty _ _ h] at hs
  rcases hs with hσ | ⟨j,hj,τ,hτ,hσ⟩
  · exact independent_on_finset_of_le_singleton _ hσ
  · apply independent_on_finset_mono _ hσ
    refine independent_insert_apex a (l j) (b j) (fun H =>
      hj (Finset.mem_filter.mpr ⟨hWV ha,H⟩)) (fun i hi => ?_) ?_
    · have H := pullComplex_vertices A hτ hi
      exact (Finset.mem_filter.mp ((Finset.mem_inter.mp H).2)).2
    · exact pullComplex_independent v l b V (W ∩ A j) τ
        (Finset.inter_subset_left.trans hWV) hτ
termination_by W.card
decreasing_by exact strip_card_lt ha hj

#print axioms pullComplex_independent
end KiwiLean.Wave1_1
