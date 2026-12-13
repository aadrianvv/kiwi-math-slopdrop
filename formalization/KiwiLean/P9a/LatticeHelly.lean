import KiwiLean.P9a.HellyReduction
import KiwiLean.Wave2_6Split

/-! Quantitative Helly reduction for locally finite embeddings and the standard
integer lattice. The family may include nonclosed and unbounded convex sets. -/
namespace KiwiLean.P9a
open Set Wave2_6
noncomputable section

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Z → E} {k t d : ℕ}

theorem helly_of_embedding (hf : Function.Injective f)
    (hloc : ∀ P : Set E, IsCompact P → (range f ∩ P).Finite)
    (hv : VertexBound (range f) k t) : IsHellyBound f k t := by
  intro I inst C hC hk
  have hc (s : Finset I) : (common (range f) C s).encard =
      {z | ∀ i ∈ s, f z ∈ C i}.encard := by
    have he : common (range f) C s = f '' {z | ∀ i ∈ s, f z ∈ C i} := by
      ext x
      constructor
      · rintro ⟨⟨z, rfl⟩, h⟩
        exact ⟨z, h, rfl⟩
      rintro ⟨z, h, rfl⟩
      exact ⟨mem_range_self z, h⟩
    rw [he, hf.encard_image]
  have hfull : (common (range f) C Finset.univ).encard = k := by
    rw [hc]
    simpa using hk
  obtain ⟨s, hs, he⟩ := subfamily_of_vertex_bound hloc hv hC hfull
  exact ⟨s, hs, by rw [← hc s, he, hfull]⟩

theorem finite_lattice_inter (P : Set (Fin d → ℝ)) (hP : IsCompact P) :
    (range (@standardLattice d) ∩ P).Finite := by
  have he : Topology.IsClosedEmbedding (@standardLattice d) :=
    Topology.IsClosedEmbedding.piMap fun _ : Fin d ↦ Real.isClosedEmbedding_intCast
  have hf := (he.isCompact_preimage hP).finite_of_discrete
  apply (hf.image standardLattice).subset
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  exact ⟨z, hz, rfl⟩

/-- The upper implication in (7) of Averkov et al.: an upper bound uniform over
nonvertex counts up to k gives a bound for the actual finite-family problem. -/
theorem helly_of_vertex_bound (hv : VertexBound (range (@standardLattice d)) k t) :
    IsHellyBound (@standardLattice d) k t :=
  helly_of_embedding standardLattice_injective finite_lattice_inter hv

#print axioms helly_of_vertex_bound
end
end KiwiLean.P9a
