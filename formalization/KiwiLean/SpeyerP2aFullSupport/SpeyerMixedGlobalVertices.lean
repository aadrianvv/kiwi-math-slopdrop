module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedTieKernel
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedRegroup

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def pointsPair (s t : FinOrder (n+1)) (d : RealZeroSum n) : Finset (RealZeroSum n) :=
  (finite_cell_vertices (pairRows s t) (pairLevels t d)).toFinset

noncomputable def allPairPoints (d : RealZeroSum n) : Finset (RealZeroSum n) :=
  (Finset.univ : Finset (FinOrder (n+1) × FinOrder (n+1))).biUnion
    (fun p => pointsPair p.1 p.2 d)

theorem mem_pointsPair_iff (s t : FinOrder (n+1)) (d x : RealZeroSum n) :
    x∈pointsPair s t d ↔
      x∈allPairPoints d ∧ refinesPoint s x ∧ refinesPoint t (x-d) := by
  constructor
  · intro hx
    have H := (Set.Finite.mem_toFinset (finite_cell_vertices (pairRows s t) (pairLevels t d))).mp hx
    refine ⟨Finset.mem_biUnion.mpr ⟨(s,t),Finset.mem_univ _,hx⟩,
      coords_antitone_of_adjacent s x (fun i => H.1 (.inl i)),
      coords_antitone_of_adjacent t (x-d) (fun i => ?_)⟩
    rw [map_sub]
    exact sub_nonneg.mpr (H.1 (.inr i))
  · rintro ⟨h,hS,hT⟩
    obtain ⟨⟨u,v⟩,_,H⟩ := Finset.mem_biUnion.mp h
    exact (Set.Finite.mem_toFinset (finite_cell_vertices (pairRows s t) (pairLevels t d))).mpr
      (pair_vertex_refinements u v s t d x
        ((Set.Finite.mem_toFinset (finite_cell_vertices (pairRows u v) (pairLevels v d))).mp H) hS hT)

#print axioms mem_pointsPair_iff
end KiwiLean.Speyer.Structure.Cells
