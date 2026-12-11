import KiwiLean.Wave5_7.GraphInterface

namespace KiwiLean.Wave5_7
open Finset SimpleGraph Relation
open scoped Classical
variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A simple boundary cycle has a spanning path of at most k-1 edges.
Only the consecutive edges other than the closing edge are needed. -/
theorem boundary_path_budget {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (hk : 0 < k) (v : Fin k ↪ V)
    (hstep : ∀ i j : Fin k, i.val+1 = j.val → G.Adj (v i) (v j)) :
    ∃ F ⊆ G.edgeFinset, F.card ≤ k-1 ∧ connects symEnds F (univ.image v) := by
  let z : Fin k := ⟨0,hk⟩
  let e (i : Fin k) := s(v (finPred i),v i)
  let F := (univ.erase z).image e
  have hn (i : Fin k) (hi : i ≠ z) : (finPred i).val+1 = i.val := by
    have H : i.val ≠ 0 := fun h => hi (Fin.ext h)
    change i.val-1+1 = i.val
    omega
  refine ⟨F,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact mem_edgeFinset.mpr (hstep _ _ (hn _ (Finset.mem_erase.mp hi).1))
  · have H : (univ.erase z).card = k-1 := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    exact Finset.card_image_le.trans H.le
  · have reach (i : Fin k) : reaches symEnds F (v z) (v i) := by
      induction hi : i.val using Nat.strong_induction_on generalizing i with
      | h n ih =>
        by_cases h : i = z
        · subst i; exact ReflTransGen.refl
        · have hp : (finPred i).val < n := by have H := hn i h; omega
          apply (ih (finPred i).val hp (finPred i) rfl).tail
          apply (subEdge_symEnds _ _ _).mpr
          exact Finset.mem_image_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact ((reaches_symm symEnds F).symm _ _ (reach i)).trans (reach j)

/-- Quadratic upper bound for boundary vertices of any graph with a
width-w decomposition and a simple boundary cycle, not requiring a
planarity predicate. This applies to the simple outer face boundary. -/
theorem exact_sparsifier_boundary_cycle {T : Type*} [Fintype T]
    (G : SimpleGraph V) [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (v : Fin k ↪ V)
    (hstep : ∀ i j : Fin k, i.val+1 = j.val → G.Adj (v i) (v j))
    (w : ℕ) (D : TreeBags (T:=T) symEnds G.edgeFinset w) :
    ∃ K : Finset (Sym2 V), Preserves symEnds G.edgeFinset K (univ.image v) ∧
       K.card ≤ 2*k*((w+1).choose 2) + 4*k*(2^(2*w+2)*(k-1)) := by
  obtain ⟨F,hF,hL,hC⟩ := boundary_path_budget hk v hstep
  have hX : (univ.image v).Nonempty :=
    ⟨v ⟨0,hk⟩,Finset.mem_image_of_mem _ (mem_univ _)⟩
  have hloop : ∀ e ∈ G.edgeFinset, (symEnds e).1 ≠ (symEnds e).2 := by
    intro e he
    have h : G.Adj e.out.1 e.out.2 := by
      rw [← mem_edgeSet,Sym2.mk_fst_out_snd_out,← mem_edgeFinset]
      exact he
    exact h.ne
  obtain ⟨K,hP,hCard⟩ := exact_sparsifier_bounded_width symEnds G.edgeFinset _ w _ D
    hX hloop symEnds_simple hF hL hC
  refine ⟨K,hP,?_⟩
  simpa only [Finset.card_image_of_injective _ v.injective,card_univ,Fintype.card_fin] using hCard

#print axioms exact_sparsifier_boundary_cycle
end KiwiLean.Wave5_7
