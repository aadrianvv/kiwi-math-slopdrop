import KiwiLean.Wave5_7.Choice

namespace KiwiLean.Wave5_7

open Relation Finset
variable {V E : Type*} (ends : E → V × V)

theorem slice_subset (F : Finset E) (A : Finset V) (c : Components ends F) :
    interfaceSlice ends F A c ⊆ A := by
  classical
  exact Finset.filter_subset _ _

theorem componentEdges_subset (F : Finset E) (c : Components ends F) :
    componentEdges ends F c ⊆ F := by
  classical
  exact Finset.filter_subset _ _

noncomputable def localReplacement [Fintype V] (F S : Finset E) (A : Finset V) (L : ℕ) :
    Finset E := by
  classical
  exact (Finset.univ : Finset (Components ends F)).biUnion
    (fun c => best ends S (interfaceSlice ends F A c) L)

theorem localReplacement_subset [Fintype V] (F S : Finset E) (A : Finset V) (L : ℕ) :
    localReplacement ends F S A L ⊆ retainInterface ends S A L := by
  classical
  intro e he
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp he
  exact best_subset_retain ends (slice_subset ends F A c) hc

theorem localReplacement_card [Fintype V] {F S : Finset E} (A : Finset V) {L : ℕ}
    (hF : F ⊆ S) (hL : F.card ≤ L) :
    (localReplacement ends F S A L).card ≤ F.card := by
  classical
  calc
    _ ≤ ∑ c : Components ends F, (best ends S (interfaceSlice ends F A c) L).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ c : Components ends F, (componentEdges ends F c).card := by
      apply Finset.sum_le_sum
      intro c _
      have h := componentEdges_subset ends F c
      exact (best_spec ends (h.trans hF) (connects_interfaceSlice ends F A c)
        ((Finset.card_le_card h).trans hL)).2.2
    _ = _ := componentEdges_card_sum ends F

theorem localReplacement_preserves [Fintype V] {F S : Finset E} {A : Finset V} {L : ℕ}
    (hF : F ⊆ S) (hL : F.card ≤ L) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : reaches ends F x y) :
    reaches ends (localReplacement ends F S A L) x y := by
  classical
  let c := component ends F x
  have hc := componentEdges_subset ends F c
  have H := (best_spec ends (hc.trans hF) (connects_interfaceSlice ends F A c)
    ((Finset.card_le_card hc).trans hL)).2.1
  refine reaches_mono ends ?_ x y (H x ?_ y ?_)
  · intro e he
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, he⟩
  · exact Finset.mem_filter.mpr ⟨hx,rfl⟩
  · exact Finset.mem_filter.mpr ⟨hy,((component_eq_iff ends F _ _).mpr hxy).symm⟩

#print axioms localReplacement_card
#print axioms localReplacement_preserves
end KiwiLean.Wave5_7
