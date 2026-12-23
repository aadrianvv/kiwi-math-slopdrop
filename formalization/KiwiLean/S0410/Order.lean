module

public import KiwiLean.S0410.Normalize

@[expose] public section

namespace KiwiLean.S0410

theorem length_triples_nine : (triples 9).length = 55 := by
  decide +kernel

def facetIdx (a : Fin 3 → ℕ) : ℕ := (triples 9).idxOf (Triple.ofFun a)

theorem ofFun_mem_triples {a : Fin 3 → ℕ} (ha : totalDegree a = 9) :
    Triple.ofFun a ∈ triples 9 := by
  rw [mem_triples, Triple.ofFun_degree]
  exact ha

theorem facetIdx_lt {a : Fin 3 → ℕ} (ha : totalDegree a = 9) : facetIdx a < 55 := by
  rw [← length_triples_nine]
  exact List.idxOf_lt_length_of_mem (ofFun_mem_triples ha)

theorem facet_facetIdx {a : Fin 3 → ℕ} (ha : totalDegree a = 9) :
    facet (facetIdx a) = Triple.ofFun a := by
  have hidx : List.idxOf (Triple.ofFun a) (triples 9) < (triples 9).length :=
    List.idxOf_lt_length_of_mem (ofFun_mem_triples ha)
  unfold facetIdx
  rw [facet_eq_getD_triples, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hidx]
  exact List.getElem_idxOf hidx

theorem exists_ordered_quartet (F : Finset (Fin 3 → ℕ))
    (hdeg : ∀ a ∈ F, totalDegree a = 9) (hcard : F.card = 4) :
    ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 55 ∧
      ([facet i, facet j, facet k, facet l].map Triple.toFun).toFinset = F := by
  classical
    let raw := F.toList.map facetIdx
    let sorted := raw.mergeSort (fun a b => decide (a ≤ b))
    have hrawlen : raw.length = 4 := by simp [raw, Finset.length_toList, hcard]
    have hsortlen : sorted.length = 4 :=
      (List.mergeSort_perm raw _).length_eq.trans hrawlen
    obtain ⟨i, j, k, l, hs⟩ := List.length_eq_four.mp hsortlen
    have hperm : sorted.Perm raw := List.mergeSort_perm raw _
    have hp : List.Pairwise (· ≤ ·) sorted := List.pairwise_mergeSort' (· ≤ ·) raw
    have hn : sorted.Nodup := by
      rw [List.nodup_mergeSort]
      apply List.Nodup.map_on (f := facetIdx) ?_ (Finset.nodup_toList F)
      intro a ha b hb hab
      rw [Finset.mem_toList] at ha hb
      apply Triple.ofFun_injective
      apply (List.idxOf_inj (l := triples 9) (ofFun_mem_triples (hdeg a ha))).mp
      exact hab
    rw [hs] at hp hn hperm
    have bound_of_mem {r : ℕ} (hr : r ∈ raw) : r < 55 := by
      rcases List.mem_map.mp hr with ⟨a, ha, rfl⟩
      exact facetIdx_lt (hdeg a (Finset.mem_toList.mp ha))
    have toFun_facet_mem {r : ℕ} (hr : r ∈ raw) : Triple.toFun (facet r) ∈ F := by
      rcases List.mem_map.mp hr with ⟨a, ha, rfl⟩
      rw [facet_facetIdx (hdeg a (Finset.mem_toList.mp ha)), Triple.toFun_ofFun]
      exact Finset.mem_toList.mp ha
    have hijle : i ≤ j := (List.pairwise_cons.mp hp).1 j (by simp)
    have hp₁ := (List.pairwise_cons.mp hp).2
    have hjkle : j ≤ k := (List.pairwise_cons.mp hp₁).1 k (by simp)
    have hp₂ := (List.pairwise_cons.mp hp₁).2
    have hkll : k ≤ l := (List.pairwise_cons.mp hp₂).1 l (by simp)
    have hijne : i ≠ j := by
      intro e
      subst j
      simp at hn
    have hjkne : j ≠ k := by
      intro e
      subst k
      simp at hn
    have hklne : k ≠ l := by
      intro e
      subst l
      simp at hn
    have hij : i < j := lt_of_le_of_ne hijle hijne
    have hjk : j < k := lt_of_le_of_ne hjkle hjkne
    have hkl : k < l := lt_of_le_of_ne hkll hklne
    have hl55 : l < 55 := bound_of_mem (hperm.mem_iff.mp (by simp))
    refine ⟨i, j, k, l, hij, hjk, hkl, hl55, ?_⟩
    ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · intro hx
      rcases hx with ⟨t, ht, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h | h <;> cases h
      · apply toFun_facet_mem
        apply hperm.mem_iff.mp
        simp
      · apply toFun_facet_mem
        apply hperm.mem_iff.mp
        simp
      · apply toFun_facet_mem
        apply hperm.mem_iff.mp
        simp
      · apply toFun_facet_mem
        apply hperm.mem_iff.mp
        simp
    · intro hx
      let r := facetIdx x
      have hrRaw : r ∈ raw := by
        apply List.mem_map.mpr
        exact ⟨x, Finset.mem_toList.mpr hx, rfl⟩
      have hrSorted : r ∈ [i, j, k, l] := hperm.mem_iff.mpr hrRaw
      refine ⟨facet r, ?_, ?_⟩
      · change facet r ∈ [i, j, k, l].map facet
        exact List.mem_map.mpr ⟨r, hrSorted, rfl⟩
      · rw [show facet r = Triple.ofFun x from facet_facetIdx (hdeg x hx),
          Triple.toFun_ofFun]

end KiwiLean.S0410
