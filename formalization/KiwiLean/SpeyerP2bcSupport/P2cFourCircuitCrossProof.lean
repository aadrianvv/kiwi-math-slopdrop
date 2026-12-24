module

public import KiwiLean.SpeyerP2bcSupport.P2cFourCircuitCrossElimination

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators

variable {E : Type} [Fintype E]

theorem contraction_two_group_occupancy (M : Matroid E) {C D F K : Set E} (hK : M.IsCircuit K)
    (hU : K⊆C∪(D∪F)) (hd : Disjoint C D) (_hf : Disjoint C F)
    (hD2 : D.ncard=2) (hShort : ∀ J, (M ／ C).IsCircuit J→J.ncard≤2)
    (nlD : ∀ x∈D,(M ／ C).IsNonloop x)
    (cross : ∀ x∈D,∀ y∈F,¬(M ／ C).IsCircuit {x,y}) :
    Disjoint K D ∨ D⊆K := by
  by_cases hn : Disjoint K D
  · exact Or.inl hn
  obtain ⟨x,hxK,hxD⟩ := not_disjoint_iff_nonempty_inter.mp hn
  have hxC : x∉C := fun h=> disjoint_left.mp hd h hxD
  obtain ⟨J,hJ,hxJ,hJK⟩ := contraction_circuit_through M hK ⟨hxK,hxC⟩
  have hj : J⊆D∪F := by
    intro y hy
    exact (hU (hJK hy).1).resolve_left (hJK hy).2
  have n2 : J.ncard=2 := by
    have h := hShort J hJ
    by_contra hh
    have E₀ : {x}=J := Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hxJ) (by rw [ncard_singleton]; omega)
    exact (E₀.symm ▸ hJ).not_indep (nlD x hxD).indep
  obtain ⟨a,b,hab,eq⟩ := ncard_eq_two.mp n2
  have Ea : J⊆D := by
    have hh : x=a ∨ x=b := by simpa [eq] using hxJ
    rcases hh with rfl|rfl
    · have hB := hj (eq.symm ▸ (show b∈({x,b}:Set E) by simp))
      have hhB := hB.resolve_right (fun hb=> cross x hxD b hb (eq ▸ hJ))
      rw [eq]; exact pair_subset hxD hhB
    · have hA := hj (eq.symm ▸ (show a∈({a,x}:Set E) by simp))
      have hhA := hA.resolve_right (fun ha=> cross x hxD a ha (by rw [pair_comm]; exact eq ▸ hJ))
      rw [eq]; exact pair_subset hhA hxD
  have q := preserved_two_set_if_subset Ea n2 hD2
  exact Or.inr (q ▸ hJK.trans sdiff_subset)

theorem crossing_distinct_four_types (M : Matroid E) {C D F : Set E}
    (tt : FourPairType M C D) (ss : FourPairType M C F)
    (hc4 : C.ncard=4) (hd2 : D.ncard=2) (hf2 : F.ncard=2)
    (hd : Disjoint C D) (hf : Disjoint C F) (hDF : Disjoint D F)
    (hMax : ∀ J,M.IsCircuit J→J.ncard≤ C.ncard)
    (hShort : ∀ J,(M ／ C).IsCircuit J→J.ncard≤2)
    (nlD : ∀ x∈D,(M ／ C).IsNonloop x) (nlF : ∀ x∈F,(M ／ C).IsNonloop x)
    (cross : ∀ x∈D,∀ y∈F,¬(M ／ C).IsCircuit {x,y})
    (n₁ : ss.left≠tt.left) (n₂ : ss.left≠tt.right) :
    M.IsCircuit (D∪F) := by
  obtain ⟨c,hc,h⟩ := crossing_two_complement_pair tt ss n₁ n₂
  let W := (tt.left∪ss.left)\{c}
  change W.ncard=2 ∧ W⊆C ∧ _ at h
  obtain ⟨hw,hwc,nl,nr,ml,mr⟩ := h
  obtain ⟨d,hdD⟩ := (ncard_pos (s:=D)).mp (by omega)
  have dn : d∉F∪ss.left := by
    intro h
    rcases h with f|f
    · exact disjoint_left.mp hDF hdD f
    · exact disjoint_left.mp hd (fourPairType_left_subset ss f) hdD
  have ne : D∪tt.left≠F∪ss.left := fun q=> dn (q ▸ (Or.inl hdD : d∈D∪tt.left))
  have hEl := tt.lCircuit.elimination ss.lCircuit ne c
  obtain ⟨K,hKU,hK⟩ := hEl
  have hWK : K⊆W∪(D∪F) := by
    intro i hi
    have h := hKU hi
    rcases h.1 with (d|a)|(f|b)
    · exact Or.inr (Or.inl d)
    · exact Or.inl ⟨Or.inl a,h.2⟩
    · exact Or.inr (Or.inr f)
    · exact Or.inl ⟨Or.inr b,h.2⟩
  have hG := hWK.trans (union_subset_union_left _ hwc)
  have hdK := contraction_two_group_occupancy M hK hG hd hf hd2 hShort nlD cross
  have hfK := contraction_two_group_occupancy M hK (by rwa [union_comm F D]) hf hd hf2 hShort nlF
    (fun x hx y hy=> by rw [pair_comm]; exact cross y hy x hx)
  have recover (J : Set E) (hJ : J⊆C) (hJK : J⊆K) : J⊆W := by
    intro i hi
    rcases hWK (hJK hi) with hW|(hD|hF)
    · exact hW
    · exact (disjoint_left.mp hd (hJ hi) hD).elim
    · exact (disjoint_left.mp hf (hJ hi) hF).elim
  have notC : K≠C := by
    intro q
    have Hc := ncard_le_ncard (recover C Subset.rfl q.symm.subset)
    omega
  by_cases hd0 : Disjoint K D
  · have hh : K⊆C∪F := by intro i hi; rcases hG hi with h|(h|h); exact Or.inl h; exact (disjoint_left.mp hd0 hi h).elim; exact Or.inr h
    rcases ss.exhaustive K hK hh with q|q|q
    · exact (notC q).elim
    · exact (ml (recover ss.left (fourPairType_left_subset ss) (q.symm ▸ subset_union_right))).elim
    · exact (mr (recover ss.right (fourPairType_right_subset ss) (q.symm ▸ subset_union_right))).elim
  · by_cases hf0 : Disjoint K F
    · have hh : K⊆C∪D := by intro i hi; rcases hG hi with h|(h|h); exact Or.inl h; exact Or.inr h; exact (disjoint_left.mp hf0 hi h).elim
      rcases tt.exhaustive K hK hh with q|q|q
      · exact (notC q).elim
      · exact (nl (recover tt.left (fourPairType_left_subset tt) (q.symm ▸ subset_union_right))).elim
      · exact (nr (recover tt.right (fourPairType_right_subset tt) (q.symm ▸ subset_union_right))).elim
    · have HK : D∪F⊆K := union_subset (hdK.resolve_left hd0) (hfK.resolve_left hf0)
      have qe : D∪F=K := Set.eq_of_subset_of_ncard_le HK (by rw [ncard_union_eq hDF,hd2,hf2]; have H := hMax _ hK; omega)
      exact qe.symm ▸ hK

#print axioms crossing_distinct_four_types
end KiwiLean.Speyer.Structure.Cells
