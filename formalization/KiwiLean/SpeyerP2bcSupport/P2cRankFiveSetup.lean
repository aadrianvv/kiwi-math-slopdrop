module

public import KiwiLean.SpeyerP2bcSupport.P2cContractionClassRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

theorem no_two_circuit_in_three_connected (M : Matroid E) (hm : CircuitConnected M)
    (h2 : ∀ A B, ¬ProperTwoSeparation M A B) (hN : 4≤ M.E.ncard)
    {C : Set E} (hc : C.ncard=2) : ¬ M.IsCircuit C := by
  intro hC
  let B := M.E\C
  have hd : Disjoint C B := disjoint_sdiff_right
  have hU : C∪B=M.E := by rw [union_comm]; exact sdiff_union_of_subset hC.subset_ground
  have hb : 2≤ B.ncard := by
    have H := ncard_union_eq hd
    rw [hU,hc] at H
    omega
  have my := circuit_zRank_add_one hC
  rw [zCard_ncard,hc] at my
  have r := zRank_mono M (sdiff_subset : B⊆M.E)
  change zRank M B≤ zRank M M.E at r
  have hcM := (rankConnected_iff_circuitConnected M).mpr hm
  have H := zRank_submod M C B
  rw [hd.inter_eq,KiwiLean.Speyer.Penultimate.zRank_empty,zero_add,hU] at H
  have Q : zRank M C+zRank M B≠zRank M M.E := fun h =>
    hcM C B ⟨hC.nonempty,(ncard_pos (s:=B)).mp (by omega),hd,hU,h⟩
  exact h2 C B ⟨hd,hU,hc.ge,hb,by omega⟩

theorem finite_matroid_longest_circuit (M : Matroid E) (hm : CircuitConnected M)
    (hN : 2≤ M.E.ncard) :
    ∃ C, M.IsCircuit C ∧ ∀ J,M.IsCircuit J→J.ncard≤ C.ncard := by
  let I : Finset (Set E) := Finset.univ.filter M.IsCircuit
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_ncard_iff_nontrivial.mp (show 1< M.E.ncard by omega)
  obtain ⟨J,hJ,_,_⟩ := hm x hx y hy hxy
  have hn : I.Nonempty := ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩⟩
  obtain ⟨C,hC,hMax⟩ := Finset.exists_max_image I ncard hn
  exact ⟨C,(Finset.mem_filter.mp hC).2,fun J hJ=> hMax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩)⟩

theorem contraction_has_indep_pair (M : Matroid E) {C : Set E} (hC : M.IsCircuit C)
    (hr : 5≤ M.eRank.toNat) (hc4 : C.ncard≤4) :
    ∃ x y : E, x≠y ∧ (M ／ C).Indep {x,y} := by
  let P := M ／ C
  have h := zRank_contract_add M hC.subset_ground (hX:=(show P.E⊆M.E\C from Subset.rfl))
  have hU : P.E∪C=M.E := sdiff_union_of_subset hC.subset_ground
  rw [hU] at h
  have rC := circuit_zRank_add_one hC
  rw [zCard_ncard] at rC
  have rM : 5≤ zRank M M.E := by simpa [zRank,eRk_ground] using hr
  have q : 2≤ zRank P P.E := by
    change zRank P P.E+zRank M C=zRank M M.E at h
    omega
  obtain ⟨I,hI⟩ := P.exists_isBase
  have rr := zRank_eq_zCard_of_basis hI.isBasis_ground
  have hi : 1< I.ncard := by rw [zCard_ncard] at rr; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_ncard_iff_nontrivial.mp hi
  exact ⟨x,y,hxy,hI.indep.subset (pair_subset hx hy)⟩

theorem longest_short_circuit_has_four (M : Matroid E) (hm : CircuitConnected M)
    {C : Set E} (hC : M.IsCircuit C) (hMax : ∀ J,M.IsCircuit J→J.ncard≤ C.ncard)
    (hc4 : C.ncard≤4) {x : E} (hx : (M ／ C).IsNonloop x) :
    C.ncard=4 := by
  have h : x∈M.E\C := hx.mem_ground
  obtain ⟨c,hc⟩ := hC.nonempty
  have hxne : x≠c := fun q=> h.2 (q.symm ▸ hc)
  obtain ⟨K,hK,hxK,hcK⟩ := hm x h.1 c (hC.subset_ground hc) hxne
  obtain ⟨J,hJ,hxJ,hJK⟩ := contraction_circuit_through M hK ⟨hxK,h.2⟩
  have Hn : ¬M.IsCircuit J := by
    intro q
    have E₀ := q.eq_of_subset_isCircuit hK (hJK.trans sdiff_subset)
    exact (hJK (E₀.symm ▸ hcK)).2 hc
  have lb : 2≤ J.ncard := by
    by_contra! hsz
    have E₀ : {x}=J := Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hxJ) (by rw [ncard_singleton]; omega)
    exact (E₀.symm ▸ hJ).not_indep hx.indep
  have H := crossing_contraction_circuit_bound M hC hJ Hn hMax
  omega

theorem indep_triple_in_rank_ge_three (M : Matroid E) {S : Set E} (hS : S⊆M.E)
    (hr : 3≤ zRank M S) :
    ∃ a b c : E, a≠b ∧ a≠c ∧ b≠c ∧ ({a,b,c}:Set E)⊆S ∧ M.Indep {a,b,c} := by
  obtain ⟨I,hI⟩ := M.exists_isBasis S hS
  have hh := zRank_eq_zCard_of_basis hI
  rw [zCard_ncard] at hh
  have hn : 1< I.ncard := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_ncard_iff_nontrivial.mp hn
  have H : ¬I⊆({a,b}:Set E) := by
    intro h
    have Q := ncard_le_ncard h
    rw [ncard_pair hab] at Q
    omega
  obtain ⟨c,hc,hnc⟩ := not_subset.mp H
  have hac : a≠c := fun eq=> hnc (eq ▸ (by simp : a∈({a,b}:Set E)))
  have hbc : b≠c := fun eq=> hnc (eq ▸ (by simp : b∈({a,b}:Set E)))
  have U : ({a,b,c}:Set E)⊆I := insert_subset ha (pair_subset hb hc)
  exact ⟨a,b,c,hab,hac,hbc,U.trans hI.subset,hI.indep.subset U⟩

#print axioms longest_short_circuit_has_four
end KiwiLean.Speyer.Structure.Cells
