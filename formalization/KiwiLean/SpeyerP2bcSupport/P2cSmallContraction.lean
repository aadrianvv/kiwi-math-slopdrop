module

public import KiwiLean.SpeyerP2bcSupport.P2cCrossingCircuitBound

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem contraction_circuit_through (M : Matroid E) {C K : Set E} (hK : M.IsCircuit K)
    {d : E} (hd : d∈K\C) :
    ∃ B, (M ／ C).IsCircuit B ∧ d∈B ∧ B⊆K\C := by
  let X := (K\C)\{d}
  have hdf : d∉X := by simp [X]
  have hcl : d∈(M ／ C).closure X := by
    rw [contract_closure_eq]
    refine ⟨M.closure_subset_closure ?_ (hK.mem_closure_sdiff_singleton_of_mem hd.1),hd.2⟩
    intro x hx
    by_cases h : x∈C
    · exact Or.inr h
    · exact Or.inl ⟨⟨hx.1,h⟩,hx.2⟩
  obtain ⟨B,hB,hBC,hdB⟩ := (mem_closure_iff_exists_isCircuit hdf).mp hcl
  exact ⟨B,hBC,hdB,hB.trans (insert_subset hd (sdiff_subset : X⊆K\C))⟩

theorem contract_restrict_eq_of_rank_additive (M : Matroid E) {C X : Set E}
    (hC : C⊆M.E) (hX : X⊆M.E\C)
    (hr : zRank M (X∪C)=zRank M X+zRank M C) :
    (M ／ C) ↾ X=M ↾ X := by
  apply matroid_eq_of_zRanks (by simp)
  intro Y hY
  change Y⊆X at hY
  have H := rank_split_additive (KiwiLean.Speyer.Penultimate.zRank_empty M) (zRank_submod M) (subset_sdiff.mp hX).2
    hr.symm hY (Subset.rfl : C⊆C)
  have K := zRank_contract_add M hC (hY.trans hX)
  have r₁ : zRank ((M ／ C) ↾ X) Y=zRank (M ／ C) Y := by simp [zRank,(M ／ C).restrict_eRk_eq hY]
  have r₂ : zRank (M ↾ X) Y=zRank M Y := by simp [zRank,M.restrict_eRk_eq hY]
  omega

theorem pair_contraction_extends_large_circuit (P : Matroid E) {J : Set E} (hJ : P.IsCircuit J)
    (hJs : 3≤ J.ncard) {d e : E} (hd : d∈J) (he : e∉J) (hP : P.IsCircuit {d,e}) :
    ∃ K, P.IsCircuit K ∧ K⊆insert e J ∧ e∈K ∧ 3≤ K.ncard := by
  have hP' : P.IsCircuit {e,d} := by rwa [pair_comm]
  have heN : P.IsNonloop e := by
    apply indep_singleton.mp
    apply hP.ssubset_indep
    exact (singleton_subset_iff.mpr (by simp)).ssubset_of_ne (by intro h; exact he ((show d∈({e}:Set E) from h.symm ▸ (by simp)) ▸ hd))
  have hrJ : 2≤ zRank P J := by
    have H := circuit_zRank_add_one hJ
    rw [zCard_ncard] at H
    omega
  have rE : zRank P (P.closure {e})=1 := by simp [zRank,heN.eRk_eq]
  have notsub : ¬J⊆P.closure {e} := by
    intro h
    have hh := zRank_mono P h
    omega
  obtain ⟨f,hfJ,hf⟩ := not_subset.mp notsub
  have hfe : f≠e := fun q=> he (q ▸ hfJ)
  let N := P ↾ (insert e J)
  have hJs' : N.IsCircuit J := hJ.isCircuit_restrict_of_subset (subset_insert _ _)
  have hP₀ : N.IsCircuit {e,d} := hP'.isCircuit_restrict_of_subset (pair_subset (mem_insert _ _) (mem_insert_of_mem _ hd))
  have eh : e∈({e,d}:Set E) := by simp
  obtain ⟨K,hK,heK,hfK⟩ := circuit_join hP₀ hJs' eh hfJ ⟨d,by simp,hd⟩
  have hg : insert e J⊆P.E := insert_subset heN.mem_ground hJ.subset_ground
  have H := (restrict_isCircuit_iff hg).mp hK
  refine ⟨K,H.1,H.2,heK,?_⟩
  have hp : ({e,f}:Set E)⊆K := pair_subset heK hfK
  have hn : K≠{e,f} := by
    intro q
    have Q := (heN.closure_eq_closure_iff_isCircuit_of_ne hfe.symm).mpr (q ▸ H.1)
    exact hf (Q.symm ▸ P.mem_closure_self f)
  have hL := ncard_lt_ncard (hp.ssubset_of_ne (Ne.symm hn))
  rw [ncard_pair hfe.symm] at hL
  omega

#print axioms contraction_circuit_through
#print axioms pair_contraction_extends_large_circuit
end KiwiLean.Speyer.Structure.Cells
