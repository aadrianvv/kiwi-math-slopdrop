module

public import KiwiLean.SpeyerP2bcSupport.P2cSmallContraction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem zRank_insert_eq_of_closure (M : Matroid E) {e : E} {X : Set E} (h : e∈M.closure X) :
    zRank M (insert e X)=zRank M X := by
  unfold zRank
  rw [←eRk_closure_eq M (insert e X),closure_insert_eq_of_mem_closure h,eRk_closure_eq]

/-- Longest-circuit contractions have circumference at most two under the
counterexample hypotheses of the rank-six circumference theorem. -/
theorem longest_short_circuit_contract_bound (M : Matroid E) (hm : CircuitConnected M)
    {C : Set E} (hC : M.IsCircuit C) (hMax : ∀ K, M.IsCircuit K → K.ncard≤ C.ncard)
    (hCs : C.ncard≤5) {J : Set E} (hJ : (M ／ C).IsCircuit J) :
    J.ncard≤2 := by
  by_contra! hsz
  let P := M ／ C
  have asM (A : Set E) (ha : P.IsCircuit A) (hs : 3≤ A.ncard) : M.IsCircuit A := by
    by_contra hn
    have H := crossing_contraction_circuit_bound M hC ha hn hMax
    omega
  have hJM := asM J hJ (by omega)
  obtain ⟨d,hd⟩ := hJ.nonempty
  have hdG : d∈M.E\C := hJ.subset_ground hd
  obtain ⟨a,ha⟩ := hC.nonempty
  have dne : d≠a := fun h=> hdG.2 (h.symm ▸ ha)
  obtain ⟨K,hK,hdK,haK⟩ := hm d hdG.1 a (hC.subset_ground ha) dne
  obtain ⟨B,hB,hdB,hBK⟩ := contraction_circuit_through M hK ⟨hdK,hdG.2⟩
  have hBn : ¬M.IsCircuit B := by
    intro h
    have h' := h.eq_of_subset_isCircuit hK (hBK.trans sdiff_subset)
    exact (hBK (h'.symm ▸ haK)).2 ha
  have hBsz := crossing_contraction_circuit_bound M hC hB hBn hMax
  have ht : B.ncard=2 := by
    by_contra w
    have bl : B.ncard≤1 := by omega
    have eq : B={d} := by
      symm
      apply Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hdB)
      simpa using bl
    have hD : ({d}:Set E)⊂J := (singleton_subset_iff.mpr hd).ssubset_of_ne (by
      intro q
      rw [←q,ncard_singleton] at hsz
      omega)
    exact (eq ▸ hB).not_indep (hJ.ssubset_indep hD)
  obtain ⟨x,y,hxy,eq⟩ := ncard_eq_two.mp ht
  have hPair : ∃ e, e≠d ∧ B={d,e} := by
    rw [eq] at hdB
    rcases (show d=x ∨ d=y by simpa using hdB) with q|q
    · exact ⟨y,q.symm ▸ hxy.symm,by rw [eq,q]⟩
    · exact ⟨x,q.symm ▸ hxy,by rw [eq,q,pair_comm]⟩
  obtain ⟨e,he,hBe⟩ := hPair
  have heJ : e∉J := by
    intro hj
    have bJ : B⊆J := hBe.symm ▸ pair_subset hd hj
    have E₀ := hB.eq_of_subset_isCircuit hJ bJ
    rw [←E₀,ht] at hsz
    omega
  have heB : e∈B := hBe.symm ▸ (show e∈({d,e}:Set E) by simp)
  have heG : e∈M.E\C := hB.subset_ground heB
  have hBpair : P.IsCircuit {d,e} := hBe ▸ hB
  obtain ⟨V,hV,hVI,heV,hVs⟩ := pair_contraction_extends_large_circuit P hJ (by omega) hd heJ hBpair
  have hVM := asM V hV hVs
  have hs : V\{e}⊆J := by
    intro i hi
    have H := hVI hi.1
    exact (mem_insert_iff.mp H).resolve_left hi.2
  have hecl : e∈M.closure J :=
    M.closure_subset_closure hs (hVM.mem_closure_sdiff_singleton_of_mem heV)
  have hX : insert e J⊆M.E\C := insert_subset heG hJ.subset_ground
  have H := zRank_contract_add M hC.subset_ground hJ.subset_ground
  have Hm := circuit_zRank_add_one hJM
  have Hp := circuit_zRank_add_one hJ
  have H' : zRank M (insert e J∪C)=zRank M (insert e J)+zRank M C := by
    rw [insert_union,zRank_insert_eq_of_closure M (M.closure_subset_closure subset_union_left hecl),
      zRank_insert_eq_of_closure M hecl]
    omega
  have eqR := contract_restrict_eq_of_rank_additive M hC.subset_ground hX H'
  have hBI : B⊆insert e J := by rw [hBe]; exact pair_subset (mem_insert_of_mem _ hd) (mem_insert _ _)
  have hBM : M.IsCircuit B := by
    have hu := hB.isCircuit_restrict_of_subset hBI
    rw [eqR] at hu
    exact ((restrict_isCircuit_iff (hX.trans sdiff_subset)).mp hu).1
  exact hBn hBM

#print axioms longest_short_circuit_contract_bound
end KiwiLean.Speyer.Structure.Cells
