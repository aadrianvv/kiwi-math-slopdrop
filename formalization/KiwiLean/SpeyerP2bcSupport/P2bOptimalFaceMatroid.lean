module

public import KiwiLean.SpeyerP2bcSupport.P2bCapIndicator
public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedCuts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E : Type} [Finite E]

omit [Finite E] in
theorem symmetric_exchange_explicit (M : Matroid E) {B D : Set E}
    (hB : M.IsBase B) (hD : M.IsBase D) {i : E} (hi : i∈B\D) :
    ∃ j∈D\B, M.IsBase (insert j B\{i}) ∧ M.IsBase (insert i D\{j}) := by
  let C := M.fundCircuit i D
  let K := M.fundCocircuit i B
  have hc : M.IsCircuit C := hD.fundCircuit_isCircuit (hB.subset_ground hi.1) hi.2
  have hk : M.IsCocircuit K := fundCocircuit_isCocircuit hi.1 hB
  have ci : i∈C := M.mem_fundCircuit _ _
  have ki : i∈K := M.mem_fundCocircuit _ _
  obtain ⟨j,hj,hji⟩ := (hc.isCocircuit_inter_nontrivial hk ⟨i,ci,ki⟩).exists_ne i
  have jD : j∈D := (mem_insert_iff.mp (M.fundCircuit_subset_insert i D hj.1)).resolve_left hji
  have jB : j∉B := by
    intro h
    have H : j∈K∩B := ⟨hj.2,h⟩
    rw [M.fundCocircuit_inter_eq hi.1] at H
    exact hji (mem_singleton_iff.mp H)
  have hcD : i∈M.closure D := hD.closure_eq.symm ▸ hB.subset_ground hi.1
  have hcB : j∈M.closure B := hB.closure_eq.symm ▸ hD.subset_ground jD
  have dI := (hD.indep.mem_fundCircuit_iff hcD hi.2).mp hj.1
  have bI := (hB.indep.mem_fundCircuit_iff hcB jB).mp
    (hB.mem_fundCocircuit_iff_mem_fundCircuit.mp hj.2)
  exact ⟨j,⟨jD,jB⟩,hB.exchange_isBase_of_indep' hi.1 jB bI,hD.exchange_isBase_of_indep' jD hi.2 dI⟩

private theorem score_symmetric_swap (s : E→ℝ) {B : Set E} {i j : E}
    (hi : i∈B) (hj : j∉B) :
    baseScore s (insert j B\{i}) = baseScore s B + s j - s i := by
  classical
  have he : j≠i := fun h=>hj (h.symm ▸ hi)
  have K : (Set.toFinite (insert j B\{i})).toFinset = insert j ((Set.toFinite B).toFinset.erase i) := by
    ext x
    simp only [Set.Finite.mem_toFinset,mem_sdiff,mem_insert_iff,mem_singleton_iff,Finset.mem_insert,
      Finset.mem_erase,Set.Finite.mem_toFinset]
    constructor <;> aesop
  unfold baseScore
  rw [K,Finset.sum_insert (by simp [hj])]
  have J := Finset.sum_erase_add (Set.toFinite B).toFinset (s: E→ℝ) (show i∈(Set.toFinite B).toFinset from by simpa using hi)
  linarith

noncomputable def maximizingFaceMatroid (M : Matroid E) (s : E→ℝ) : Matroid E :=
  Matroid.ofExistsFiniteIsBase M.E
    (fun B=>M.IsBase B ∧ ∀ D,M.IsBase D→baseScore s D≤baseScore s B)
    (by obtain ⟨B,hB,h⟩ := optimal_base_exists M s; exact ⟨B,⟨hB,h⟩,Set.toFinite _⟩)
    (by
      intro B D hB hD i hi
      obtain ⟨j,hj,hb,hd⟩ := symmetric_exchange_explicit M hB.1 hD.1 hi
      have hb' := hB.2 _ hb
      have hd' := hD.2 _ hd
      rw [score_symmetric_swap s hi.1 hj.2] at hb'
      rw [score_symmetric_swap s hj.1 hi.2] at hd'
      have e : s i=s j := by linarith
      refine ⟨j,hj,?_,fun U hU=>?_⟩
      · rw [insert_sdiff_singleton_comm (show j≠i from fun h=>hj.2 (h.symm ▸ hi.1))]
        exact hb
      · rw [insert_sdiff_singleton_comm (show j≠i from fun h=>hj.2 (h.symm ▸ hi.1))]
        rw [score_symmetric_swap s hi.1 hj.2,←e,add_sub_cancel_right]
        exact hB.2 U hU)
    (fun _ h=>h.1.subset_ground)

#print axioms maximizingFaceMatroid
end KiwiLean.Speyer.Structure.Penultimate
