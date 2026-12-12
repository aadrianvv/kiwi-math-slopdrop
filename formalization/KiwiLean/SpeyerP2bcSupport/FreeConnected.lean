module

public import KiwiLean.SpeyerP2bcSupport.FreeExtension

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Matroid Set
open scoped Classical
variable {n : ℕ}

theorem addFreePoint_indep {M : Matroid (Fin n)} (X : Set (Fin (n+1))) :
    (addFreePoint M).Indep X ↔ M.Indep (Fin.castSucc ⁻¹' X) ∧ X.ncard ≤ M.eRank.toNat := by
  rw [addFreePoint,rankCap_indep,comap_indep_iff,sum_indep_iff]
  have H : Sum.inl ⁻¹' ((finSumFinEquiv (m:=n) (n:=1)).symm '' X) = Fin.castSucc ⁻¹' X := by
    ext i
    change Sum.inl i ∈ (finSumFinEquiv (m:=n) (n:=1)).symm '' X ↔ _
    rw [Equiv.image_symm_eq_preimage]
    simp [finSumFinEquiv_apply_left,Fin.castSucc]
  rw [H]
  simp [((finSumFinEquiv (m:=n) (n:=1)).symm).injective.injOn]

theorem addFreePoint_circuit_of_base {M : Matroid (Fin n)} (hM : M.E=univ)
    {B : Set (Fin n)} (hB : M.IsBase B) :
    (addFreePoint M).IsCircuit (insert (Fin.last n) (Fin.castSucc '' B)) := by
  let C := insert (Fin.last n) (Fin.castSucc '' B)
  have hc : C ⊆ (addFreePoint M).E := by simp [addFreePoint_ground M hM]
  rw [isCircuit_iff_minimal_not_indep hc]
  have hf : Fin.last n ∉ Fin.castSucc '' B := by
    rintro ⟨i,_,h⟩
    exact Fin.castSucc_ne_last _ h
  have hcard : C.ncard = M.eRank.toNat+1 := by
    change (insert (Fin.last n) (Fin.castSucc '' B)).ncard = _
    rw [ncard_insert_of_notMem hf,Set.ncard_image_of_injective _ (Fin.castSucc_injective _)]
    exact congrArg (·+1) (congrArg ENat.toNat hB.encard_eq_eRank)
  refine ⟨fun h => ?_,fun J hJ hJC => ?_⟩
  · have H := (addFreePoint_indep C).mp h
    omega
  · by_contra he
    have H := (ssubset_iff_subset_not_subset.mpr ⟨hJC,he⟩)
    have hsmall := ncard_lt_ncard H
    apply hJ
    rw [addFreePoint_indep]
    refine ⟨hB.indep.subset ?_,by omega⟩
    intro i hi
    have hh := hJC hi
    change i.castSucc ∈ insert (Fin.last n) (Fin.castSucc '' B) at hh
    rcases (mem_insert_iff.mp hh) with q | ⟨j,hj,hij⟩
    · exact (Fin.castSucc_ne_last i q).elim
    · exact (Fin.castSucc_injective _ hij) ▸ hj

theorem addFreePoint_connected {M : Matroid (Fin n)} (hM : M.E=univ)
    (hN : ∀ i, M.IsNonloop i) : CircuitConnected (addFreePoint M) := by
  intro i hi j hj hij
  have C (i : Fin (n+1)) (h : i ≠ Fin.last n) :
      ∃ U, (addFreePoint M).IsCircuit U ∧ i ∈ U ∧ Fin.last n ∈ U := by
    obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last h
    obtain ⟨B,hB,hk⟩ := (hN k).exists_mem_isBase
    exact ⟨_,addFreePoint_circuit_of_base hM hB,mem_insert_of_mem _ ⟨k,hk,rfl⟩,mem_insert _ _⟩
  by_cases hI : i=Fin.last n
  · subst i
    obtain ⟨U,hU,hjU,hiU⟩ := C j hij.symm
    exact ⟨U,hU,hiU,hjU⟩
  · by_cases hJ : j=Fin.last n
    · subst j
      exact C i hI
    · obtain ⟨U,hU,hiU,hu⟩ := C i hI
      obtain ⟨V,hV,hjV,hv⟩ := C j hJ
      exact circuit_join hU hV hiU hjV ⟨_,hu,hv⟩

#print axioms addFreePoint_connected
end KiwiLean.Speyer.Structure
