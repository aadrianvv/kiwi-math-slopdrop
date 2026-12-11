module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerGreedyPrefix

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
variable {E : Type*} [Finite E]

theorem improving_exchange_of_prefix_not_basis (M : Matroid E) {B U : Set E}
    (hB : M.IsBase B) (hU : U ⊆ M.E) (h : ¬M.IsBasis (B∩U) U) :
    ∃ i ∈ B \ U, ∃ j ∈ U \ B, M.IsBase (insert j (B \ {i})) := by
  have hI : M.Indep (B∩U) := hB.indep.inter_right _
  have hn : ¬U ⊆ M.closure (B∩U) :=
    fun hu => h (isBasis_iff_indep_closure.mpr ⟨hI,hu,inter_subset_right⟩)
  obtain ⟨j,hju,hjc⟩ := Set.not_subset.mp hn
  have hjB : j∉B := fun hj => hjc (M.mem_closure_of_mem' ⟨hj,hju⟩ (hU hju))
  have hjE := hU hju
  have hiI : M.Indep (insert j (B∩U)) := (hI.insert_indep_iff.mpr (Or.inl ⟨hjE,hjc⟩))
  have hC := hB.fundCircuit_isCircuit hjE hjB
  have hCc : ¬M.fundCircuit j B ⊆ insert j (B∩U) :=
    fun h => hC.not_indep (hiI.subset h)
  obtain ⟨i,hiC,hiN⟩ := Set.not_subset.mp hCc
  have hni : i≠j := fun h => hiN (h.symm ▸ mem_insert _ _)
  have hiB : i∈B := (show i∈insert j B from M.fundCircuit_subset_insert j B hiC).resolve_left hni
  have hiU : i∉U := fun h => hiN (mem_insert_of_mem _ ⟨hiB,h⟩)
  have hjcl : j∈M.closure B := by rwa [hB.closure_eq]
  have hi := (hB.indep.mem_fundCircuit_iff hjcl hjB).mp hiC
  rw [← Set.insert_sdiff_singleton_comm hni.symm] at hi
  refine ⟨i,⟨hiB,hiU⟩,j,⟨hju,hjB⟩,(zRank_special_base_iff.mpr ?_)⟩
  have hcard : zCard (insert j (B \ {i})) = zCard B := by
    have H := zCard_insert (X := B \ {i}) (e:=i) (by simp)
    rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hiB] at H
    rw [zCard_insert (fun h => hjB h.1)]
    exact H.symm
  exact ⟨hi.subset_ground,zRank_eq_zCard_of_basis hi.isBasis_self,
    hcard.trans (zRank_special_base_iff.mp hB).2.2⟩

theorem nongreedy_has_cross_exchange {n : ℕ} (M : Matroid (Fin n)) (s : FinOrder n)
    (hG : M.E=univ) {B : Set (Fin n)} (hB : M.IsBase B)
    (hne : B ≠ greedyPrefixSet M s n) :
    ∃ i∈B, ∃ j∉B, atPos s j < atPos s i ∧ M.IsBase (insert j (B \ {i})) := by
  obtain ⟨k,_,hsmall⟩ := distinct_base_has_smaller_prefix M s hG hB hne
  let U := orderPrefixSet s k
  have hu : U ⊆ M.E := by simp [hG]
  obtain ⟨i,hi,j,hj,hE⟩ := improving_exchange_of_prefix_not_basis M hB hu
    (fun h => hsmall.ne (zRank_eq_zCard_of_basis h).symm)
  refine ⟨i,hi.1,j,hj.2,?_,hE⟩
  have hix : ¬atPos s i<k := hi.2
  have hjx : atPos s j<k := hj.1
  omega

#print axioms nongreedy_has_cross_exchange
end KiwiLean.Speyer.Structure
