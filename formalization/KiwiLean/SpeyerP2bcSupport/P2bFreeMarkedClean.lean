module

public import KiwiLean.SpeyerP2bcSupport.P2bFreeMarkedGSum

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators ENat
variable {E : Type} [Fintype E]

private theorem free_indep_full_zCard_isBase (M : Matroid E) {X : Set E} (hI : M.Indep X)
    (h : zCard X=zRank M M.E) : M.IsBase X := by
  apply hI.isBase_of_eRk_ge (Set.toFinite _)
  rw [hI.eRk_eq_encard]
  obtain ⟨B,hB⟩ := M.exists_isBase
  have K := h.trans (card_base_to_rank M hB).symm
  have c : X.ncard=B.ncard := by simpa only [zCard_ncard,Int.ofNat_inj] using K
  rw [←hB.encard_eq_eRank,
    ←ENat.natCast_toNat_eq_self.mpr (Set.toFinite X).encard_lt_top.ne,
    ←ENat.natCast_toNat_eq_self.mpr (Set.toFinite B).encard_lt_top.ne]
  exact_mod_cast c.symm.le

theorem freeMarked_lift_base (N : Matroid E) (hg : N.E=univ) (B : Set E) (hB : N.IsBase B) : (freeMarked N).IsBase (Option.some '' B) := by
  classical
  have ep : Option.some ⁻¹' (Option.some '' B)=B := (Option.some_injective E).preimage_image B
  have I : (freeMarked N).Indep (Option.some '' B) := by
    apply (Cells.zRank_eq_zCard_iff _ _).mp
    rw [freeMarked,capMarkMatroid_rank,markedRank,ep,Cells.some_image_zCard]
    simpa using zRank_eq_zCard_of_basis hB.indep.isBasis_self
  apply free_indep_full_zCard_isBase _ I
  rw [freeMarked,capMarkMatroid_ground,capMarkMatroid_rank,markedRank,Cells.some_image_zCard]
  simpa [spansRankCut,hg] using card_base_to_rank N hB

theorem freeMarked_exchange_mark (N : Matroid E) (hg : N.E=univ) (B : Set E) (hB : N.IsBase B) (i : E) (hi : i∈B) :
    (freeMarked N).IsBase (insert none (Option.some '' (B\{i}))) := by
  classical
  let A := B\{i}
  let U : Set (Option E) := insert none (Option.some '' A)
  have ep : Option.some ⁻¹' U=A := by ext j; simp [U]
  have ca : zCard A+1=zCard B := by
    rw [show B=insert i A from (show insert i A=B by rw [show A=B\{i} from rfl,insert_sdiff_singleton,insert_eq_of_mem hi]).symm,zCard_insert (by simp [A])]
  have rA : zRank N A=zCard A := zRank_eq_zCard_of_basis (hB.indep.sdiff _).isBasis_self
  have full : zRank N univ=zCard B := hg ▸ (card_base_to_rank N hB).symm
  have ns : ¬spansRankCut N A := by intro hf; unfold spansRankCut at hf; omega
  have cU : zCard U=zCard A+1 := by
    rw [show U=insert none (Option.some '' A) from rfl,zCard_insert (by simp),Cells.some_image_zCard]
  have I : (freeMarked N).Indep U := by
    apply (Cells.zRank_eq_zCard_iff _ _).mp
    rw [freeMarked,capMarkMatroid_rank,markedRank,ep,rA,cU]
    simp [U,ns]
  change (freeMarked N).IsBase U
  apply free_indep_full_zCard_isBase _ I
  rw [freeMarked,capMarkMatroid_ground,capMarkMatroid_rank,markedRank,cU]
  simp [spansRankCut,full,ca]

theorem freeMarked_clean_of_loopless (N : Matroid E) (hg : N.E=univ)
    (hN : ∀ i,N.IsNonloop i) (hpos : 0<zRank N univ) : cleanGround (freeMarked N) := by
  classical
  let H := freeMarked_lift_base N hg
  let J := freeMarked_exchange_mark N hg
  intro j _
  cases j with
  | none =>
    obtain ⟨B,hB⟩ := N.exists_isBase
    have n : B.Nonempty := by
      by_contra he
      have hb : zCard B=zRank N univ := hg ▸ card_base_to_rank N hB
      rw [Set.not_nonempty_iff_eq_empty.mp he] at hb
      simp [zCard] at hb
      omega
    obtain ⟨i,hi⟩ := n
    exact ⟨(J B hB i hi).indep.isNonloop_of_mem (mem_insert _ _),
      fun hf=>by simpa using hf.mem_of_isBase (H B hB)⟩
  | some i =>
    obtain ⟨B,hB,hi⟩ := (hN i).exists_mem_isBase
    exact ⟨(H B hB).indep.isNonloop_of_mem (mem_image_of_mem _ hi),
      fun hf=>by simpa using hf.mem_of_isBase (J B hB i hi)⟩

theorem freeMarked_circuit_of_base (N : Matroid E) (hg : N.E=univ) {B : Set E}
    (hB : N.IsBase B) :
    (freeMarked N).IsCircuit (insert none (Option.some '' B)) := by
  let S := freeMarked N
  let U := insert none (Option.some '' B)
  have ug : U⊆S.E := capMarkMatroid_ground N _ _ ▸ subset_univ _
  rw [isCircuit_iff_minimal_not_indep ug]
  refine ⟨?_,?_⟩
  · intro h
    have I := freeMarked_lift_base N hg B hB
    have he := I.eq_of_subset_indep h (subset_insert _ _)
    have H : none∈Option.some '' B := he ▸ (mem_insert _ _ : none∈U)
    simp at H
  · intro V hn hV
    by_contra he
    have ss : V ⊂ U := ssubset_iff_subset_not_subset.mpr ⟨hV,he⟩
    obtain ⟨j,hju,hjv⟩ := Set.exists_of_ssubset ss
    apply hn
    cases j with
    | none =>
      apply (freeMarked_lift_base N hg B hB).indep.subset
      intro i hi
      have hh := hV hi
      exact (mem_insert_iff.mp hh).resolve_left (by rintro rfl; exact hjv hi)
    | some i =>
      have hi : i∈B := by simpa [U] using hju
      apply (freeMarked_exchange_mark N hg B hB i hi).indep.subset
      intro j hj
      have hh := hV hj
      rcases mem_insert_iff.mp hh with rfl|⟨j,hjB,rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨j,⟨hjB,fun E=>hjv ((mem_singleton_iff.mp E) ▸ hj)⟩,rfl⟩

theorem freeMarked_connected_of_loopless (N : Matroid E) (hg : N.E=univ)
    (hN : ∀ i,N.IsNonloop i) : CircuitConnected (freeMarked N) := by
  intro i hi j hj hij
  have K (a : E) : ∃ U,(freeMarked N).IsCircuit U ∧ some a∈U ∧ none∈U := by
    obtain ⟨B,hB,ha⟩ := (hN a).exists_mem_isBase
    exact ⟨_,freeMarked_circuit_of_base N hg hB,mem_insert_of_mem _ (mem_image_of_mem _ ha),mem_insert _ _⟩
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some b =>
      obtain ⟨U,hU,hb,h0⟩ := K b
      exact ⟨U,hU,h0,hb⟩
  | some a =>
    obtain ⟨U,hU,ha,h0⟩ := K a
    cases j with
    | none => exact ⟨U,hU,ha,h0⟩
    | some b =>
      obtain ⟨V,hV,hb,h0'⟩ := K b
      exact circuit_join hU hV ha hb ⟨none,h0,h0'⟩

#print axioms freeMarked_connected_of_loopless
#print axioms freeMarked_clean_of_loopless
end KiwiLean.Speyer.Structure.Penultimate
