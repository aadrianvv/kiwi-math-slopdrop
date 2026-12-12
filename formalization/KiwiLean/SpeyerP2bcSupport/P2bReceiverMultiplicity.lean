module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverBackPackage

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem componentCount_disjointSum_allow_empty (L R : Matroid E) (hd : Disjoint L.E R.E) :
    circuitComponentCount (L.disjointSum R hd)=circuitComponentCount L+circuitComponentCount R := by
  let Q := L.disjointSum R hd
  have lg : Q ↾ L.E=L := restrict_disjointSum_left_explicit L R hd
  have rg : Q ↾ R.E=R := restrict_disjointSum_right_explicit L R hd
  have hs : alwaysSaturated Q L.E := saturated_disjointSum_left_ground L R hd
  have eg : Q.E=L.E∪R.E := disjointSum_ground_eq
  have eq : Q.E \ L.E=R.E := by
    rw [eg,union_comm,union_sdiff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp hd.symm).subset]
  by_cases h : L.E.Nonempty ∧ R.E.Nonempty
  · have K : RankSplit (zRank Q) Q.E L.E R.E :=
      ⟨h.1,h.2,hd,eg.symm,eq ▸ saturated_rankSplit_compl Q hs⟩
    rw [terminalPart_rankSplit_component_count Q K,lg,rg]
  · rcases not_and_or.mp h with e|e
    · have hL : L.E=∅ := not_nonempty_iff_eq_empty.mp e
      have g : Q.E=R.E := by rw [eg,hL,empty_union]
      have r : Q=R := by rwa [←g,restrict_ground_eq_self] at rg
      have n : IsEmpty L.E := ⟨fun x=>by simpa [hL] using x.property⟩
      have k : circuitComponentCount L=0 := by
        unfold circuitComponentCount
        let : Fintype (TerminalIdx L) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_eq_zero
      change circuitComponentCount Q=_
      rw [r,k,zero_add]
    · have hR : R.E=∅ := not_nonempty_iff_eq_empty.mp e
      have g : Q.E=L.E := by rw [eg,hR,union_empty]
      have l : Q=L := by rwa [←g,restrict_ground_eq_self] at lg
      have n : IsEmpty R.E := ⟨fun x=>by simpa [hR] using x.property⟩
      have k : circuitComponentCount R=0 := by
        unfold circuitComponentCount
        let : Fintype (TerminalIdx R) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_eq_zero
      change circuitComponentCount Q=_
      rw [l,k,add_zero]

theorem receiver_fullLoss_count (M : Matroid E) {X H : Set E}
    (hH : ReceiverGroundGood M H) (hX : FullLoss M (M.E \ H) H X) :
    circuitComponentCount (M ／ X) = circuitComponentCount ((M ↾ H) ／ X)+1 := by
  have e := fullLoss_balanced_factor_zRank M hX disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset hH.2.1.subset])
  dsimp only at e
  have b : (M ／ H).E.Nonempty := by
    rw [contract_ground]
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset hH.2.1
    exact ⟨x,hx,hx'⟩
  rw [e,componentCount_disjointSum_allow_empty,
    connected_component_count_one _ hH.2.2.2.1 b]

theorem receiver_local_contraction_count (M : Matroid E) {X H : Set E}
    (hLH : X⊆H) (hH : H⊆M.E) :
    circuitComponentCount ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' X)) =
      circuitComponentCount ((M ↾ H) ／ X) := by
  let R := (M ↾ H) ／ X
  let f : H ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have hr : R.E⊆range f := by
    rw [contract_ground,restrict_ground_eq]
    change H \ X⊆range (Subtype.val : H→E)
    rw [Subtype.range_coe]
    exact sdiff_subset
  rw [receiver_subtype_contraction_eq_comap M hLH hH]
  have t := circuitComponentCount_mapEmbedding_exact (R.comap f) f
  rw [show (R.comap f).mapEmbedding f=R from map_comap hr f.injective.injOn] at t
  exact t.symm

#print axioms receiver_fullLoss_count
#print axioms receiver_local_contraction_count
end KiwiLean.Speyer.Structure.Penultimate
