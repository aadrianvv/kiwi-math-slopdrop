module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverCellBoolean
public import KiwiLean.SpeyerP2bcSupport.P2bSenderPackage

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem saturated_rankSplit_compl (Q : Matroid E) {W : Set E} (hW : alwaysSaturated Q W) :
    zRank Q W+zRank Q (Q.E \ W)=zRank Q Q.E := by
  obtain ⟨B,hB⟩ := Q.exists_isBase
  have K := zCard_union ((disjoint_sdiff_right : Disjoint W (Q.E \ W)).mono
    (inter_subset_right : B∩W⊆W) (inter_subset_right : B∩(Q.E \ W)⊆Q.E \ W))
  have e : (B∩W)∪(B∩(Q.E \ W))=B := by
    rw [←inter_union_distrib_left,union_comm W (Q.E \ W),sdiff_union_of_subset hW.1,
      inter_eq_left.mpr hB.subset_ground]
  rw [e,←zRank_eq_zCard_of_basis (hW.2 B hB),
    ←zRank_eq_zCard_of_basis ((alwaysSaturated_compl Q hW).2 B hB),
    ←zRank_eq_zCard_of_basis hB.isBasis_ground] at K
  exact K.symm

theorem terminalBlock_alwaysSaturated (Q : Matroid E) (i : TerminalIdx Q) :
    alwaysSaturated Q (terminalBlock Q i) := by
  let W := terminalBlock Q i
  have hW : W⊆Q.E := fun x hx=>hx.choose
  have z : zRank Q W+zRank Q (Q.E \ W)=zRank Q Q.E := by
    have e : terminalPart Q {i}=W := by ext x; simp [W,terminalPart]
    simpa only [e] using terminalPart_rank_add Q {i}
  refine ⟨hW,fun B hB=>?_⟩
  apply basis_of_indep_card_eq (hB.indep.inter_right _) inter_subset_right hW
  have K := zCard_union ((disjoint_sdiff_right : Disjoint W (Q.E \ W)).mono
    (inter_subset_right : B∩W⊆W) (inter_subset_right : B∩(Q.E \ W)⊆Q.E \ W))
  have e : (B∩W)∪(B∩(Q.E \ W))=B := by
    rw [←inter_union_distrib_left,union_comm W (Q.E \ W),sdiff_union_of_subset hW,
      inter_eq_left.mpr hB.subset_ground]
  rw [e,←zRank_eq_zCard_of_basis hB.isBasis_ground] at K
  have m (X : Set E) : zCard (B∩X)≤zRank Q X := by
    rw [←zRank_eq_zCard_of_basis (hB.indep.inter_right X).isBasis_self]
    exact zRank_mono Q inter_subset_right
  have m1 := m W
  have m2 := m (Q.E \ W)
  omega

theorem saturated_finset_blocks (Q : Matroid E) {W : Set E} (h : alwaysSaturated Q W) :
    ∃! s : Finset (TerminalIdx Q),terminalPart Q s=W := by
  classical
  let : Fintype (TerminalIdx Q) := Fintype.ofFinite _
  let s := Finset.univ.filter (fun i=>terminalBlock Q i⊆W)
  have hs : terminalPart Q s=W := by
    by_cases hw : W.Nonempty
    · by_cases hc : (Q.E \ W).Nonempty
      · have H : RankSplit (zRank Q) Q.E W (Q.E \ W) :=
          ⟨hw,hc,disjoint_sdiff_right,(union_comm _ _).trans (sdiff_union_of_subset h.1),
            saturated_rankSplit_compl Q h⟩
        exact terminalPart_rankSplit_left Q H
      · have e : W=Q.E := h.1.antisymm (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hc))
        have all : s=Finset.univ := by
          ext i
          simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,iff_true,e]
          exact fun _ hx=>hx.choose
        rw [all,terminalPart_univ,e]
    · have eq : W=∅ := not_nonempty_iff_eq_empty.mp hw
      have es : s=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (terminalBlock_nonempty Q i).ne_empty (subset_empty_iff.mp (eq ▸ (Finset.mem_filter.mp hi).2))
      rw [es,eq]
      simp only [terminalPart,Finset.notMem_empty,iUnion_false,iUnion_empty]
  refine ⟨s,hs,fun t ht=>?_⟩
  ext i
  obtain ⟨x,hx⟩ := terminalBlock_nonempty Q i
  constructor
  · intro hi
    have K : terminalBlock Q i⊆terminalPart Q t :=
      fun z hz=>mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hz⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht ▸ K⟩
  · intro hi
    have K : x∈terminalPart Q t := ht.symm ▸ (Finset.mem_filter.mp hi).2 hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp K
    obtain ⟨hjt,hxj⟩ := mem_iUnion.mp hj
    have eq : j=i := by
      by_contra hn
      exact Set.disjoint_left.mp (terminalBlock_disjoint Q hn) hxj hx
    exact eq ▸ hjt

#print axioms saturated_finset_blocks
end KiwiLean.Speyer.Structure.Penultimate
