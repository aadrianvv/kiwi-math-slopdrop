module

public import KiwiLean.SpeyerP2bcSupport.P2bMarkedBasisActive

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Matroid
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem zRank_of_constant_base_inter (N : Matroid E) {X : Set E} (hX : X⊆N.E)
    {k : ℤ} (h : ∀ U, N.IsBase U → zCard (U∩X)=k) : zRank N X=k := by
  obtain ⟨I,hI⟩ := N.exists_isBasis X hX
  obtain ⟨U,hU,hIU⟩ := hI.indep.exists_isBase_superset
  have K : zCard I ≤ zCard (U∩X) := by
    exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (encard_le_encard
      (subset_inter hIU hI.subset)) (finite_encard _))
  have J := indep_card_le_rank (hU.indep.inter_right X) (inter_subset_right : U∩X⊆X)
  have he := h U hU
  have hr := zRank_eq_zCard_of_basis hI
  omega

theorem rankSplit_of_constant_base_inter (N : Matroid E) {X : Set E} (hX : X⊆N.E)
    (hXne : X.Nonempty) (hYne : (N.E\X).Nonempty)
    {k : ℤ} (h : ∀ U, N.IsBase U → zCard (U∩X)=k) :
    RankSplit (zRank N) N.E X (N.E\X) := by
  have Q (U : Set E) (hU : N.IsBase U) : zCard (U∩(N.E\X))=zRank N N.E-k := by
    have H := h U hU
    have Ru := zRank_eq_zCard_of_basis hU.isBasis_ground
    have UE : (U∩X)∪(U∩(N.E\X))=U := by
      rw [←inter_union_distrib_left,union_comm X (N.E\X),sdiff_union_of_subset hX,
        inter_eq_left.mpr hU.subset_ground]
    have hdis : Disjoint (U∩X) (U∩(N.E\X)) := (disjoint_sdiff_right : Disjoint X (N.E\X)).mono inter_subset_right inter_subset_right
    have K := zCard_union hdis
    rw [UE] at K
    omega
  have rX := zRank_of_constant_base_inter N hX h
  have rY := zRank_of_constant_base_inter N (sdiff_subset : N.E\X⊆N.E) Q
  refine ⟨hXne,hYne,disjoint_sdiff_right,?_,by omega⟩
  rw [union_comm,sdiff_union_of_subset hX]

theorem markedCellActive_rankSplit (M : Matroid E) (B H : Set E) (cell : Matroid (Option H))
    (hg : cell.E=univ) {F : Set H} (hF : F≠univ)
    (hA : markedCellActive M B H cell F) :
    RankSplit (zRank cell) cell.E (insert none (Option.some '' F))
        (cell.E\insert none (Option.some '' F)) ∧
      zRank cell (insert none (Option.some '' F))=cutOldRank M H F := by
  have K (U : Set (Option H)) (hU : cell.IsBase U) :
      zCard (U∩insert none (Option.some '' F))=cutOldRank M H F := by
    rw [markedBasisScore_eq_card]
    exact hA.2 ⟨U,hU⟩
  have HS : insert none (Option.some '' F)⊆cell.E := by rw [hg]; exact subset_univ _
  have HE : (cell.E\insert none (Option.some '' F)).Nonempty := by
    obtain ⟨e,he⟩ : ∃ e,e∉F := by
      by_contra! h
      exact hF (eq_univ_of_forall h)
    exact ⟨some e,hg ▸ mem_univ _,by simpa using he⟩
  exact ⟨rankSplit_of_constant_base_inter cell HS ⟨none,mem_insert _ _⟩ HE K,
    zRank_of_constant_base_inter cell HS K⟩

#print axioms markedCellActive_rankSplit
end KiwiLean.Speyer.Structure.Penultimate
