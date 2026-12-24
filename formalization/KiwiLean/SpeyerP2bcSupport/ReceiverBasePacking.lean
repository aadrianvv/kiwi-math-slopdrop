module

public import KiwiLean.SpeyerP2aFull

@[expose] public section
namespace KiwiLean.Speyer.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

omit [Finite E] in
theorem zCard_indep_eq_zRank {M : Matroid E} {I : Set E} (hI : M.Indep I) :
    zCard I = zRank M I := by simp [zRank,zCard,hI.eRk_eq_encard]

theorem indep_card_le_rank {M : Matroid E} {I S : Set E}
    (hi : M.Indep I) (hIS : I ⊆ S) : zCard I ≤ zRank M S := by
  rw [zCard_indep_eq_zRank hi]
  exact zRank_mono M hIS

theorem basis_of_indep_card_eq {M : Matroid E} {I S : Set E}
    (hi : M.Indep I) (hIS : I ⊆ S) (hS : S ⊆ M.E) (hc : zCard I = zRank M S) :
    M.IsBasis I S := by
  obtain ⟨B,hB,hIB⟩ := hi.subset_isBasis_of_subset hIS hS
  have H := zRank_eq_zCard_of_basis hB
  have hc' : I.ncard = B.ncard := by
    have Hc : (I.ncard : ℤ) = B.ncard := hc.trans H
    exact_mod_cast Hc
  have hiB := Set.eq_of_subset_of_ncard_le hIB (by omega)
  rwa [hiB]

def TwoPartition (M N : Matroid E) (G : Set E) : Prop :=
  ∃ A B, M.Indep A ∧ N.Indep B ∧ Disjoint A B ∧ A ∪ B = G

omit [Finite E] in
theorem twoPartition_swap {M N : Matroid E} {G : Set E} (h : TwoPartition M N G) :
    TwoPartition N M G := by
  obtain ⟨A,B,hA,hB,hd,hu⟩ := h
  exact ⟨B,A,hB,hA,hd.symm,by rwa [union_comm]⟩

omit [Finite E] in
theorem zCard_ncard (S : Set E) : zCard S = S.ncard := rfl
omit [Finite E] in
theorem zRank_empty (M : Matroid E) : zRank M ∅ = 0 := by simp [zRank]

omit [Finite E] in
theorem extend_twoPartition_singleton {M N : Matroid E} {G : Set E} {e : E}
    (he : e ∈ G) (hM : M.IsNonloop e)
    (h : TwoPartition (M ／ {e}) (N ＼ {e}) (G \ {e})) :
    TwoPartition M N G := by
  obtain ⟨A,B,hA,hB,hd,hu⟩ := h
  have H := hM.contractElem_indep_iff.mp hA
  have hb := (delete_indep_iff.mp hB)
  refine ⟨insert e A,B,H.2,hb.1,?_,?_⟩
  · rw [disjoint_insert_left]
    exact ⟨fun hm => disjoint_left.mp hb.2 hm (mem_singleton e),hd⟩
  · rw [insert_union,hu,insert_sdiff_singleton,insert_eq_of_mem he]

theorem extend_twoPartition_cut {M N : Matroid E} {G S : Set E}
    (hMG : M.E = G) (hNG : N.E = G) (hS : S ⊆ G)
    (tight : zCard S = zRank M S + zRank N S)
    (h1 : TwoPartition (M ↾ S) (N ↾ S) S)
    (h2 : TwoPartition (M ／ S) (N ／ S) (G \ S)) :
    TwoPartition M N G := by
  obtain ⟨A,B,hA,hB,hab,hs⟩ := h1
  obtain ⟨C,D,hC,hD,hcd,hg⟩ := h2
  have hAS := (restrict_indep_iff.mp hA).2
  have hBS := (restrict_indep_iff.mp hB).2
  have hA' := (restrict_indep_iff.mp hA).1
  have hB' := (restrict_indep_iff.mp hB).1
  have hsum := zCard_union hab
  rw [hs,tight] at hsum
  have hleA := indep_card_le_rank hA' hAS
  have hleB := indep_card_le_rank hB' hBS
  have ha := basis_of_indep_card_eq hA' hAS (hMG ▸ hS) (by linarith)
  have hb := basis_of_indep_card_eq hB' hBS (hNG ▸ hS) (by linarith)
  have HC := ha.contract_indep_iff.mp hC
  have HD := hb.contract_indep_iff.mp hD
  refine ⟨C ∪ A,D ∪ B,HC.1,HD.1,?_,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hcd,HC.2.symm.mono_right hBS⟩,
      disjoint_union_right.mpr ⟨HD.2.mono_left hAS,hab⟩⟩
  · rw [union_union_union_comm,hg,hs,sdiff_union_of_subset hS]

omit [Finite E] in
theorem singleton_choice {M N : Matroid E} {e : E} (heM : e ∈ M.E) (heN : e ∈ N.E)
    (h : 1 ≤ zRank M {e} + zRank N {e}) : M.IsNonloop e ∨ N.IsNonloop e := by
  by_contra! h'
  have hM : M.IsLoop e := isLoop_of_not_isNonloop heM h'.1
  have hN : N.IsLoop e := isLoop_of_not_isNonloop heN h'.2
  simp [zRank,hM.eRk_eq,hN.eRk_eq] at h

theorem twoPartition_of_rank_condition (M N : Matroid E) (G : Set E)
    (hM : M.E = G) (hN : N.E = G)
    (h : ∀ S ⊆ G, zCard S ≤ zRank M S + zRank N S) :
    TwoPartition M N G := by
  generalize hm : G.ncard = m
  induction m using Nat.strong_induction_on generalizing M N G with
  | h m ih =>
    by_cases h0 : G = ∅
    · exact ⟨∅,∅,M.empty_indep,N.empty_indep,empty_disjoint _,by simp [h0]⟩
    by_cases hcut : ∃ S : Set E, S.Nonempty ∧ S ⊂ G ∧ zCard S = zRank M S + zRank N S
    · obtain ⟨S,hs,hS,hT⟩ := hcut
      have hsm : S.ncard < m := hm ▸ ncard_lt_ncard hS
      have hgm : (G \ S).ncard < m := by
        obtain ⟨x,hx⟩ := hs
        have hproper : G \ S ⊂ G := ssubset_of_subset_of_ne sdiff_subset (fun e => by
          have HH : x ∈ G \ S := by rw [e]; exact hS.subset hx
          exact HH.2 hx)
        exact hm ▸ ncard_lt_ncard hproper
      have h1 := ih S.ncard hsm (M ↾ S) (N ↾ S) S rfl rfl ?_ rfl
      · have h2 := ih (G \ S).ncard hgm (M ／ S) (N ／ S) (G \ S)
          (by rw [contract_ground,hM]) (by rw [contract_ground,hN]) ?_ rfl
        · exact extend_twoPartition_cut hM hN hS.subset hT h1 h2
        intro X hX
        have hU := h (X ∪ S) (union_subset (hX.trans sdiff_subset) hS.subset)
        have hD : Disjoint X S := disjoint_of_subset_left hX disjoint_sdiff_left
        rw [zCard_union hD] at hU
        have hRM := zRank_contract_add M (X := X) (hM ▸ hS.subset) (by rwa [hM])
        have hRN := zRank_contract_add N (X := X) (hN ▸ hS.subset) (by rwa [hN])
        linarith
      intro X hX
      have HH := h X (hX.trans hS.subset)
      simpa only [zRank,M.restrict_eRk_eq hX,N.restrict_eRk_eq hX] using HH
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h0
    have hgm : (G \ {e}).ncard < m := hm ▸ ncard_sdiff_singleton_lt_of_mem he
    have hs : ∀ S ⊆ G \ {e}, S.Nonempty → zCard S + 1 ≤ zRank M S + zRank N S := by
      intro S hS hne
      have hsg := hS.trans sdiff_subset
      have HH := h S hsg
      have Hneq : S ≠ G := fun hEq => (hS (hEq ▸ he)).2 (mem_singleton e)
      have HS := ssubset_of_subset_of_ne hsg Hneq
      have HT : zCard S ≠ zRank M S + zRank N S := fun heq => hcut ⟨S,hne,HS,heq⟩
      omega
    have hnon := singleton_choice (hM ▸ he) (hN ▸ he) (by
      simpa [zCard] using h {e} (singleton_subset_iff.mpr he))
    rcases hnon with heM|heN
    · apply extend_twoPartition_singleton he heM
      apply ih _ hgm _ _ _ (by rw [contract_ground,hM]) (by rw [delete_ground,hN]) _ rfl
      intro X hX
      by_cases h0 : X = ∅
      · simp [h0,zCard,zRank]
      have HR := zRank_contract_singleton M heM (X := X) (by rwa [hM])
      have HR' := zRank_delete_eq N (X := X) (D := {e}) (by rwa [hN])
      have Hi := zRank_mono M (subset_insert e X)
      have hS := hs X hX (nonempty_iff_ne_empty.mpr h0)
      linarith
    · apply twoPartition_swap
      apply extend_twoPartition_singleton he heN
      apply ih _ hgm _ _ _ (by rw [contract_ground,hN]) (by rw [delete_ground,hM]) _ rfl
      intro X hX
      by_cases h0 : X = ∅
      · simp [h0,zCard,zRank]
      have HR := zRank_contract_singleton N heN (X := X) (by rwa [hN])
      have HR' := zRank_delete_eq M (X := X) (D := {e}) (by rwa [hM])
      have Hi := zRank_mono N (subset_insert e X)
      have hS := hs X hX (nonempty_iff_ne_empty.mpr h0)
      linarith

theorem disjoint_bases_of_packing_condition (M : Matroid E)
    (h : ∀ X ⊆ M.E, 2 * zRank M M.E ≤ zCard (M.E \ X) + 2 * zRank M X) :
    ∃ B C, M.IsBase B ∧ M.IsBase C ∧ Disjoint B C := by
  have H := twoPartition_of_rank_condition M✶ M✶ M.E dual_ground dual_ground (by
    intro S hS
    have H := h (M.E \ S) sdiff_subset
    rw [sdiff_sdiff_cancel_left hS] at H
    have D := zRank_dual_add M hS
    linarith)
  obtain ⟨A,B,hA,hB,_,hcover⟩ := H
  obtain ⟨A',hA',hAA'⟩ := hA.exists_isBase_superset
  obtain ⟨B',hB',hBB'⟩ := hB.exists_isBase_superset
  refine ⟨M.E \ A',M.E \ B',hA'.compl_isBase_of_dual,hB'.compl_isBase_of_dual,?_⟩
  apply disjoint_left.mpr
  intro x hx hy
  have hm : x ∈ A ∪ B := hcover ▸ hx.1
  rcases hm with ha|hb
  · exact hx.2 (hAA' ha)
  · exact hy.2 (hBB' hb)

theorem exists_crowding_witness_of_no_packing (M : Matroid E)
    (h : ¬∃ B C, M.IsBase B ∧ M.IsBase C ∧ Disjoint B C) :
    ∃ X ⊆ M.E, zCard (M.E \ X) + 2 * zRank M X < 2 * zRank M M.E := by
  by_contra! h'
  exact h (disjoint_bases_of_packing_condition M h')

#print axioms exists_crowding_witness_of_no_packing
#print axioms twoPartition_of_rank_condition
#print axioms extend_twoPartition_cut
end KiwiLean.Speyer.Penultimate
