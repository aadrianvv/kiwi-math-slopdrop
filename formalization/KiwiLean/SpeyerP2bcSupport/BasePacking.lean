module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesBasis

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

omit [Finite E] in
theorem zCard_ncard (S : Set E) : zCard S = S.ncard := rfl

theorem indep_card_le_rank {M : Matroid E} {I X : Set E} (hI : M.Indep I) (h : I⊆X) :
    zCard I ≤ zRank M X := by
  rw [← zRank_eq_zCard_of_basis hI.isBasis_self]
  exact zRank_mono M h

theorem basis_of_indep_card_eq {M : Matroid E} {I X : Set E} (hI : M.Indep I)
    (hi : I⊆X) (hx : X⊆M.E) (hc : zCard I=zRank M X) : M.IsBasis I X :=
  (zRank_isBasis_iff hx).mpr ⟨hi,zRank_eq_zCard_of_basis hI.isBasis_self,hc⟩

def TwoPartition (M N : Matroid E) (G : Set E) : Prop :=
  ∃ A B, M.Indep A ∧ N.Indep B ∧ Disjoint A B ∧ A∪B=G

def TwoRankCondition (M N : Matroid E) (G : Set E) : Prop :=
  ∀ X ⊆ G, zCard X ≤ zRank M X + zRank N X

omit [Finite E] in
theorem nonloop_singleton_zRank {M : Matroid E} {e : E} (he : M.IsNonloop e) :
    zRank M ({e}:Set E) = 1 := by rw [zRank,he.eRk_eq]; rfl

omit [Finite E] in
theorem disjoint_pair_union_factors {A B C D S G : Set E}
    (h₁ : Disjoint A B) (h₂ : Disjoint C D) (hs : A∪B=S) (hg : C∪D=G\S) (hS : S⊆G) :
    Disjoint (C∪A) (D∪B) ∧ (C∪A)∪(D∪B)=G := by
  have ha : A⊆S := hs ▸ subset_union_left
  have hb : B⊆S := hs ▸ subset_union_right
  have hc : C⊆G\S := hg ▸ subset_union_left
  have hd : D⊆G\S := hg ▸ subset_union_right
  refine ⟨?_,?_⟩
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨h₂,disjoint_left.mpr fun i hi hj=>(hc hi).2 (hb hj)⟩,
      ⟨disjoint_left.mpr fun i hi hj=>(hd hj).2 (ha hi),h₁⟩⟩
  · calc
      _ = (C∪D)∪(A∪B) := by ac_rfl
      _ = G := by rw [hg,hs,sdiff_union_of_subset hS]

theorem twoPartition_tight_step (M N : Matroid E) (G S : Set E) (hM : M.E=G) (hN : N.E=G)
    (hS : S⊆G) (tight : zCard S=zRank M S+zRank N S)
    (hInside : TwoPartition (M ↾ S) (N ↾ S) S)
    (hOutside : TwoPartition (M ／ S) (N ／ S) (G\S)) : TwoPartition M N G := by
  obtain ⟨A,B,hA,hB,hd,hAB⟩ := hInside
  obtain ⟨C,D,hC,hD,hcd,hCD⟩ := hOutside
  have a := restrict_indep_iff.mp hA
  have b := restrict_indep_iff.mp hB
  have size := zCard_union hd
  rw [hAB] at size
  have ha := indep_card_le_rank a.1 a.2
  have hb := indep_card_le_rank b.1 b.2
  have Mbase := basis_of_indep_card_eq a.1 a.2 (hM.symm ▸ hS) (by omega)
  have Nbase := basis_of_indep_card_eq b.1 b.2 (hN.symm ▸ hS) (by omega)
  exact ⟨C∪A,D∪B,(Mbase.contract_indep_iff.mp hC).1,(Nbase.contract_indep_iff.mp hD).1,
    disjoint_pair_union_factors hd hcd hAB hCD hS⟩

theorem twoPartition_of_rank_condition (M N : Matroid E) (G : Set E)
    (hM : M.E=G) (hN : N.E=G) (hR : TwoRankCondition M N G) : TwoPartition M N G := by
  classical
  induction hk : G.ncard using Nat.strong_induction_on generalizing M N G with
  | h k ih =>
    by_cases hG : G.Nonempty
    · by_cases T : ∃ S : Set E, S ⊂ G ∧ S.Nonempty ∧ zCard S=zRank M S+zRank N S
      · obtain ⟨S,hS,hSn,ht⟩ := T
        have hSmall : S.ncard < k := by rw [← hk]; exact ncard_lt_ncard hS (Set.toFinite G)
        have hRest : (G\S).ncard < k := by
          rw [← hk]
          refine ncard_lt_ncard ?_ (Set.toFinite G)
          exact (sdiff_subset : G\S ⊆ G).ssubset_of_ne (by
            intro eq
            obtain ⟨e,he⟩ := hSn
            exact ((eq.symm ▸ hS.le he : e∈G\S).2) he)
        apply twoPartition_tight_step M N G S hM hN hS.le ht
        · apply ih S.ncard hSmall (M ↾ S) (N ↾ S) S rfl rfl ?_ rfl
          intro X hX
          have H := hR X (hX.trans hS.le)
          simpa only [zRank,M.restrict_eRk_eq hX,N.restrict_eRk_eq hX] using H
        · apply ih (G\S).ncard hRest (M ／ S) (N ／ S) (G\S)
            (by rw [contract_ground,hM]) (by rw [contract_ground,hN]) ?_ rfl
          intro X hX
          have hd : Disjoint X S := (subset_sdiff.mp hX).2
          have H := hR (X∪S) (union_subset (hX.trans sdiff_subset) hS.le)
          rw [zCard_union hd] at H
          have m := zRank_contract_add M (hM.symm ▸ hS.le) (hM.symm ▸ hX)
          have n := zRank_contract_add N (hN.symm ▸ hS.le) (hN.symm ▸ hX)
          omega
      · obtain ⟨e,he⟩ := hG
        have hRest : (G\{e}).ncard < k := by
          rw [← hk]
          exact ncard_lt_ncard ((sdiff_subset : G\{e}⊆G).ssubset_of_ne (by
            intro eq; exact (eq.symm ▸ he : e∈G\{e}).2 rfl))
        have slack (X : Set E) (hX : X⊆G\{e}) (hn : X.Nonempty) :
            zCard X + 1 ≤ zRank M X + zRank N X := by
          have H := hR X (hX.trans sdiff_subset)
          have heX : e∉X := fun h=>(hX h).2 rfl
          have hs : X ⊂ G := (hX.trans sdiff_subset).ssubset_of_ne (fun eq=>heX (eq.symm ▸ he))
          exact by
            by_contra! h
            exact T ⟨X,hs,hn,by omega⟩
        have finish (A B : Matroid E) (hA : A.E=G) (hB : B.E=G) (hne : A.IsNonloop e)
            (hc : ∀ X⊆G\{e}, X.Nonempty → zCard X+1≤zRank A X+zRank B X) :
            TwoPartition A B G := by
          have R : TwoRankCondition (A ／ {e}) (B ＼ {e}) (G\{e}) := by
            intro X hX
            by_cases hXn : X.Nonempty
            · have u := hc X hX hXn
              have ha := zRank_contract_add A (singleton_subset_iff.mpr (hA.symm ▸ he)) (hA.symm ▸ hX)
              rw [nonloop_singleton_zRank hne] at ha
              have hb := zRank_delete_eq B (hB.symm ▸ hX)
              have hm := zRank_mono A (subset_union_left : X⊆X∪{e})
              omega
            · rw [not_nonempty_iff_eq_empty.mp hXn]
              simp [zRank,zCard]
          obtain ⟨L,R,hL,hR,hd,hLR⟩ := ih (G\{e}).ncard hRest (A ／ {e}) (B ＼ {e})
            (G\{e}) (by rw [contract_ground,hA]) (by rw [delete_ground,hB]) R rfl
          have neR : e ∉ R := fun hr => (by
            have H := hR.subset_ground hr
            rw [delete_ground] at H
            exact H.2 rfl)
          have ai : A.Indep (insert e L) := by
            rw [← union_singleton]
            exact ((hne.indep.isBasis_self).contract_indep_iff.mp hL).1
          refine ⟨_,_,ai,hR.of_delete,?_ ,?_⟩
          · rw [← union_singleton,disjoint_union_left]
            exact ⟨hd,disjoint_singleton_left.mpr neR⟩
          · rw [insert_union,hLR,insert_sdiff_singleton,insert_eq_of_mem he]
        by_cases hn : M.IsNonloop e
        · exact finish M N hM hN hn slack
        · have eN : e∈N.E := hN.symm ▸ he
          have eM : e∈M.E := hM.symm ▸ he
          have ln : M.IsLoop e := M.isLoop_of_not_isNonloop eM hn
          have ne : N.IsNonloop e := by
            by_contra! hne
            have ln' : N.IsLoop e := N.isLoop_of_not_isNonloop eN hne
            have H := hR {e} (singleton_subset_iff.mpr he)
            simp [zCard,zRank,ln.eRk_eq,ln'.eRk_eq] at H
          obtain ⟨A,B,ha,hb,hd,hu⟩ := finish N M hN hM ne
            (fun X hX hn => by simpa only [add_comm (zRank M X)] using slack X hX hn)
          exact ⟨B,A,hb,ha,hd.symm,(union_comm _ _).trans hu⟩
    · have eq := not_nonempty_iff_eq_empty.mp hG
      exact ⟨∅,∅,M.empty_indep,N.empty_indep,by simp,by simp [eq]⟩

#print axioms twoPartition_of_rank_condition
end KiwiLean.Speyer.Structure.Penultimate
