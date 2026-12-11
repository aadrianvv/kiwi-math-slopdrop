module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRankCuts

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
variable {E : Type*} [Finite E]

theorem zRank_le_zCard (M : Matroid E) (X : Set E) :
    zRank M X ≤ zCard X := by
  have H := ENat.toNat_le_toNat (M.eRk_le_encard X) (finite_encard X)
  unfold zRank zCard
  omega

theorem zRank_isBasis_iff {M : Matroid E} {I X : Set E} (hX : X ⊆ M.E) :
    M.IsBasis I X ↔ I ⊆ X ∧ zRank M I = zCard I ∧ zCard I = zRank M X := by
  constructor
  · intro h
    exact ⟨h.subset,zRank_eq_zCard_of_basis h.indep.isBasis_self,(zRank_eq_zCard_of_basis h).symm⟩
  · rintro ⟨hsub,hind,hsz⟩
    have H := independent_of_zRank_eq_zCard hind
    have hNat : I.encard.toNat = (M.eRk X).toNat := by
      unfold zRank zCard at hsz
      omega
    apply (Matroid.isBasis_iff_indep_encard_eq_of_finite (Set.finite_univ.subset (Set.subset_univ I)) hX).mpr
    exact ⟨hsub,H,(ENat.natCast_toNat (finite_encard _)).symm.trans
      ((congrArg (fun m : ℕ => (m:ℕ∞)) hNat).trans (ENat.natCast_toNat (finite_eRk _ _)))⟩

theorem zRank_special_base_iff {M : Matroid E} {I : Set E} :
    M.IsBase I ↔ I ⊆ M.E ∧ zRank M I = zCard I ∧ zCard I = zRank M M.E := by
  rw [← isBasis_ground_iff,zRank_isBasis_iff Subset.rfl]

theorem zCard_insert {X : Set E} {e : E} (h : e ∉ X) :
    zCard (insert e X) = zCard X + 1 := by
  rw [← union_singleton, zCard_union (disjoint_singleton_right.mpr h)]
  simp [zCard]

theorem zRank_contract_split_side {M : Matroid E} {e : E} {A B : Set E}
     (h : RankSplit (zRank M) (M.E \ {e}) A B)
    {X : Set E} (hX : X ⊆ A) :
    zRank (M ／ B) X = zRank M X := by
  rcases h with ⟨_,_,hd,hu,hr⟩
  have hB : B ⊆ M.E := subset_union_right.trans (hu ▸ sdiff_subset)
  have hA : A ⊆ M.E := subset_union_left.trans (hu ▸ sdiff_subset)
  have HX : X ⊆ M.E \ B := subset_sdiff.mpr ⟨hX.trans hA,hd.mono_left hX⟩
  have H := zRank_contract_add M hB HX
  have h0 : zRank M ∅ = 0 := by simp [zRank]
  have Hadd := rank_split_additive h0 (zRank_submod M) hd
    (by rwa [hu]) hX (Subset.rfl : B ⊆ B)
  omega

omit [Finite E] in
theorem contract_split_side_ground {M : Matroid E} {e : E} {A B : Set E}
    (he : e ∈ M.E) (h : RankSplit (zRank M) (M.E \ {e}) A B) :
    (M ／ B).E = insert e A := by
  rcases h with ⟨_,_,hd,hu,_⟩
  rw [contract_ground]
  ext x
  have hh : x ∈ A ∨ x ∈ B ↔ x ∈ M.E ∧ x ≠ e := by
    change x ∈ A ∪ B ↔ _
    rw [hu]
    rfl
  have hDis : x ∈ A → x ∉ B := fun hA hB => disjoint_left.mp hd hA hB
  have heE : x=e → x∈M.E := fun h => h.symm ▸ he
  simp only [mem_sdiff,mem_insert_iff]
  tauto

theorem zRank_contract_split_side_top {M : Matroid E} {e : E} {A B : Set E}
     (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e})) :
    zRank (M ／ B) (M ／ B).E = zRank M A := by
  have hB : B ⊆ M.E := subset_union_right.trans (h.2.2.2.1 ▸ sdiff_subset)
  have H := zRank_contract_add M hB (X := (M ／ B).E) (by exact Subset.rfl)
  have Hset : (M ／ B).E ∪ B = M.E := by
    rw [contract_ground]
    exact sdiff_union_of_subset hB
  rw [Hset] at H
  have hr := h.2.2.2.2
  omega

theorem split_side_basis_avoiding {M : Matroid E} {e : E} {A B : Set E}
    (he : e ∈ M.E) (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e}))
    {I : Set E} (hI : I ⊆ A) :
    (M ／ B).IsBase I ↔ M.IsBasis I A := by
  have hA : A ⊆ M.E := subset_union_left.trans (h.2.2.2.1 ▸ sdiff_subset)
  have hg := contract_split_side_ground he h
  have hb : I ⊆ (M ／ B).E := hI.trans (hg ▸ subset_insert e A)
  rw [zRank_special_base_iff,zRank_isBasis_iff hA,zRank_contract_split_side h hI,
    zRank_contract_split_side_top h htop]
  rw [and_iff_right hb,and_iff_right hI]

#print axioms split_side_basis_avoiding

theorem split_basis_with_pivot_iff {M : Matroid E} {e : E} {A B I J : Set E}
    (he : e ∈ M.E) (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e}))
    (hI : I ⊆ A) (hJ : M.IsBasis J B) :
    M.IsBase (insert e I ∪ J) ↔ (M ／ B).IsBase (insert e I) := by
  rcases h with ⟨hA,hB,hd,hu,hr⟩
  have hAG : A ⊆ M.E \ {e} := (hu ▸ subset_union_left)
  have hBG : B ⊆ M.E \ {e} := (hu ▸ subset_union_right)
  have hAM : A ⊆ M.E := hAG.trans sdiff_subset
  have hBM : B ⊆ M.E := hBG.trans sdiff_subset
  have heA : e ∉ A := fun ha => (hAG ha).2 rfl
  have heB : e ∉ B := fun hb => (hBG hb).2 rfl
  have hIB : Disjoint (insert e I) B :=
    disjoint_insert_left.mpr ⟨heB,hd.mono_left hI⟩
  have hIB' : insert e I ⊆ M.E \ B :=
    subset_sdiff.mpr ⟨insert_subset he (hI.trans hAM),hIB⟩
  have hUB : insert e I ⊆ (M ／ B).E := hIB'
  have hUY : insert e I ∪ J ⊆ M.E := union_subset (insert_subset he (hI.trans hAM)) hJ.indep.subset_ground
  have hcl : zRank M (insert e I ∪ J) = zRank M (insert e I ∪ B) := by
    unfold zRank
    rw [union_comm _ J,hJ.eRk_eq_eRk_union,union_comm B]
  have hC := zRank_contract_add M hBM hIB'
  have hCard := zCard_union (hIB.mono_right hJ.subset)
  have hJ' := (zRank_eq_zCard_of_basis hJ).symm
  have hR := zRank_contract_split_side_top (e:=e) ⟨hA,hB,hd,hu,hr⟩ htop
  simp only [zRank_special_base_iff,hUB,hUY,true_and]
  omega

theorem split_basis_avoiding_iff {M : Matroid E} {e : E} {A B I J : Set E}
    (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e})) (hI : I ⊆ A) (hJ : J ⊆ B) :
    M.IsBase (I ∪ J) ↔ M.IsBasis I A ∧ M.IsBasis J B := by
  rcases h with ⟨_,_,hd,hu,hr⟩
  have hAG : A ⊆ M.E := subset_union_left.trans (hu ▸ sdiff_subset)
  have hBG : B ⊆ M.E := subset_union_right.trans (hu ▸ sdiff_subset)
  have hIJ : I ∪ J ⊆ M.E := union_subset (hI.trans hAG) (hJ.trans hBG)
  have h0 : zRank M ∅ = 0 := by simp [zRank]
  have hadd := rank_split_additive h0 (zRank_submod M) hd (by rwa [hu]) hI hJ
  have hcard := zCard_union (hd.mono hI hJ)
  have hi := zRank_le_zCard M I
  have hj := zRank_le_zCard M J
  have hm := zRank_mono M hI
  have hn := zRank_mono M hJ
  simp only [zRank_special_base_iff, zRank_isBasis_iff hAG,zRank_isBasis_iff hBG,
    hI,hJ,hIJ,true_and]
  omega

theorem split_base_pivot_full_side {M : Matroid E} {e : E} {A B X : Set E}
    (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e})) (hX : M.IsBase X) (heX : e ∈ X) :
    M.IsBasis (X ∩ A) A ∨ M.IsBasis (X ∩ B) B := by
  rcases h with ⟨_,_,hd,hu,hr⟩
  have hAG : A ⊆ M.E := subset_union_left.trans (hu ▸ sdiff_subset)
  have hBG : B ⊆ M.E := subset_union_right.trans (hu ▸ sdiff_subset)
  have hE : X = insert e ((X ∩ A) ∪ (X ∩ B)) := by
    rw [← inter_union_distrib_left,hu]
    ext x
    have hh := fun h => hX.subset_ground (show x ∈ X from h)
    simp only [mem_insert_iff,mem_inter_iff,mem_sdiff,mem_singleton_iff]
    have hx : x=e → x∈X := fun h => h.symm ▸ heX
    tauto
  have hN : e ∉ (X ∩ A) ∪ (X ∩ B) := by
    rw [← inter_union_distrib_left,hu]
    simp
  have hCard := zCard_insert hN
  rw [← hE,zCard_union (hd.mono inter_subset_right inter_subset_right)] at hCard
  have hBase := (zRank_special_base_iff.mp hX).2.2
  have hIndA := zRank_eq_zCard_of_basis (hX.indep.subset (show X ∩ A ⊆ X from inter_subset_left)).isBasis_self
  have hIndB := zRank_eq_zCard_of_basis (hX.indep.subset (show X ∩ B ⊆ X from inter_subset_left)).isBasis_self
  have hm := zRank_mono M (inter_subset_right : X ∩ A ⊆ A)
  have hn := zRank_mono M (inter_subset_right : X ∩ B ⊆ B)
  simp only [zRank_isBasis_iff hAG,zRank_isBasis_iff hBG,inter_subset_right,hIndA,hIndB,true_and]
  omega

#print axioms split_basis_with_pivot_iff
#print axioms split_basis_avoiding_iff
#print axioms split_base_pivot_full_side

omit [Finite E] in
theorem rankSplit_swap {r : Set E → ℤ} {G A B : Set E} (h : RankSplit r G A B) :
    RankSplit r G B A :=
  ⟨h.2.1,h.1,h.2.2.1.symm, by rw [union_comm]; exact h.2.2.2.1,
    by rw [add_comm]; exact h.2.2.2.2⟩

theorem series_split_bases {M : Matroid E} {e : E} {A B X : Set E}
    (he : e ∈ M.E) (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e})) :
    M.IsBase X ↔
      ∃ I ⊆ A, ∃ J ⊆ B,
        ((M ／ B).IsBase I ∧ (M ／ A).IsBase J ∧ X = I ∪ J) ∨
        ((M ／ B).IsBase (insert e I) ∧ (M ／ A).IsBase J ∧ X = insert e I ∪ J) ∨
        ((M ／ B).IsBase I ∧ (M ／ A).IsBase (insert e J) ∧ X = I ∪ insert e J) := by
  have ha : A ⊆ M.E \ {e} := h.2.2.2.1 ▸ subset_union_left
  have hb : B ⊆ M.E \ {e} := h.2.2.2.1 ▸ subset_union_right
  have hswap := rankSplit_swap h
  constructor
  · intro hX
    let I := X ∩ A
    let J := X ∩ B
    have hI : I ⊆ A := inter_subset_right
    have hJ : J ⊆ B := inter_subset_right
    have un : I ∪ J = X ∩ (M.E \ {e}) := by dsimp [I,J]; rw [← inter_union_distrib_left,h.2.2.2.1]
    refine ⟨I,hI,J,hJ,?_⟩
    by_cases hxe : e ∈ X
    · have hset : insert e (I ∪ J) = X := by
        rw [un]
        ext x
        have hmem : x ∈ X → x ∈ M.E := fun h => hX.subset_ground h
        have hx : x=e → x∈X := fun h => h.symm ▸ hxe
        simp only [mem_insert_iff,mem_inter_iff,mem_sdiff,mem_singleton_iff]
        tauto
      rcases split_base_pivot_full_side h htop hX hxe with hAi | hBj
      · have hbV := (split_basis_with_pivot_iff he hswap htop hJ hAi).mp
          (by rwa [insert_union,union_comm J I,hset])
        exact Or.inr (Or.inr ⟨(split_side_basis_avoiding he h htop hI).mpr hAi,hbV,
          by rw [union_insert,hset]⟩)
      · have hbU := (split_basis_with_pivot_iff he h htop hI hBj).mp
          (by rwa [insert_union,hset])
        exact Or.inr (Or.inl ⟨hbU,(split_side_basis_avoiding he hswap htop hJ).mpr hBj,
          by rw [insert_union,hset]⟩)
    · have hset : I ∪ J = X := by
        rw [un,inter_eq_left.mpr]
        exact subset_sdiff.mpr ⟨hX.subset_ground,disjoint_singleton_right.mpr hxe⟩
      obtain ⟨hAi,hBj⟩ := (split_basis_avoiding_iff h htop hI hJ).mp (hset.symm ▸ hX)
      exact Or.inl ⟨(split_side_basis_avoiding he h htop hI).mpr hAi,
        (split_side_basis_avoiding he hswap htop hJ).mpr hBj,hset.symm⟩
  · rintro ⟨I,hI,J,hJ,hcase⟩
    rcases hcase with ⟨hIU,hJV,rfl⟩ | ⟨hU,hV,rfl⟩ | ⟨hU,hV,rfl⟩
    · exact (split_basis_avoiding_iff h htop hI hJ).mpr
        ⟨(split_side_basis_avoiding he h htop hI).mp hIU,
          (split_side_basis_avoiding he hswap htop hJ).mp hJV⟩
    · exact (split_basis_with_pivot_iff he h htop hI
        ((split_side_basis_avoiding he hswap htop hJ).mp hV)).mpr hU
    · rw [union_comm]
      exact (split_basis_with_pivot_iff he hswap htop hJ
        ((split_side_basis_avoiding he h htop hI).mp hU)).mpr hV

#print axioms series_split_bases

theorem split_side_pivot_neither {M : Matroid E} {e : E} {A B : Set E}
    (he : e ∈ M.E) (hc : RankIsConnected M)
    (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e})) :
    (M ／ B).IsNonloop e ∧ ¬(M ／ B).IsColoop e := by
  let G := M.E \ {e}
  have hh : insert e G = M.E := by ext x; simp [G]; grind
  have hc' : RankConnected (zRank M) (insert e G) := by rwa [hh]
  have htop' : zRank M (insert e G) = zRank M G := hh.symm ▸ htop
  have he' : e ∉ G := by simp [G]
  have hu : A ∪ B = G := h.2.2.2.1
  have hB : B ⊆ G := hu ▸ subset_union_right
  have hb : B ⊆ M.E := hB.trans sdiff_subset
  have heB : e ∉ B := fun h => he' (hB h)
  have heMB : ({e} : Set E) ⊆ M.E \ B := by exact singleton_subset_iff.mpr ⟨he,heB⟩
  have hInc := zRank_contract_add M hb heMB
  rw [singleton_union] at hInc
  have hne := (rank_disconnect_delete hc' he' htop' h).2
  have hlo := zRank_mono M (subset_insert e B)
  have hhi := zRank_insert_le M e B
  have hr : zRank (M ／ B) {e} = 1 := by omega
  have hn : ((M ／ B).eRk {e}).toNat = 1 := by unfold zRank at hr; omega
  have hn' := ENat.natCast_toNat (finite_eRk (M ／ B) {e})
  rw [hn] at hn'
  refine ⟨eRk_singleton_eq_one_iff.mp hn'.symm,?_⟩
  intro hCol
  have ha : A ⊆ G := hu ▸ subset_union_left
  obtain ⟨I,hI⟩ := M.exists_isBasis A (ha.trans sdiff_subset)
  have hIU := (split_side_basis_avoiding he h htop hI.subset).mpr hI
  exact he' (ha (hI.subset (isColoop_iff_forall_mem_isBase.mp hCol hIU)))

theorem two_sum_split_bases {M : Matroid E} {e : E} {A B X : Set E}
    (he : M.IsNonloop e) (h : RankSplit (zRank M) (M.E \ {e}) A B)
    (htop : zRank M M.E = zRank M (M.E \ {e})) :
    (M ／ {e}).IsBase X ↔
      ∃ I ⊆ A, ∃ J ⊆ B, X = I ∪ J ∧
        (((M ／ B).IsBase (insert e I) ∧ (M ／ A).IsBase J) ∨
         ((M ／ B).IsBase I ∧ (M ／ A).IsBase (insert e J))) := by
  have ha : A ⊆ M.E \ {e} := h.2.2.2.1 ▸ subset_union_left
  have hb : B ⊆ M.E \ {e} := h.2.2.2.1 ▸ subset_union_right
  rw [he.indep.contract_isBase_iff]
  constructor
  · intro ⟨hX,hd⟩
    obtain ⟨I,hI,J,hJ,hcase⟩ := (series_split_bases he.mem_ground h htop).mp hX
    have hex : e ∉ I ∪ J := fun H => (H.elim
      (fun hi => (ha (hI hi)).2 rfl) (fun hj => (hb (hJ hj)).2 rfl))
    have hneX : e ∉ X := disjoint_singleton_right.mp hd
    rcases hcase with ⟨_,_,hEq⟩ | ⟨hIU,hJV,hEq⟩ | ⟨hIU,hJV,hEq⟩
    · exact False.elim (hex (hEq ▸ mem_union_right X (mem_singleton e)))
    · have hEq' : insert e X = insert e (I ∪ J) := by
        simpa only [union_singleton,insert_union] using hEq
      exact ⟨I,hI,J,hJ, by ext x; have := Set.ext_iff.mp hEq' x; simp only [mem_insert_iff] at this;
                            by_cases h : x=e <;> simp_all,
        .inl ⟨hIU,hJV⟩⟩
    · have hEq' : insert e X = insert e (I ∪ J) := by
        simpa only [union_singleton,union_insert] using hEq
      exact ⟨I,hI,J,hJ, by ext x; have := Set.ext_iff.mp hEq' x; simp only [mem_insert_iff] at this;
                            by_cases h : x=e <;> simp_all,
        .inr ⟨hIU,hJV⟩⟩
  · rintro ⟨I,hI,J,hJ,rfl,hcase⟩
    have hex : e ∉ I ∪ J := fun H => H.elim
      (fun hi => (ha (hI hi)).2 rfl) (fun hj => (hb (hJ hj)).2 rfl)
    refine ⟨(series_split_bases he.mem_ground h htop).mpr ?_,disjoint_singleton_right.mpr hex⟩
    rcases hcase with ⟨hIU,hJV⟩ | ⟨hIU,hJV⟩
    · exact ⟨I,hI,J,hJ,.inr (.inl ⟨hIU,hJV,by rw [union_singleton,insert_union]⟩)⟩
    · exact ⟨I,hI,J,hJ,.inr (.inr ⟨hIU,hJV,by rw [union_singleton,union_insert]⟩)⟩

#print axioms split_side_pivot_neither
#print axioms two_sum_split_bases
end KiwiLean.Speyer.Structure
