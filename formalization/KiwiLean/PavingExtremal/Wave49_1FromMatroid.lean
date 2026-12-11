import KiwiLean.PavingExtremal.Wave49_1Matroid
import Mathlib.Combinatorics.Matroid.Loop

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}

structure PavingInput (M : Matroid E) (r : ℕ) : Prop where
  ground : M.E = Set.univ
  base_size : ∀ B : Finset E, M.IsBase B → B.card=r
  small_indep : ∀ U : Finset E, U.card=r-1 → M.Indep U
  no_coloop : ∀ e : E, ¬ M.IsColoop e

variable {M : Matroid E}

omit [DecidableEq E] in
theorem PavingInput.indep_large_isBase (p : PavingInput M r)
    (I : Finset E) (hI : M.Indep I) (hIr : r≤I.card) : M.IsBase I := by
  obtain ⟨B,hB,hIB⟩ := hI.exists_isBase_superset
  let F := (Set.toFinite B).toFinset
  have hF : (F : Set E)=B := Set.Finite.coe_toFinset _
  change M.IsBase (I : Set E)
  have q : M.IsBase F := hF ▸ hB
  have hsub : I⊆F := Finset.coe_subset.mp (hF ▸ hIB)
  have he := Finset.eq_of_subset_of_card_le hsub ((p.base_size F q) ▸ hIr)
  exact he ▸ q

noncomputable def closeFin (M : Matroid E) (S : Finset E) : Finset E :=
  (Set.toFinite (M.closure S)).toFinset

omit [DecidableEq E] in
@[simp] theorem coe_closeFin (M : Matroid E) (S : Finset E) :
    (closeFin M S : Set E)=M.closure S := Set.Finite.coe_toFinset _

omit [DecidableEq E] in
theorem PavingInput.subset_closeFin (p : PavingInput M r) (S : Finset E) : S⊆closeFin M S := by
  apply Finset.coe_subset.mp
  rw [coe_closeFin]
  exact M.subset_closure _ (by rw [p.ground]; exact Set.subset_univ _)

omit [DecidableEq E] in
theorem PavingInput.small_close_not_spanning (p : PavingInput M r)
    (S : Finset E) (hS : S.card=r-1) (hr : 2≤r) :
    ¬ M.Spanning (closeFin M S) := by
  rw [coe_closeFin,Matroid.spanning_iff_closure_eq (M.closure_subset_ground _),M.closure_closure]
  intro h
  have hspan : M.Spanning S :=
    ⟨h,by rw [p.ground]; exact Set.subset_univ _⟩
  obtain ⟨B,hB,hBS⟩ := hspan.exists_isBase_subset
  let F := (Set.toFinite B).toFinset
  have hF : (F : Set E)=B := Set.Finite.coe_toFinset _
  have hFb : M.IsBase F := hF ▸ hB
  have hc := Finset.card_le_card (Finset.coe_subset.mp (hF ▸ hBS) : F⊆S)
  rw [p.base_size _ hFb,hS] at hc
  omega

theorem PavingInput.close_eq_of_small_subset (p : PavingInput M r)
    (U V : Finset E) (hU : U.card=r-1) (hV : V.card=r-1) (hr : 2≤r)
    (h : U⊆closeFin M V) : closeFin M U=closeFin M V := by
  apply Finset.coe_injective
  simp only [coe_closeFin]
  apply Set.Subset.antisymm
  · have hsub : (U : Set E) ⊆ M.closure V := by
      simpa only [coe_closeFin] using Finset.coe_subset.mpr h
    simpa only [M.closure_closure] using M.closure_subset_closure hsub
  · intro x hx
    by_contra hn
    have hxU : x∉U := by
      intro hx'
      have hw : x∈(closeFin M U : Set E) := p.subset_closeFin U hx'
      exact hn (coe_closeFin M U ▸ hw)
    have hg : x∈M.E := by rw [p.ground]; trivial
    have hi := ((p.small_indep U hU).notMem_closure_iff_of_notMem hxU hg).mp hn
    have hi' : M.Indep (insert x U : Finset E) := by simpa using hi
    have hc : (insert x U).card=r := by rw [Finset.card_insert_of_notMem hxU,hU]; omega
    have hb := p.indep_large_isBase _ hi' (le_of_eq hc.symm)
    apply p.small_close_not_spanning V hV hr
    have hx' : x ∈ (closeFin M V : Set E) := (coe_closeFin M V).symm ▸ hx
    exact hb.spanning_of_superset (Finset.coe_subset.mpr (Finset.insert_subset_iff.mpr ⟨hx',h⟩))
      (by rw [p.ground]; exact Set.subset_univ _)

noncomputable def closureBlocks (M : Matroid E) (r : ℕ) : Finset (Finset E) :=
  ((Finset.univ : Finset E).powersetCard (r-1)).image (closeFin M)

theorem PavingInput.block_small (p : PavingInput M r) (hr : 2≤r)
    (hN : r≤Fintype.card E) {S : Finset E} (hS : S.card=r-1) :
    (closeFin M S).card≤Fintype.card E-2 := by
  let C := closeFin M S
  have hn : ¬ M.Spanning (C : Set E) := p.small_close_not_spanning S hS hr
  let D := (Finset.univ : Finset E) \ C
  have hcard : D.card+C.card=Fintype.card E := by
    simpa [D] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  change C.card≤Fintype.card E-2
  by_contra! hc
  have hd : D.card≤1 := by omega
  have hne : D.Nonempty := by
    by_contra H
    have he : D=∅ := Finset.not_nonempty_iff_eq_empty.mp H
    have hfull : C=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ C) (by
      rw [Finset.card_univ]; rw [he,Finset.card_empty,zero_add] at hcard; omega)
    apply hn
    rw [hfull,Finset.coe_univ,←p.ground]
    exact M.ground_spanning
  obtain ⟨x,hx⟩ := hne
  have he : ({x} : Finset E)=D := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
    (by simpa using hd)
  apply p.no_coloop x
  rw [Matroid.isColoop_iff_sdiff_not_spanning,p.ground]
  have hEq : (Set.univ : Set E) \ {x} = (C : Set E) := by
    ext y
    have hmem : y∈D ↔ y∉C := by simp [D]
    rw [←he,Finset.mem_singleton] at hmem
    simp only [Set.mem_sdiff,Set.mem_univ,Set.mem_singleton_iff,Finset.mem_coe,true_and]
    tauto
  rwa [hEq]

noncomputable def fromMatroid (p : PavingInput M r) (hr : 2≤r) (hN : r≤Fintype.card E) :
    Hyperplanes E r where
  blocks := closureBlocks M r
  size_low := by
    intro F hF
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hF
    rw [←(Finset.mem_powersetCard.mp hU).2]
    exact Finset.card_le_card (p.subset_closeFin U)
  pair_inter := by
    intro F hF G hG hne
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hG
    have hUc := (Finset.mem_powersetCard.mp hU).2
    have hVc := (Finset.mem_powersetCard.mp hV).2
    by_contra! h
    obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq (show r-1≤(closeFin M U∩closeFin M V).card by omega)
    exact hne ((p.close_eq_of_small_subset T U hTc hUc hr (fun _ hx => (Finset.mem_inter.mp (hT hx)).1)).symm.trans
      (p.close_eq_of_small_subset T V hTc hVc hr (fun _ hx => (Finset.mem_inter.mp (hT hx)).2)))
  cover_small := fun U hU =>
    ⟨closeFin M U,Finset.mem_image.mpr ⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hU⟩,rfl⟩,
      p.subset_closeFin U⟩
  coloopless := by
    intro F hF
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hF
    exact p.block_small hr hN (Finset.mem_powersetCard.mp hU).2

theorem mem_fromMatroid_bases (p : PavingInput M r) (hr : 2≤r) (hN : r≤Fintype.card E)
    (B : Finset E) : B∈bases (fromMatroid p hr hN) ↔ M.IsBase B := by
  rw [mem_bases]
  constructor
  · rintro ⟨hBc,h⟩
    obtain ⟨U,hUB,hU⟩ := Finset.exists_subset_card_eq (show r-1≤B.card by omega)
    obtain ⟨x,hxB,hxU⟩ := Finset.exists_mem_notMem_of_card_lt_card (show U.card<B.card by omega)
    have he : insert x U = B :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hxB,hUB⟩) (by
        rw [Finset.card_insert_of_notMem hxU,hU,hBc]; omega)
    have cl : closeFin M U ∈ (fromMatroid p hr hN).blocks :=
      Finset.mem_image.mpr ⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hU⟩,rfl⟩
    have hn : x∉M.closure U := by
      intro hm
      apply h _ cl
      rw [←he]
      exact Finset.insert_subset_iff.mpr ⟨show x∈(closeFin M U : Set E) from (coe_closeFin M U).symm ▸ hm,p.subset_closeFin U⟩
    have hg : x∈M.E := by rw [p.ground]; trivial
    have hi := ((p.small_indep U hU).notMem_closure_iff_of_notMem hxU hg).mp hn
    have hi' : M.Indep (B : Set E) := by simpa [←he] using hi
    exact p.indep_large_isBase B hi' (le_of_eq hBc.symm)
  · intro hB
    refine ⟨p.base_size B hB,?_⟩
    intro C hC hBC
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hC
    apply p.small_close_not_spanning U (Finset.mem_powersetCard.mp hU).2 hr
    exact hB.spanning_of_superset (Finset.coe_subset.mpr hBC) (by rw [p.ground]; exact Set.subset_univ _)

#print axioms mem_fromMatroid_bases
end KiwiLean.Wave49_1
