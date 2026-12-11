import KiwiLean.PavingExtremal.Wave49_1Packing
import KiwiLean.PavingExtremal.Wave49_1MatroidBoth

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}

def completeBlocks (F : Finset (Finset E)) (r : ℕ) : Finset (Finset E) :=
  F ∪ (((Finset.univ : Finset E).powersetCard (r-1)).filter fun U => ∀ G∈F, ¬U⊆G)

def complete (F : Finset (Finset E)) (hr : 2≤r) (hsize : r-1≤Fintype.card E-2)
    (hL : ∀ G∈F,r-1≤G.card) (hH : ∀ G∈F,G.card≤Fintype.card E-2)
    (hI : ∀ G∈F, ∀ J∈F, G≠J → (G∩J).card≤r-2) : Hyperplanes E r where
  blocks := completeBlocks F r
  size_low := by
    intro G hG
    rcases Finset.mem_union.mp hG with h|h
    · exact hL G h
    · exact le_of_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2.symm
  pair_inter := by
    have outsideSmall (U V : Finset E) (hU : U.card=r-1) (hUV : ¬U⊆V) :
        (U∩V).card≤r-2 := by
      have hlt : (U∩V).card<U.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
        intro h
        exact hUV (h ▸ Finset.inter_subset_right)
      omega
    intro G hG J hJ hne
    rcases Finset.mem_union.mp hG with hG|hG
    · rcases Finset.mem_union.mp hJ with hJ|hJ
      · exact hI G hG J hJ hne
      · rw [Finset.inter_comm]
        obtain ⟨h,s⟩ := Finset.mem_filter.mp hJ
        exact outsideSmall J G (Finset.mem_powersetCard.mp h).2 (s G hG)
    · obtain ⟨hG,sG⟩ := Finset.mem_filter.mp hG
      rcases Finset.mem_union.mp hJ with hJ|hJ
      · exact outsideSmall G J (Finset.mem_powersetCard.mp hG).2 (sG J hJ)
      · have hgc := (Finset.mem_powersetCard.mp hG).2
        have hjc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
        exact outsideSmall G J hgc (fun h => hne (Finset.eq_of_subset_of_card_le h (by omega)))
  cover_small := by
    intro U hU
    by_cases h : ∃ G∈F,U⊆G
    · obtain ⟨G,hG,hUG⟩ := h
      exact ⟨G,Finset.mem_union_left _ hG,hUG⟩
    · refine ⟨U,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_,?_⟩),Finset.Subset.rfl⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hU⟩
      · exact fun G hG hUG => h ⟨G,hG,hUG⟩
  coloopless := by
    intro G hG
    rcases Finset.mem_union.mp hG with hm|hm
    · exact hH G hm
    · obtain ⟨h,_⟩ := Finset.mem_filter.mp hm
      have hc := (Finset.mem_powersetCard.mp h).2
      exact hc.symm ▸ hsize


def packedBlocks (H : Finset E) (A : Finset (Finset E)) : Finset (Finset E) :=
  insert H (A.image (· ∪ outside H))

theorem inter_outside_disjoint (S H : Finset E) (h : S⊆H) : Disjoint S (outside H) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact (Finset.mem_sdiff.mp hx').2 (h hx)

theorem packedBlock_parts (H B : Finset E) (hB : B⊆H) :
    (B∪outside H)∩H=B := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).1 with h|h
    · exact h
    · exact ((Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hx).2).elim
  · exact fun hx => Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx,hB hx⟩

theorem packedBlock_card (H B : Finset E) (hB : B⊆H) (hO : (outside H).card=2) :
    (B∪outside H).card=B.card+2 := by
  rw [Finset.card_union_of_disjoint (inter_outside_disjoint B H hB),hO]

theorem packedBlock_ne (H B : Finset E) (hO : (outside H).card=2) : B∪outside H≠H := by
  intro h
  have hs : outside H⊆H := by
    have hsub : outside H⊆B∪outside H := Finset.subset_union_right
    rwa [h] at hsub
  have hd : outside H=∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx => (Finset.mem_sdiff.mp hx).2 (hs hx))
  simp [hd] at hO

def realizePacking (H : Finset E) (A : Finset (Finset E)) (hA : IsPacking H r A)
    (hr : 2≤r) (hh : r≤H.card) (hO : (outside H).card=2) : Hyperplanes E r :=
  complete (packedBlocks H A) hr (by rw [card_outside] at hO; omega)
    (by
      intro F hF
      rcases Finset.mem_insert.mp hF with rfl|hF
      · omega
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hF
        rw [packedBlock_card H B (hA.1 _ hB).1 hO,(hA.1 _ hB).2]
        omega)
    (by
      intro F hF
      have hH : H.card≤Fintype.card E-2 := by
        have hx := Finset.card_le_univ H
        rw [card_outside] at hO
        omega
      rcases Finset.mem_insert.mp hF with rfl|hF
      · exact hH
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hF
        rw [packedBlock_card H B (hA.1 _ hB).1 hO,(hA.1 _ hB).2]
        omega)
    (by
      intro F hF G hG hne
      rcases Finset.mem_insert.mp hF with rfl|hF <;>
        rcases Finset.mem_insert.mp hG with hG|hG
      · exact (hne hG.symm).elim
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hG
        rw [Finset.inter_comm,packedBlock_parts _ B (hA.1 _ hB).1,(hA.1 _ hB).2]
      · subst G
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hF
        rw [packedBlock_parts H B (hA.1 _ hB).1,(hA.1 _ hB).2]
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hF
        obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hG
        have he : (B∪outside H) ∩ (C∪outside H) = (B∩C) ∪ outside H := by
          ext x; simp only [Finset.mem_union,Finset.mem_inter]; tauto
        rw [he,packedBlock_card H (B∩C) ((Finset.inter_subset_left).trans (hA.1 _ hB).1) hO]
        exact hA.2 _ hB _ hC (fun e => hne (e ▸ rfl)))

theorem realize_member (H : Finset E) (A : Finset (Finset E)) (hA : IsPacking H r A)
    (hr : 2≤r) (hh : r≤H.card) (hO : (outside H).card=2) :
    H ∈ (realizePacking H A hA hr hh hO).blocks :=
  Finset.mem_union_left _ (Finset.mem_insert_self _ _)

theorem extract_realize (H : Finset E) (A : Finset (Finset E)) (hA : IsPacking H r A)
    (hr : 2≤r) (hh : r≤H.card) (hO : (outside H).card=2) :
    extractedPacking (realizePacking H A hA hr hh hO) H=A := by
  ext B
  constructor
  · intro hm
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h₁,hle⟩ := Finset.mem_filter.mp hG
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp h₁
    rcases Finset.mem_union.mp hmem with ht|ht
    · rcases Finset.mem_insert.mp ht with eq|ht
      · exact (hne eq).elim
      · obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp ht
        rwa [packedBlock_parts H K (hA.1 _ hK).1]
    · have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
      exact False.elim (by omega)
  · intro hm
    apply Finset.mem_image.mpr
    refine ⟨B∪outside H,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨packedBlock_ne H B hO,?_⟩,?_⟩,
      packedBlock_parts H B (hA.1 _ hm).1⟩
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨B,hm,rfl⟩))
    · rw [packedBlock_card H B (hA.1 _ hm).1 hO,(hA.1 _ hm).2]
      omega

#print axioms extract_realize
end KiwiLean.Wave49_1
