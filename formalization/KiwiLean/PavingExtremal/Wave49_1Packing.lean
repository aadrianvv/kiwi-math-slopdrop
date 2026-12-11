import KiwiLean.PavingExtremal.Wave49_1Comparison

namespace KiwiLean.Wave49_1
open scoped BigOperators
variable {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}

def IsPacking (H : Finset E) (r : ℕ) (A : Finset (Finset E)) : Prop :=
  (∀ U∈A, U⊆H ∧ U.card=r-2) ∧
    ∀ U∈A, ∀ V∈A, U≠V → (U∩V).card+2≤r-2

def outside (H : Finset E) : Finset E := Finset.univ \ H

theorem card_outside (H : Finset E) : (outside H).card=Fintype.card E-H.card := by
  rw [outside,Finset.card_sdiff_of_subset (Finset.subset_univ H),Finset.card_univ]

theorem inter_outside_card (H F : Finset E) :
    (F∩H).card+(F∩outside H).card=F.card := by
  have h : F \ (F∩H)=F∩outside H := by ext x; simp [outside]
  exact (Nat.add_comm _ _).trans (h ▸ Finset.card_sdiff_add_card_eq_card
    (show F∩H ⊆ F from Finset.inter_subset_left))

theorem large_block_parts (P : Hyperplanes E r) (hr : 2≤r) {H F : Finset E}
    (hH : H∈P.blocks) (hF : F∈P.blocks) (hne : F≠H) (hO : (outside H).card=2)
    (hFsize : r≤F.card) :
    (F∩H).card=r-2 ∧ outside H ⊆ F ∧ F.card=r := by
  have h := P.pair_inter F hF H hH hne
  have hp := inter_outside_card H F
  have hle : (F∩outside H).card≤(outside H).card :=
    Finset.card_le_card Finset.inter_subset_right
  have he : F∩outside H=outside H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact ⟨by omega,he ▸ Finset.inter_subset_left,by omega⟩

theorem block_eq_join (H F : Finset E) (h : outside H⊆F) :
    (F∩H) ∪ outside H = F := by
  ext x
  have hx : x∈outside H ↔ x∉H := by simp [outside]
  have hy := @h x
  simp only [Finset.mem_union,Finset.mem_inter,hx] at *
  tauto

def largeOthers (P : Hyperplanes E r) (H : Finset E) : Finset (Finset E) :=
  (P.blocks.erase H).filter (fun F => r≤F.card)

def extractedPacking (P : Hyperplanes E r) (H : Finset E) : Finset (Finset E) :=
  (largeOthers P H).image (fun F => F∩H)

theorem extractedPacking_spec (P : Hyperplanes E r) (hr : 2≤r) {H : Finset E}
    (hH : H∈P.blocks) (hO : (outside H).card=2) :
    IsPacking H r (extractedPacking P H) ∧
      (extractedPacking P H).card=(largeOthers P H).card := by
  have props (F : Finset E) (hF : F∈largeOthers P H) :
      F∈P.blocks ∧ F≠H ∧ (F∩H).card=r-2 ∧ outside H⊆F ∧ F.card=r := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hF
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h₁
    exact ⟨hm,hn,large_block_parts P hr hH hm hn hO h₂⟩
  constructor
  · constructor
    · intro U hU
      obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hU
      exact ⟨Finset.inter_subset_right,(props F hF).2.2.1⟩
    · intro U hU V hV hne
      obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hV
      have hd : F≠G := fun h => hne (h ▸ rfl)
      have hi := P.pair_inter F (props F hF).1 G (props G hG).1 hd
      have j : (F∩G)∩H=(F∩H)∩(G∩H) := by ext x; simp
      have j' : (F∩G)∩outside H=outside H :=
        Finset.inter_eq_right.mpr (fun x hx =>
          Finset.mem_inter.mpr ⟨(props F hF).2.2.2.1 hx,(props G hG).2.2.2.1 hx⟩)
      have hp := inter_outside_card H (F∩G)
      rw [j,j',hO] at hp
      omega
  · apply Finset.card_image_of_injOn
    intro F hF G hG h
    exact (block_eq_join H F (props F hF).2.2.2.1).symm.trans
      ((congrArg (· ∪ outside H) h).trans (block_eq_join H G (props G hG).2.2.2.1))

theorem bases_packing_count (P : Hyperplanes E r) (hr : 2≤r) {H : Finset E}
    (hH : H∈P.blocks) (hO : (outside H).card=2) :
    (bases P).card+(extractedPacking P H).card =
      2*H.card.choose (r-1)+H.card.choose (r-2) := by
  have aux (F : Finset E) (hF : F∈P.blocks.erase H) :
      F.card.choose r = if r≤F.card then 1 else 0 := by
    by_cases ht : r≤F.card
    · have hn := Finset.mem_erase.mp hF
      have he := (large_block_parts P hr hH hn.2 hn.1 hO ht).2.2
      simp [he]
    · simp [ht,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht)]
  have a := bases_card_plus_nonbases P hr
  have hsplit := Finset.sum_erase_add _ (fun F => F.card.choose r) hH
  have hEq : (∑ F ∈ P.blocks.erase H, F.card.choose r) = (largeOthers P H).card := by
    rw [show (∑ F ∈ P.blocks.erase H, F.card.choose r)=
        ∑ F ∈ P.blocks.erase H, (if r≤F.card then 1 else 0) from Finset.sum_congr rfl aux]
    simp [largeOthers]
  rw [hEq,←(extractedPacking_spec P hr hH hO).2] at hsplit
  have hN : Fintype.card E=H.card+2 := by
    have hc : (outside H).card+H.card=Fintype.card E := by
      simpa [outside] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    omega
  let k := r-2
  have hk : k+1=r-1 := by dsimp [k]; omega
  have hk' : k+1+1=r := by dsimp [k]; omega
  have expn : (H.card+2).choose r =
      H.card.choose r+2*H.card.choose (r-1)+H.card.choose (r-2) := by
    rw [←hk,←hk']
    change (H.card+1+1).choose (k+1+1) = _
    rw [show k+1+1-2=k by omega]
    rw [Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ']
    omega
  rw [hN,expn,←hsplit] at a
  omega

#print axioms extractedPacking_spec
#print axioms bases_packing_count
end KiwiLean.Wave49_1
