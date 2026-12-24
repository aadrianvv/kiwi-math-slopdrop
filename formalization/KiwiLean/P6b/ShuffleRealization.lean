import KiwiLean.P6b.ShuffleMidpointLimit

/-! Every good shuffle mask gives an interleaving respecting all sparse
comparisons between the chains, not merely a fixed collection of them. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

open Classical in
theorem sorted_prefix_card (S : Finset ℕ) {j : ℕ} (hj : S.card = j) (mid : ℕ) :
    (univ.filter (fun a : Fin j ↦ S.orderEmbOfFin hj a < mid)).card =
      ((range mid) ∩ S).card := by
  classical
  let e := (S.orderEmbOfFin hj).toEmbedding
  have H : ((univ.filter (fun a : Fin j ↦ S.orderEmbOfFin hj a < mid)).map e) =
      (range mid) ∩ S := by
    ext x; constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      refine mem_inter.mpr ⟨mem_range.mpr (mem_filter.mp ha).2,?_⟩
      exact S.orderEmbOfFin_mem hj a
    · intro hx
      obtain ⟨hl,hm⟩ := mem_inter.mp hx
      obtain ⟨a,he⟩ := (S.range_orderEmbOfFin hj).symm ▸ (show x ∈ (S : Set ℕ) from hm)
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,he ▸ mem_range.mp hl⟩,he⟩
  rw [← H,card_map]

open Classical in
theorem sorted_suffix_card (S : Finset ℕ) {j : ℕ} (hj : S.card = j) (mid : ℕ) :
    (univ.filter (fun a : Fin j ↦ mid ≤ S.orderEmbOfFin hj a)).card =
      (S \ range mid).card := by
  classical
  let e := (S.orderEmbOfFin hj).toEmbedding
  have H : ((univ.filter (fun a : Fin j ↦ mid ≤ S.orderEmbOfFin hj a)).map e) =
      S \ range mid := by
    ext x; constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨S.orderEmbOfFin_mem hj a,fun hb ↦
        (not_lt_of_ge (mem_filter.mp ha).2) (mem_range.mp hb)⟩
    · intro hx
      obtain ⟨hm,hl⟩ := mem_sdiff.mp hx
      obtain ⟨a,he⟩ := (S.range_orderEmbOfFin hj).symm ▸ (show x ∈ (S : Set ℕ) from hm)
      have hh : mid ≤ S.orderEmbOfFin hj a := he ▸ le_of_not_gt (fun h ↦ hl (mem_range.mpr h))
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hh⟩,he⟩
  rw [← H,card_map]

open Classical in
theorem ordered_mask_legal {m j mid D : ℕ} {S : Finset ℕ}
    (hS : S ∈ (range (m+j)).powersetCard j) (hmid : mid ≤ m+j)
    (R : Fin m → Fin j → Prop) (Q : Fin j → Fin m → Prop)
    (hmR : ∀ {a a' b b'}, a' ≤ a → b ≤ b' → R a b → R a' b')
    (hmQ : ∀ {a a' b b'}, a' ≤ a → b ≤ b' → Q a b → Q a' b')
    (hR1 : ∀ b, (univ.filter (fun a ↦ R a b)).card ≤ D)
    (hR2 : ∀ a, (univ.filter (fun b ↦ R a b)).card ≤ D)
    (hQ1 : ∀ b, (univ.filter (fun a ↦ Q a b)).card ≤ D)
    (hQ2 : ∀ a, (univ.filter (fun b ↦ Q a b)).card ≤ D)
    (h₁ : D < ((range mid) ∩ S).card)
    (h₂ : D < (S \ range mid).card)
    (h₃ : D < (range mid \ S).card)
    (h₄ : D < (range (m+j) \ (range mid ∪ S)).card) :
    let T := range (m+j) \ S
    ∃ (hT : T.card = m) (hj : S.card = j),
      (∀ a b, R a b → T.orderEmbOfFin hT a < S.orderEmbOfFin hj b) ∧
      (∀ a b, Q a b → S.orderEmbOfFin hj a < T.orderEmbOfFin hT b) := by
  classical
  intro T
  have hs := mem_powersetCard.mp hS
  have hT : T.card = m := by
    unfold T
    rw [card_sdiff_of_subset hs.1,card_range,hs.2,Nat.add_sub_cancel]
  let L := T.orderEmbOfFin hT
  let U := S.orderEmbOfFin hs.2
  have hmid' : range mid ⊆ range (m+j) := fun x hx ↦ mem_range.mpr ((mem_range.mp hx).trans_le hmid)
  have hT₁ : (range mid) ∩ T = range mid \ S := by
    ext v
    simp only [T,mem_inter,mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hmid' h.1,h.2⟩⟩
  have hT₂ : T \ range mid = range (m+j) \ (range mid ∪ S) := by
    ext v
    simp only [T,mem_sdiff,mem_union]
    tauto
  have hl₁ : D < (univ.filter (fun a ↦ L a < mid)).card := by
    rw [sorted_prefix_card, hT₁]
    exact h₃
  have hl₂ : D < (univ.filter (fun a ↦ mid ≤ L a)).card := by
    rw [sorted_suffix_card, hT₂]
    exact h₄
  have hu₁ : D < (univ.filter (fun a ↦ U a < mid)).card := by
    rw [sorted_prefix_card]
    exact h₁
  have hu₂ : D < (univ.filter (fun a ↦ mid ≤ U a)).card := by
    rw [sorted_suffix_card]
    exact h₂
  exact ⟨hT,hs.2,fun _ _ h ↦ midpoint_cross R (fun h₁ h₂ h ↦ hmR h₁ h₂ h)
    hR1 hR2 L.strictMono U.strictMono mid hl₁ hu₂ h,
    fun _ _ h ↦ midpoint_cross Q (fun h₁ h₂ h ↦ hmQ h₁ h₂ h)
    hQ1 hQ2 U.strictMono L.strictMono mid hu₁ hl₂ h⟩

#print axioms ordered_mask_legal
end
end KiwiLean.P6b.TwoPart
