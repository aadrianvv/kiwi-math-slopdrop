import KiwiLean.P6b.ShuffleCondition

/-! The two chain colors have symmetric forcing bounds, even after removing
a bad event expressed in terms of the original mask. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

open Classical in
theorem shuffle_forced_avoiding {A B : Finset V} (hB : B ⊆ A)
    {j : ℕ} (hj : B.card ≤ A.card-j) (hn : j ≤ A.card)
    (bad : Finset (Finset V)) :
    (((A.card-j).choose B.card:ℕ):ℝ)/(A.card.choose B.card:ℝ) -
        (bad.card:ℝ)/(A.card.choose j:ℝ) ≤
      (((A.powersetCard j).filter (fun S ↦ Disjoint B S ∧ S ∉ bad)).card:ℝ) /
        (A.card.choose j:ℝ) := by
  classical
  let Ω := A.powersetCard j
  let F := Ω.filter (fun S ↦ Disjoint B S)
  let G := Ω.filter (fun S ↦ Disjoint B S ∧ S ∉ bad)
  have he : F = (A \ B).powersetCard j := by
    ext S
    constructor
    · intro h
      obtain ⟨hm,hd⟩ := mem_filter.mp h
      obtain ⟨hSA,hc⟩ := mem_powersetCard.mp hm
      exact mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨hSA hx,
        fun hB ↦ disjoint_left.mp hd hB hx⟩,hc⟩
    · intro h
      obtain ⟨hS,hc⟩ := mem_powersetCard.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS.trans sdiff_subset,hc⟩,
        disjoint_left.mpr fun x hx hSx ↦ (mem_sdiff.mp (hS hSx)).2 hx⟩
  have hc : F.card = (A.card-B.card).choose j := by
    rw [he,card_powersetCard,card_sdiff_of_subset hB]
  have hw : (0:ℝ) < A.card.choose j := by exact_mod_cast Nat.choose_pos hn
  have hu : (0:ℝ) < A.card.choose B.card := by
    exact_mod_cast Nat.choose_pos (show B.card ≤ A.card by omega)
  have hP : (F.card:ℝ)/(A.card.choose j:ℝ) =
      ((A.card-j).choose B.card:ℝ)/(A.card.choose B.card:ℝ) := by
    rw [hc,div_eq_div_iff hw.ne' hu.ne']
    have H := Nat.choose_mul (n := A.card) (k := A.card-j) (s := B.card) hj
    rw [Nat.choose_symm hn,show A.card-j-B.card = A.card-B.card-j by omega,
      Nat.choose_symm (show j ≤ A.card-B.card by omega)] at H
    exact_mod_cast (show (A.card-B.card).choose j * A.card.choose B.card =
      (A.card-j).choose B.card*A.card.choose j by rw [mul_comm _ (A.card.choose B.card),← H,mul_comm])
  have hs : F ⊆ G ∪ bad := by
    intro S h
    obtain ⟨hΩ,hf⟩ := mem_filter.mp h
    by_cases hS : S ∈ bad
    · exact mem_union_right _ hS
    · exact mem_union_left _ (mem_filter.mpr ⟨hΩ,hf,hS⟩)
  have hq : (F.card:ℝ) ≤ (G.card:ℝ)+bad.card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le G bad)
  rw [← hP,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hw.le

#print axioms shuffle_forced_avoiding
end
end KiwiLean.P6b.TwoPart
