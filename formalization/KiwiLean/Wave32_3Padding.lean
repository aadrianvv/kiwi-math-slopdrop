module

public import KiwiLean.Wave32_3Defs
public import Mathlib.Data.Fintype.Card

public section
namespace KiwiLean.Wave32_3

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem resolves_small {L : Finset (Finset α)} (h : Resolves L)
    (hn : 6 ≤ Fintype.card α) {A B : Finset α} (hab : A.card = B.card)
    (ha : A.card ≤ 3) (he : ∀ l ∈ L, (A ∩ l).card = (B ∩ l).card) : A = B := by
  classical
  have hu := card_union_le A B
  have hc : 3 - A.card ≤ ((A ∪ B)ᶜ).card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq hc
  have hdA : Disjoint A C := by
    rw [disjoint_left]
    intro x hx hxc
    exact (mem_compl.mp (hC hxc)) (mem_union_left _ hx)
  have hdB : Disjoint B C := by
    rw [disjoint_left]
    intro x hx hxc
    exact (mem_compl.mp (hC hxc)) (mem_union_right _ hx)
  have eq := h (A ∪ C) (B ∪ C) (by rw [card_union_of_disjoint hdA]; omega)
    (by rw [card_union_of_disjoint hdB]; omega) (by
      intro l hl
      simp only [union_inter_distrib_right]
      rw [card_union_of_disjoint (hdA.mono (inter_subset_left ..) (inter_subset_left ..)),
        card_union_of_disjoint (hdB.mono (inter_subset_left ..) (inter_subset_left ..)), he l hl])
  exact Finset.ext fun x => by
    by_cases hx : x ∈ C
    · simp [disjoint_right.mp hdA hx, disjoint_right.mp hdB hx]
    · simpa [hx] using (show x ∈ A ∪ C ↔ x ∈ B ∪ C by rw [eq])

end KiwiLean.Wave32_3
