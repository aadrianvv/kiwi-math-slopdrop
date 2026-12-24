import KiwiLean.Wave42_1

universe u

namespace KiwiLean.Wave42_1

open scoped Pointwise

theorem wave42_1_ranked_closure :
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G) [Group.IsSolvable H]
      {s : ℕ}, 1 ≤ s → s ≤ Nat.card H →
      ∃ A B : Set G, Nat.card A = s ∧
        (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (b • A) (b' • A)) ∧
        Nat.card G ≤ 3 * Nat.card (B*A)) ∧
    (∀ c : ℝ, 1/3 < c →
      ∃ (d s : ℕ), 1 ≤ s ∧ s ≤ Nat.card (SharpGroup d) ∧
        ∀ A B : Set (SharpGroup d), Nat.card A = s →
          (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (b • A) (b' • A)) →
          (Nat.card (B*A):ℝ) < c*(Nat.card (SharpGroup d):ℝ)) := by
  constructor
  · intro G _ _ H _ s hs hcard
    exact exact_card_translate_packings H hs hcard
  · exact one_third_is_sharp_for_sets

#print axioms wave42_1_ranked_closure

end KiwiLean.Wave42_1
