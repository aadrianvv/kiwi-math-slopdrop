import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra

namespace KiwiLean.R011

open Finset

/-- Every term in the proposed extremum is realized by a pair of finite families. -/
theorem attainable (n t m : ℕ) (hm : m ≤ n) :
    ∃ A B : Finset (Finset (Fin n)),
      (∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = t) ∧
        A.card * B.card = 2 ^ m * (n - m).choose t := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := n - m) (by simp)
  have hc : sᶜ.card = m := by rw [Finset.card_compl, hs, Fintype.card_fin]; omega
  let T := s.powersetCard t ×ˢ sᶜ.powerset
  let f : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) := fun p => p.1 ∪ p.2
  have split₁ (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ T) :
      f p ∩ s = p.1 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    have h₁ := (Finset.mem_powersetCard.mp h₁).1
    have h₂ := Finset.mem_powerset.mp h₂
    ext x
    simp only [f, Finset.mem_inter, Finset.mem_union]
    have h := fun hx : x ∈ p.2 => Finset.mem_compl.mp (h₂ hx)
    exact ⟨fun ⟨hu, hx⟩ => hu.elim id fun hz => (h hz hx).elim,
      fun hx => ⟨Or.inl hx, h₁ hx⟩⟩
  have split₂ (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ T) :
      f p ∩ sᶜ = p.2 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    have h₁ := (Finset.mem_powersetCard.mp h₁).1
    have h₂ := Finset.mem_powerset.mp h₂
    ext x
    simp only [f, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hu, hx⟩ => hu.elim (fun hz => (Finset.mem_compl.mp hx (h₁ hz)).elim) id,
      fun hx => ⟨Or.inr hx, h₂ hx⟩⟩
  refine ⟨{s}, T.image f, ?_, ?_⟩
  · intro a ha b hb
    obtain rfl := Finset.mem_singleton.mp ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.inter_comm, split₁ p hp]
    exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
  · have hinj : Set.InjOn f (↑T : Set (Finset (Fin n) × Finset (Fin n))) := by
      intro p hp q hq h
      apply Prod.ext
      · rw [← split₁ p hp, ← split₁ q hq, h]
      · rw [← split₂ p hp, ← split₂ q hq, h]
    rw [Finset.card_singleton, one_mul, Finset.card_image_iff.mpr hinj]
    simp [T, hs, hc, Nat.mul_comm]

#print axioms attainable

end KiwiLean.R011
