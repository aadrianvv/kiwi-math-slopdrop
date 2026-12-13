import Mathlib

/-! A densely joined outside vertex has uniform comparison direction into
a large part with few internal comparisons. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

variable {V : Type} [PartialOrder V] [DecidableEq V]

omit [DecidableEq V] in
theorem same_direction_of_incomparable {a b x : V}
    (hab : ¬ a<b ∧ ¬ b<a) (ha : a<x ∨ x<a) (hb : b<x ∨ x<b) :
    (a<x ↔ b<x) := by
  constructor
  · intro h
    rcases hb with hh|hh
    · exact hh
    · exact False.elim (hab.1 (h.trans hh))
  · intro h
    rcases ha with hh|hh
    · exact hh
    · exact False.elim (hab.2 (h.trans hh))

open Classical in
theorem uniform_external_orientation (A : Finset V) (x : V)
    (hx : ∀ a ∈ A, a<x ∨ x<a) {H : ℕ} (hA : 2*H < A.card)
    (hH : ∀ a ∈ A, (A.filter (fun b ↦ a<b ∨ b<a)).card ≤ H) :
    (∀ a ∈ A, a<x) ∨ (∀ a ∈ A, x<a) := by
  classical
  have huv (a b : V) (ha : a∈A) (hb : b∈A) : a<x ↔ b<x := by
    let B := A.filter (fun v ↦ a<v ∨ v<a)
    let C := A.filter (fun v ↦ b<v ∨ v<b)
    have hBC : (B∪C).card ≤ 2*H := by
      have h₁ : B.card ≤ H := hH a ha
      have h₂ : C.card ≤ H := hH b hb
      exact (card_union_le B C).trans (by omega)
    have hn : ¬A ⊆ B∪C := fun hs ↦ (not_le_of_gt hA) ((card_le_card hs).trans hBC)
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
    have h₁ : ¬ a<v ∧ ¬ v<a :=
      ⟨fun h ↦ hv' (mem_union_left C (mem_filter.mpr ⟨hv,Or.inl h⟩)),
       fun h ↦ hv' (mem_union_left C (mem_filter.mpr ⟨hv,Or.inr h⟩))⟩
    have h₂ : ¬ b<v ∧ ¬ v<b :=
      ⟨fun h ↦ hv' (mem_union_right B (mem_filter.mpr ⟨hv,Or.inl h⟩)),
       fun h ↦ hv' (mem_union_right B (mem_filter.mpr ⟨hv,Or.inr h⟩))⟩
    exact (same_direction_of_incomparable h₁ (hx a ha) (hx v hv)).trans
      (same_direction_of_incomparable h₂ (hx b hb) (hx v hv)).symm
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hA)
  rcases hx a ha with h|h
  · exact Or.inl fun b hb ↦ (huv a b ha hb).mp h
  · exact Or.inr fun b hb ↦ (hx b hb).resolve_left (fun H ↦ lt_asymm ((huv a b ha hb).mpr H) h)

#print axioms uniform_external_orientation
end
end KiwiLean.P6b
