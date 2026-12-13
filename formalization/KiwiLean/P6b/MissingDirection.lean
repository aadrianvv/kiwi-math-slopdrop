import KiwiLean.P6b.OrdinalOrientation

/-! A nearly complete join between antichains has a single comparison
direction. This is the finite localization input for the exact upper count. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

variable {V : Type} [PartialOrder V] [DecidableEq V]

open Classical in
theorem antichain_join_direction (A B : Finset V) (hA : A.Nonempty)
    (hAa : ∀ a ∈ A, ∀ b ∈ A, ¬ a < b)
    (hBa : ∀ a ∈ B, ∀ b ∈ B, ¬ a < b)
    {D : ℕ} (hB : 2*D < B.card)
    (hD : ∀ a ∈ A, (B.filter (fun b ↦ ¬a<b ∧ ¬b<a)).card ≤ D) :
    (∀ a ∈ A, ∀ b ∈ B, (a<b ∨ b<a) → a<b) ∨
      (∀ a ∈ A, ∀ b ∈ B, (a<b ∨ b<a) → b<a) := by
  classical
  have common (a a' : V) (ha : a ∈ A) (ha' : a' ∈ A) :
      ∃ b ∈ B, (a<b ∨ b<a) ∧ (a'<b ∨ b<a') := by
    let P := B.filter (fun b ↦ ¬a<b ∧ ¬b<a)
    let Q := B.filter (fun b ↦ ¬a'<b ∧ ¬b<a')
    have hP : P.card ≤ D := hD a ha
    have hQ : Q.card ≤ D := hD a' ha'
    have hU : (P ∪ Q).card ≤ 2*D := (card_union_le _ _).trans (by omega)
    have hN : ¬B ⊆ P∪Q := fun h ↦ not_le_of_gt hB ((card_le_card h).trans hU)
    obtain ⟨b,hb,hb'⟩ := not_subset.mp hN
    refine ⟨b,hb,?_⟩
    constructor
    · by_contra! h
      exact hb' (mem_union_left Q (mem_filter.mpr ⟨hb,h⟩))
    · by_contra! h
      exact hb' (mem_union_right P (mem_filter.mpr ⟨hb,h⟩))
  obtain ⟨a₀,ha₀⟩ := hA
  obtain ⟨b₀,hb₀,h₀,_⟩ := common a₀ a₀ ha₀ ha₀
  have H (a b : V) (ha : a∈A) (hb : b∈B) (hab : a<b ∨ b<a) : a<b ↔ a₀<b₀ := by
    obtain ⟨v,hv,hav,h₀v⟩ := common a a₀ ha ha₀
    have bv : a<b ↔ a<v := by
      have hh := same_direction_of_incomparable (a := b) (b := v) (x := a)
        ⟨hBa b hb v hv,hBa v hv b hb⟩ hab.symm hav.symm
      constructor
      · intro h
        exact hav.resolve_right (fun k ↦ lt_asymm h (hh.mpr k))
      · intro h
        exact hab.resolve_right (fun k ↦ lt_asymm h (hh.mp k))
    have v₀ : a<v ↔ a₀<v :=
      same_direction_of_incomparable ⟨hAa a ha a₀ ha₀,hAa a₀ ha₀ a ha⟩ hav h₀v
    have b₀v : a₀<v ↔ a₀<b₀ := by
      have hh := same_direction_of_incomparable (a := v) (b := b₀) (x := a₀)
        ⟨hBa v hv b₀ hb₀,hBa b₀ hb₀ v hv⟩ h₀v.symm h₀.symm
      constructor
      · intro h
        exact h₀.resolve_right (fun k ↦ lt_asymm h (hh.mpr k))
      · intro h
        exact h₀v.resolve_right (fun k ↦ lt_asymm h (hh.mp k))
    exact bv.trans (v₀.trans b₀v)
  rcases h₀ with h|h
  · exact Or.inl fun a ha b hb hab ↦ (H a b ha hb hab).mpr h
  · exact Or.inr fun a ha b hb hab ↦ hab.resolve_left
      (fun hh ↦ lt_asymm ((H a b ha hb hab).mp hh) h)

open Classical in
/-- The order through an intermediate layer forces every comparison
between the outer layers, provided each end misses at most D points. -/
theorem outer_layers_complete (B : Finset V) {a c : V} {D : ℕ}
    (hB : 2*D < B.card)
    (h₁ : (B.filter (fun b ↦ ¬a<b)).card ≤ D)
    (h₂ : (B.filter (fun b ↦ ¬b<c)).card ≤ D) :
    a < c := by
  classical
  let P := B.filter (fun b ↦ ¬a<b)
  let Q := B.filter (fun b ↦ ¬b<c)
  have hc : (P ∪ Q).card ≤ 2*D := (card_union_le _ _).trans (by
    change P.card ≤ D at h₁
    change Q.card ≤ D at h₂
    omega)
  have hn : ¬B ⊆ P∪Q := fun h ↦ not_le_of_gt hB ((card_le_card h).trans hc)
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hn
  have h₁' : a<b := by
    by_contra h
    exact hb' (mem_union_left Q (mem_filter.mpr ⟨hb,h⟩))
  have h₂' : b<c := by
    by_contra h
    exact hb' (mem_union_right P (mem_filter.mpr ⟨hb,h⟩))
  exact h₁'.trans h₂'

#print axioms outer_layers_complete
#print axioms antichain_join_direction
end
end KiwiLean.P6b
