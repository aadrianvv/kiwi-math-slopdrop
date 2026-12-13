import KiwiLean.P6b.ExactWordDescription

/-! The two end lengths capture the touched slots within a color. -/
namespace KiwiLean.P6b.ExactWordInversion

open Finset
noncomputable section

theorem eq_lower_of_card {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : ∀ ⦃x y⦄, x ≤ y → y ∈ s → x ∈ s)
    (ht : ∀ ⦃x y⦄, x ≤ y → y ∈ t → x ∈ t) (h : s.card = t.card) :
    s = t := by
  by_contra hn
  by_cases hst : s ⊆ t
  · exact hn (eq_of_subset_of_card_le hst h.ge)
  · obtain ⟨x,hx,hxt⟩ := not_subset.mp hst
    have hts : t ⊆ s := by
      intro y hy
      exact hs (le_of_not_ge (fun hxy ↦ hxt (ht hxy hy))) hx
    exact hst ((eq_of_subset_of_card_le hts h.le).symm.subset)

theorem eq_upper_of_card {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : ∀ ⦃x y⦄, y ≤ x → y ∈ s → x ∈ s)
    (ht : ∀ ⦃x y⦄, y ≤ x → y ∈ t → x ∈ t) (h : s.card = t.card) :
    s = t := by
  apply eq_lower_of_card (α := αᵒᵈ) (s := s) (t := t)
  · intro x y he hy
    exact hs he hy
  · intro x y he hy
    exact ht he hy
  · exact h

variable {m : ℕ → ℕ} {n : ℕ}

def leftSlots (w : Slot m ≃ Fin n) (a : ℕ) : Finset (Fin (m a)) :=
  open Classical in univ.filter (fun j ↦ Left w ⟨a,j⟩)

def rightSlots (w : Slot m ≃ Fin n) (a : ℕ) : Finset (Fin (m a)) :=
  open Classical in univ.filter (fun j ↦ Right w ⟨a,j⟩)

def touched (w : Slot m ≃ Fin n) : Set (Slot m) :=
  {x | Left w x ∨ Right w x}

theorem mem_leftSlots (w : Slot m ≃ Fin n) (a : ℕ) (j : Fin (m a)) :
    j ∈ leftSlots w a ↔ Left w ⟨a,j⟩ := by
  classical
  simp [leftSlots]

theorem mem_rightSlots (w : Slot m ≃ Fin n) (a : ℕ) (j : Fin (m a)) :
    j ∈ rightSlots w a ↔ Right w ⟨a,j⟩ := by
  classical
  simp [rightSlots]

theorem touched_of_end_counts (u w : Slot m ≃ Fin n)
    (hu : respects u) (hw : respects w)
    (hl : ∀ a, (leftSlots u a).card = (leftSlots w a).card)
    (hr : ∀ a, (rightSlots u a).card = (rightSlots w a).card) :
    touched u = touched w := by
  have H (f : Slot m ≃ Fin n) (hf : respects f) (a : ℕ) :
      ∀ ⦃i j⦄, i ≤ j → j ∈ leftSlots f a → i ∈ leftSlots f a := by
    intro i j hij hj
    exact (mem_leftSlots ..).mpr (left_prefix f hf hij ((mem_leftSlots ..).mp hj))
  have J (f : Slot m ≃ Fin n) (hf : respects f) (a : ℕ) :
      ∀ ⦃i j⦄, j ≤ i → j ∈ rightSlots f a → i ∈ rightSlots f a := by
    intro i j hij hj
    exact (mem_rightSlots ..).mpr (right_suffix f hf hij ((mem_rightSlots ..).mp hj))
  ext x
  obtain ⟨a,i⟩ := x
  have hl' := eq_lower_of_card (H u hu a) (H w hw a) (hl a)
  have hr' := eq_upper_of_card (J u hu a) (J w hw a) (hr a)
  change Left u ⟨a,i⟩ ∨ Right u ⟨a,i⟩ ↔ Left w ⟨a,i⟩ ∨ Right w ⟨a,i⟩
  rw [← mem_leftSlots,← mem_rightSlots,hl',hr',mem_leftSlots,mem_rightSlots]

#print axioms touched_of_end_counts

end
end KiwiLean.P6b.ExactWordInversion
