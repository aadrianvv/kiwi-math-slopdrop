import KiwiLean.R399.LayeredReach

/-! R399 §6: controlling the parent parts touched by an entire fine part.
The only part a closed neighborhood adds for free is the source parent.
Outside that parent attachment agreement makes one representative suffice. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V P Q : Type*} [DecidableEq P] [DecidableEq Q]

theorem stepBound_of_attachment [DecidableEq V] (N : V → Finset V) (fine coarse : V → P)
    (M : ℕ) (rows : ∀ x, ((N x).image coarse).card ≤ M)
    (refines : ∀ x y, fine x = fine y → coarse x = coarse y)
    (attaches : ∀ x z, fine x = fine z → ∀ p, p ≠ coarse x →
      (∃ y ∈ N x, coarse y = p) → ∃ y ∈ N z, coarse y = p) :
    StepBound N fine coarse (M+1) := by
  classical
  intro p
  by_cases h : ∃ x, fine x = p
  · obtain ⟨x,hx⟩ := h
    refine ⟨insert (coarse x) ((N x).image coarse),
      (card_insert_le _ _).trans (Nat.add_le_add_right (rows x) 1), ?_⟩
    intro z hz y hy
    have same := hz.trans hx.symm
    by_cases hsame : coarse y = coarse x
    · exact mem_insert.mpr (Or.inl hsame)
    · have hzy : y ≠ z := fun e => hsame (e ▸ refines z x same)
      have hy' := (mem_insert.mp hy).resolve_left hzy
      have off : coarse y ≠ coarse z := fun e => hsame (e.trans (refines z x same))
      obtain ⟨v,hv,he⟩ := attaches z x same (coarse y) off ⟨y,hy',rfl⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨v,hv,he⟩)
  · exact ⟨∅, by simp, fun x hx _ _ => False.elim (h ⟨x,hx⟩)⟩

/-- If a fine label determines a coarser one on the entire vertex set,
the coarse count is no larger on any sampled neighborhood. -/
theorem coarsen_card_le (s : Finset V) (fine : V → Q) (coarse : V → P)
    (refines : ∀ u v, fine u = fine v → coarse u = coarse v) :
    (s.image coarse).card ≤ (s.image fine).card := by
  classical
  by_cases hn : Nonempty V
  · let f (z : Q) : P := if h : ∃ u, fine u = z then coarse (Classical.choose h)
      else coarse (Classical.choice hn)
    refine (card_le_card (show s.image coarse ⊆ (s.image fine).image f from ?_)).trans card_image_le
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨fine v,mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    have h : ∃ u, fine u = fine v := ⟨v,rfl⟩
    simpa only [f,dite_eq_left h] using refines (Classical.choose h) v (Classical.choose_spec h)
  · have e : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x _ => hn ⟨x⟩
    simp [e]

#print axioms stepBound_of_attachment
#print axioms coarsen_card_le

end KiwiLean.R399
