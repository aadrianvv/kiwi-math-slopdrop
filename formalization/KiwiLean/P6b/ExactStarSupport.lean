import KiwiLean.P6b.ExactPairBudget

/-! A set of at least two omitted oriented pairs determines its star
center uniquely. Thus the number of star supports of size q is at most
the q-subsets of the omission set, without a factor for the center. -/
namespace KiwiLean.P6b.Exact

open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def centered (S : Finset (α × α)) (x : α) : Prop :=
  ∀ e ∈ S, e.1 = x ∨ e.2 = x

theorem unique_center {S : Finset (α × α)} (hc : 1 < S.card)
    (r : α → ℕ) (hr : ∀ e ∈ S, r e.1 < r e.2)
    {x y : α} (hx : centered S x) (hy : centered S y) : x = y := by
  by_contra hn
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < S.card)
  have he' : (S.erase e).Nonempty := card_pos.mp (by rw [card_erase_of_mem he]; omega)
  obtain ⟨f,hf⟩ := he'
  have hf' := mem_of_mem_erase hf
  have hne := ne_of_mem_erase hf
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  have ha := hr (a,b) he
  have hb := hr (c,d) hf'
  rcases hx (a,b) he with h₁ | h₁ <;> rcases hy (a,b) he with h₂ | h₂ <;>
    rcases hx (c,d) hf' with h₃ | h₃ <;> rcases hy (c,d) hf' with h₄ | h₄ <;>
      dsimp at * <;> subst_vars <;> (first | contradiction | omega)

def starSupports (D : Finset (α × α)) (q : ℕ) : Finset (Finset (α × α)) :=
  open Classical in (D.powersetCard q).filter (fun S ↦ ∃ x, centered S x)

omit [DecidableEq α] in
theorem star_supports_le (D : Finset (α × α)) (q : ℕ) :
    (starSupports D q).card ≤ D.card.choose q := by
  classical
  unfold starSupports
  exact (card_filter_le _ _).trans_eq (card_powersetCard q D)

#print axioms unique_center
#print axioms star_supports_le

end
end KiwiLean.P6b.Exact
