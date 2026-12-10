module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Incidence notation for the weighted counting proof. -/
@[expose] public section

namespace KiwiLean.Wave32_3
open Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The landmark rows containing a ground element. -/
def incidenceSupport (L : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  L.filter fun l => x ∈ l

/-- All columns of the specified weight. -/
def columnsOfWeight (L : Finset (Finset α)) (j : ℕ) : Finset α :=
  univ.filter fun x => (incidenceSupport L x).card = j

/-- Rows with a singleton-supported column. -/
def privateRows (L : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact L.filter fun l => ∃ x : α, incidenceSupport L x = {l}

/-- The adjacency relation from columns of weight two when endpoints differ. -/
def linkedRows (L : Finset (Finset α)) (l r : Finset α) : Prop :=
  ∃ x : α, incidenceSupport L x = {l,r}

/-- Non-private rows that have a private neighbor. -/
def neighborRows (L : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact L.filter fun l => l ∉ privateRows L ∧ ∃ a ∈ privateRows L, linkedRows L a l

/-- Edge columns whose two endpoints are private. -/
def internalTwo (L : Finset (Finset α)) : Finset α :=
  (columnsOfWeight L 2).filter fun x => incidenceSupport L x ⊆ privateRows L

/-- Weight-three columns charged as the exception to the heavy-column bound. -/
def exceptionalThree (L : Finset (Finset α)) : Finset α :=
  (columnsOfWeight L 3).filter fun x => incidenceSupport L x ⊆ privateRows L

/-- The local consequences of separation used in the global double count. -/
structure CountingObstructions (L : Finset (Finset α)) : Prop where
  support_injective : Function.Injective (incidenceSupport L)
  internal_le_one : (internalTwo L).card ≤ 1
  no_zero_of_internal : (internalTwo L).Nonempty → (columnsOfWeight L 0).card = 0
  private_neighbor_unique : ∀ b ∈ L, b ∉ privateRows L →
    ∀ a ∈ privateRows L, ∀ a' ∈ privateRows L,
      linkedRows L a b → linkedRows L a' b → a = a'
  outer_neighbor_unique : ∀ b ∈ L, b ∉ privateRows L →
    ∀ u ∈ neighborRows L, ∀ v ∈ neighborRows L,
      b ≠ u → b ≠ v → linkedRows L b u → linkedRows L b v → u = v
  exceptional_disjoint : ((exceptionalThree L : Finset α) : Set α).PairwiseDisjoint (incidenceSupport L)

end
end KiwiLean.Wave32_3
