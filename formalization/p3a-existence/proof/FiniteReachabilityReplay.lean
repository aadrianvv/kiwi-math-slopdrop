import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace KiwiLean.P3a
open Finset

section
variable {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

/-- Add all successors of the current reachable-state set. -/
def reachStep (S : Finset α) : Finset α :=
  S ∪ univ.filter (fun y => ∃ x ∈ S, R x y)

def reachIter (s : α) : ℕ → Finset α
  | 0 => {s}
  | n+1 => reachStep R (reachIter s n)

omit [Fintype α] [DecidableEq α] [DecidableRel R] in
private theorem reach_chain_stable {R : α → α → Prop} {a b : α} (H : Relation.ReflTransGen R a b)
    {P : α → Prop} (ha : P a) (hc : ∀ x y, P x → R x y → P y) : P b := by
  induction H with
  | refl => exact ha
  | tail _ h ih => exact hc _ _ ih h

private theorem reachIter_subset_succ (s : α) (n : ℕ) :
    reachIter R s n ⊆ reachIter R s (n+1) := by
  intro x hx
  exact mem_union_left _ hx

private theorem reachIter_stable_later (s : α) {j : ℕ}
    (hj : reachIter R s j = reachIter R s (j+1)) (k : ℕ) :
    reachIter R s (j+k) = reachIter R s (j+k+1) := by
  induction k with
  | zero => simpa only [Nat.add_zero] using hj
  | succ k ih =>
    change reachStep R (reachIter R s (j+k)) = reachStep R (reachIter R s (j+k+1))
    exact congrArg (reachStep R) ih

private theorem reachIter_stable_card (s : α) :
    reachIter R s (Fintype.card α) = reachIter R s (Fintype.card α+1) := by
  by_contra hn
  have H (j : ℕ) (hj : j ≤ Fintype.card α) :
      reachIter R s j ≠ reachIter R s (j+1) := by
    intro he
    have hh := reachIter_stable_later R s he (Fintype.card α-j)
    exact hn (by rwa [Nat.add_sub_of_le hj] at hh)
  have HC (j : ℕ) (hj : j ≤ Fintype.card α) : j+1 ≤ (reachIter R s j).card := by
    induction j with
    | zero => simp [reachIter]
    | succ j ih =>
      have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨reachIter_subset_succ R s j,H j (by omega)⟩)
      have := ih (by omega)
      omega
  have hh := HC _ le_rfl
  have hle : (reachIter R s (Fintype.card α)).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

/-- Bounded, executable saturation decides arbitrary finite reachability. -/
theorem mem_reachIter_iff (s t : α) :
    t ∈ reachIter R s (Fintype.card α) ↔ Relation.ReflTransGen R s t := by
  constructor
  · have H (n : ℕ) (u : α) (hu : u ∈ reachIter R s n) : Relation.ReflTransGen R s u := by
      induction n generalizing u with
      | zero =>
        have he : u = s := by simpa [reachIter] using hu
        subst u
        exact Relation.ReflTransGen.refl
      | succ n ih =>
        simp only [reachIter, reachStep, mem_union, mem_filter, mem_univ, true_and] at hu
        rcases hu with hu | ⟨v,hv,he⟩
        · exact ih u hu
        · exact Relation.ReflTransGen.tail (ih v hv) he
    exact H _ _
  · intro ht
    apply reach_chain_stable ht
    · have hself (n : ℕ) : s ∈ reachIter R s n := by
        induction n with
        | zero => simp [reachIter]
        | succ n ih => exact reachIter_subset_succ R s n ih
      exact hself _
    · intro v u hv h
      rw [reachIter_stable_card R s]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,v,hv,h⟩)

end

#print axioms mem_reachIter_iff
end KiwiLean.P3a
