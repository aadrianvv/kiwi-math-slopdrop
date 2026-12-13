import KiwiLean.R011Chart

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]

structure Blocks (s : Finset α) (D : Finset (Finset α)) : Prop where
  cover : D.biUnion id = s
  small : ∀ d ∈ D, d.Nonempty ∧ d.card ≤ 2
  dis : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → Disjoint d e

def Trans (D : Finset (Finset α)) : Finset (Finset α) :=
  (D.biUnion id).powerset.filter fun a => ∀ d ∈ D, (a ∩ d).card = 1

def Level (D : Finset (Finset α)) (t : ℕ) : Finset (Finset α) :=
  (D.powersetCard t).image fun C => C.biUnion id

def Extend (A : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  (A ×ˢ X.powerset).image fun p => p.1 ∪ p.2

def Core (s : Finset α) (A B : Finset (Finset α)) (t : ℕ) : Prop :=
  ∃ D, Blocks s D ∧ (D.card = 2*t-1 ∨ D.card = 2*t) ∧ A = Trans D ∧ B = Level D t

def Active (s : Finset α) (A : Finset (Finset α)) : Prop :=
  ∀ x ∈ s, ∃ a ∈ A, x ∈ a

def Form (s : Finset α) (A B : Finset (Finset α)) (t : ℕ) : Prop :=
  ∃ U X Y C D, U ∪ X ∪ Y = s ∧ Disjoint U X ∧ Disjoint (U ∪ X) Y ∧
    Core U C D t ∧ A = Extend C X ∧ B = Extend D Y

/-- All assignments of independent binary choices, with fixed coordinates K. -/
structure Box (s : Finset α) (A : Finset (Finset α)) (I K : Finset α)
    (P N : α → Finset α) : Prop where
  cover : K ∪ I.biUnion (fun i => P i ∪ N i) = s
  fixed : Disjoint K (I.biUnion (fun i => P i ∪ N i))
  dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i ∪ N i) (P j ∪ N j)
  sides : ∀ i ∈ I, (P i).Nonempty ∧ (N i).Nonempty ∧ Disjoint (P i) (N i)
  members : ∀ a, a ∈ A ↔ ∃ U ⊆ I, a = K ∪ U.biUnion P ∪ (I \ U).biUnion N

end KiwiLean.R011
