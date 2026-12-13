import KiwiLean.R011Chart
namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]

/-- A point in the affine hull with disjoint two-valued directions,
at the midpoint in each of those directions. -/
structure Cube (s : Finset α) (A : Finset (Finset α)) (I : Finset α)
    (D : α → Finset α) (p : α → ℝ) : Prop where
  sub : ∀ i ∈ I, D i ⊆ s
  dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)
  bound : ∀ x ∈ s, 0 ≤ p x ∧ p x ≤ 1
  half : ∀ i ∈ I, ∀ x ∈ D i, p x = 1/2
  aff : ∀ (u : α → ℝ) (c : ℝ), (∀ a ∈ A, (∑ x ∈ a, u x) = c) → (∑ x ∈ s, p x * u x) = c
  signs : ∀ i ∈ I, (D i).Nonempty ∧ ∃ v : α → ℝ, (∀ x ∈ D i, v x = 1 ∨ v x = -1) ∧
    ∀ (u : α → ℝ) (c : ℝ), (∀ a ∈ A, (∑ x ∈ a, u x) = c) → (∑ x ∈ D i, v x * u x) = 0

end KiwiLean.R011
