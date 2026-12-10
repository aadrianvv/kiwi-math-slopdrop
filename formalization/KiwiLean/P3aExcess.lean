module
public import KiwiLean.P3aCyclicCover
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! An intrinsic finite-witness definition of the possible total covering excesses. -/
@[expose] public section
namespace KiwiLean.P3a
open Finset

/-- The set ℰ(B) in the constants criterion. Above N every position has exactly
one copy, so the sum over the finite prefix is the entire excess. -/
def IsCoverExcess (B : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (T : Set ℕ) (N : ℕ), (∀ j, Nonempty (NatCoverRep B T j)) ∧
    (∀ j ≥ N, Subsingleton (NatCoverRep B T j)) ∧
    k = ∑ j ∈ range N, (Nat.card (NatCoverRep B T j) - 1)

end KiwiLean.P3a
