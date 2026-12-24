import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image

/-! R399 §6: lifting from one vertex to the smallest partition and
taking closed neighborhoods across levels multiplies the number of
visited parts by at most the one-step branch bound at each level. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V P : Type*} [DecidableEq V] [DecidableEq P]

/-- At each step retain the current set and add all its outgoing neighbors. -/
def closedReach (N : V → Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | k+1 => (closedReach N x k).biUnion fun y => insert y (N y)

/-- One link between adjacent levels of partitions. The maps need not
have disjoint label types or be surjective. -/
def StepBound (N : V → Finset V) (fine coarse : V → P) (k : ℕ) : Prop :=
  ∀ p : P, ∃ E : Finset P, E.card ≤ k ∧
    ∀ x, fine x = p → ∀ y ∈ insert x (N x), coarse y ∈ E

theorem reach_parts_step (N : V → Finset V) (x : V) (fine coarse : V → P)
    (j k : ℕ) (h : StepBound N fine coarse k) :
    ((closedReach N x (j+1)).image coarse).card ≤ ((closedReach N x j).image fine).card * k := by
  classical
  choose E hE cover using h
  have subset : (closedReach N x (j+1)).image coarse ⊆
      ((closedReach N x j).image fine).biUnion E := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨fine z,mem_image.mpr ⟨z,hz,rfl⟩,cover _ z rfl y hy⟩
  exact (card_le_card subset).trans (card_biUnion_le_card_mul _ _ _ (fun p _ => hE p))

theorem reach_parts_le_pow (N : V → Finset V) (x : V) (p : ℕ → V → P)
    (k : ℕ) (h : ∀ i, StepBound N (p i) (p (i+1)) k) (r : ℕ) :
    ((closedReach N x r).image (p r)).card ≤ k^r := by
  induction r with
  | zero => simp [closedReach]
  | succ r ih =>
    rw [pow_succ]
    exact (reach_parts_step N x (p r) (p (r+1)) r k (h r)).trans (Nat.mul_le_mul_right k ih)

#print axioms reach_parts_le_pow

end KiwiLean.R399
