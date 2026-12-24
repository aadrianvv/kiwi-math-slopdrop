import KiwiLean.R399.MergeSequence
import KiwiLean.R399.FlipBallRefinement

/-!
# R399: partition width implies merge-width

The elementary shatter estimate 2^k suffices for bounding a graph
class. The first theorem takes the intersection of all P-flip balls;
the second takes a single chosen flip at each step.
-/

set_option autoImplicit false
open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V C : Type*} [Fintype V]

/-- From radius-(6r+1) partition width k, build a merge sequence of
radius-r width at most k·2^k, on the very same index set. -/
theorem merge_of_partition_width (row : V → V → Prop) (P : ℕ → V → C)
    (m : ℕ) (hi : Function.Injective (P 0)) (hf : ∀ x y, P m x = P m y)
    (hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y)
    (hsym : ∀ ⦃u v⦄, row u v → row v u) (r k : ℕ)
    (hw : ∀ i < m, ∀ x,
      ((unavoidableBall row (P (i+1)) x (6*r+1)).image (P i)).card ≤ k) :
    ∃ (Q : ℕ → V → C × Finset V) (R : ℕ → V → Finset V),
      MergeSequence row Q R m r (k*2^k) := by
  apply merge_of_local_bound row P m hi hf hc hsym
  intro i him S hinj x U hU
  have hsub : U ⊆ unavoidableBall row (P (i+1)) x (6*r) :=
    fun _ hy => mem_unavoidableBall.mpr fun g hg => hU g hg hy
  exact (card_le_card (image_subset_image hsub)).trans
    (refined_unavoidableBall_width row (P i) (P (i+1)) S x (6*r) k
      (fun _ _ h => hc i him h) hinj (hw i him x))

/-- The selected flips from the damping argument are enough. -/
theorem merge_of_chosen_flip (row : V → V → Prop) (P : ℕ → V → C)
    (m : ℕ) (hi : Function.Injective (P 0)) (hf : ∀ x y, P m x = P m y)
    (hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y)
    (hsym : ∀ ⦃u v⦄, row u v → row v u) (r k : ℕ)
    (hw : ∀ i < m, ∃ g, BlockFlip (P (i+1)) g ∧
      ∀ x, ((closedReach (flipNeighbors row g) x (6*r+1)).image (P i)).card ≤ k) :
    ∃ (Q : ℕ → V → C × Finset V) (R : ℕ → V → Finset V),
      MergeSequence row Q R m r (k*2^k) := by
  apply exists_merge_sequence row P m hi hf hc hsym r k hw
  intro A B S href hinj g hg x hwidth
  exact refined_chosenBall_width row A B S x (6*r) k (fun _ _ h => href h)
    hinj g hg hwidth

end KiwiLean.R399
