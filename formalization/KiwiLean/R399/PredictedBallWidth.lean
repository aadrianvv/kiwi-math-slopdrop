import KiwiLean.R399.SymmetricPrediction

/-! R399 §6: the combinatorial width handoff from a row-wise prediction
and homogeneous attachment data to the bound (3M+1)^r for the
single chosen flip. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V F P : Type*} [DecidableEq V] [DecidableEq F] [DecidableEq P]

theorem predicted_ball_width (N : V → Finset V) (x : V)
    (row : V → V → Bool) (fine : V → F) (T : Finset F)
    (before after : V → V → Bool) (charged : V → Finset F)
    (part : ℕ → V → P) (M r : ℕ)
    (within : ∀ y, fine y ∈ T)
    (old : ∀ u, (hitDiscrepancy row fine T (before u) u).card ≤ M)
    (cost : ∀ u, (charged u).card ≤ 2*M)
    (adjusted : ∀ u v, before u v ≠ after u v → fine v ∈ charged u)
    (flip : ∀ u v, v ∈ N u → row u v ≠ after u v)
    (fineRefines : ∀ j u v, fine u = fine v → part j u = part j v)
    (nested : ∀ j u v, part j u = part j v → part (j+1) u = part (j+1) v)
    (touches : ∀ j u v, part j u = part j v → ∀ p, p ≠ part (j+1) u →
      (∃ y ∈ N u, part (j+1) y = p) → ∃ y ∈ N v, part (j+1) y = p) :
    ((closedReach N x r).image (part r)).card ≤ (3*M+1)^r := by
  have bound (u : V) : ((N u).image fine).card ≤ 3*M :=
    (card_le_card (row_disagreement_as_flip row fine T (after u) u (N u) (flip u) (fun y _ => within y))).trans
      (discrepancy_after_adjustment row fine T (charged u) (before u) (after u) u M
        (old u) (cost u) (fun y _ => adjusted u y))
  apply reach_parts_le_pow
  intro j
  apply stepBound_of_attachment N (part j) (part (j+1)) (3*M)
  · intro u
    exact (coarsen_card_le (N u) fine (part (j+1)) (fineRefines (j+1))).trans (bound u)
  · exact nested j
  · exact touches j

#print axioms predicted_ball_width

end KiwiLean.R399
