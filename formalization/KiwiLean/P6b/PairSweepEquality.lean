import KiwiLean.P6b.PairSweepShape
import KiwiLean.P6b.PairSweepStrict

/-! Any nonempty equality case of the pair-volume bound is a star or triangle
after ignoring isolated vertices. -/
namespace KiwiLean.P6b

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
theorem pairVolume_equality_shape (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∃ a b, G.Adj a b)
    (he : pairVolume G = 1 / ((G.edgeFinset.card:ℝ)+1)) :
    (∃ c, ∀ x y, G.Adj x y → x = c ∨ y = c) ∨
      ∃ (a b c : V), G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        ∀ x y, G.Adj x y →
          (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) := by
  refine pairwise_edge_shape G hG fun x y a b hxy hab ↦ ?_
  by_contra! h
  exact (ne_of_lt (pairVolume_strict G hxy hab h.1 h.2.1 h.2.2.1 h.2.2.2)) he

#print axioms pairVolume_equality_shape
end KiwiLean.P6b
