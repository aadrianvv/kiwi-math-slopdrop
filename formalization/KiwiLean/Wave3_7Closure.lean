import KiwiLean.Wave3_7

namespace KiwiLean.Wave3_7

open Finset Set

theorem wave3_7_ranked_closure (n : ℕ) (hn : 0 < n) (p : ℕ → ℕ) (hp : ∀ j < n, 0 < p j) :
    ∃ K : Set (Fin n → ℝ), Convex ℝ K ∧ IsRationalPolytope K ∧ (interior K).Nonempty ∧
      HasPeriodSequence K n p := by
  exact every_period_sequence n hn p hp

#print axioms every_period_sequence
#print axioms wave3_7_ranked_closure

end KiwiLean.Wave3_7
