import KiwiLean.R199.RealSigns

/-!
# The coarse small-prime question

This is a proposition, not an axiom. It asks only for exclusion of
negative prime mass below the cube-root scale at high density.
It makes no assertion about the optimal labels above that scale.
-/

namespace KiwiLean.R199

open Finset Filter

def EarlyGap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
    (alpha-δ)*N ≤ ((h.negative N).card : ℝ) →
      mass ((h.negPrimes N).filter (fun p : ℕ => p^3 ≤ N)) ≤ ε

end KiwiLean.R199
