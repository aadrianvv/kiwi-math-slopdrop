import KiwiLean.R199.HallConstant
import KiwiLean.R199.HallExample

/-!
# R199: uniform real-sign interface for the descent

The error parameter is fixed before N, and the sign can change with N.
These fields are explicit real-sign analytic inputs, not declarations
asserted as axioms.
-/

namespace KiwiLean.R199

open Finset Filter

structure RealInput : Prop where
  large_mean : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
    (alpha+δ)*N ≤ ((h.positive N).card : ℝ) → mass (h.negPrimes N) < 1/3
  upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
    ((h.negative N).card : ℝ) ≤ (alpha+ε)*N
  lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (alpha-ε)*N ≤ ((extremizer N).card : ℝ)
  stability : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      (alpha-δ)*N ≤ ((h.negative N).card : ℝ) →
        (((h.negative N) \ extremizer N).card : ℝ) ≤ ε*N

end KiwiLean.R199
