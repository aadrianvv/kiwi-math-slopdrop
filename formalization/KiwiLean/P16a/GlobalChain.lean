module

public import KiwiLean.P16a.UniformChain

/-! The global lower bound at the flat-to-chain transition. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

/-- Sizing the endpoint pool at the larger of the two log scales yields the
chain estimate with a single logarithmic loss beyond the shift in T. -/
theorem global_chain_lower :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      let L := log n
      let J := log L
      let T := max (L/3) (log t + J)
      T ≤ 7*L/15 → (5*L-9*T)/4 - J - 1000 ≤ log (f (π n+t) n) := by
  filter_upwards [shifted_chain_lower] with n hn
  obtain ⟨_, hj, hchain⟩ := hn
  intro t ht L J T hT
  exact hchain t ht T (le_max_right _ _) (le_max_left _ _)
    (hT.trans (le_add_of_nonneg_right (by linarith)))

end KiwiLean.P16a
