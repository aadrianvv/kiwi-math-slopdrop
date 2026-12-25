module

public import KiwiLean.Wave9_6

@[expose] public section

namespace KiwiLean.Wave9_6

open Filter
open scoped Topology

theorem wave9_6_ranked_closure :
    (∀ ξ : ℝ, 0 < ξ → ∃ n₀, ∀ n ≥ n₀, n % 2 = 1 →
      (3 * n - 4) / 2 < fewChangeRamsey n ∧
        (fewChangeRamsey n : ℝ) ≤ (3 / 2 + ξ) * n) ∧
    Tendsto (fun s : ℕ => (fewChangeRamsey (2 * s + 3) : ℝ) / (2 * s + 3 : ℕ))
      atTop (𝓝 ((3 : ℝ) / 2)) := by
  exact ⟨odd_ramsey_bounds, odd_ramsey_limit⟩

#print axioms wave9_6_ranked_closure

end KiwiLean.Wave9_6
