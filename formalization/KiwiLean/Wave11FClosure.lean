import KiwiLean.Wave11F

namespace KiwiLean.Wave11F

open KiwiLean.Feigenbaum Filter
open scoped Topology

theorem wave11_f_ranked_closure :
    (∃ H : ℝ → ℝ, Continuous H ∧ Monotone H ∧ Tendsto H atBot (𝓝 0) ∧
      Tendsto H atTop (𝓝 1) ∧ ∀ n t, |H t - cdf n t| ≤ 5 * (1 / 2) ^ n) ∧
    (∀ n x, (adjacencyReal n).charpoly.roots.count x ≤ 2) ∧
    (∀ n, 1 ≤ n → feigRadius n ≤ ((4 / 3 : ℝ) * n * (n + 1) * (n + 2)) ^ ((1 : ℝ) / 3)) ∧
    (∀ n, 34 ≤ n → |feigRadius n - (2 * Real.sqrt n + 2)| ≤ 26004 / Real.sqrt n) ∧
    Tendsto (fun n : ℕ => feigRadius n / Real.sqrt n) atTop (𝓝 2) := by
  exact ⟨feigenbaum_cdf_limit, feig_multiplicity_at_most_two, feigRadius_bound,
    feigRadius_sharp_rate, feigRadius_ratio⟩

#print axioms wave11_f_ranked_closure

end KiwiLean.Wave11F
