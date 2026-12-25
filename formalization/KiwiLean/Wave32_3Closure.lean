module

public import KiwiLean.Wave32_3

@[expose] public section

namespace KiwiLean.Wave32_3

open Filter
open scoped Topology

theorem wave32_3_ranked_closure :
    (∀ n : ℕ, 6 ≤ n →
      (8*(n-1)+12)/13 ≤ metricDimension n ∧
        metricDimension n ≤ 8*(n/13)+2*(n%13)) ∧
    (∀ q : ℕ, 0 < q → metricDimension (13*q) = 8*q) ∧
    Tendsto (fun n : ℕ => (metricDimension n : ℝ)/(n : ℝ)) atTop (𝓝 ((8 : ℝ)/13)) := by
  exact ⟨johnson_triples_bounds, johnson_triples_exact_multiples, johnson_triples_limit⟩

#print axioms johnson_triples_bounds
#print axioms johnson_triples_exact_multiples
#print axioms johnson_triples_limit
#print axioms wave32_3_ranked_closure

end KiwiLean.Wave32_3
