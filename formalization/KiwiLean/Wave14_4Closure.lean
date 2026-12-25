module

public import KiwiLean.Wave14_4Full

@[expose] public section

namespace KiwiLean.Wave14_4

theorem wave14_4_ranked_closure :
    (∀ d n : ℕ, 3 ≤ d → d + 1 ≤ n →
      (ConvexBoundaryRealization (d + 1) (lambdaFacets d n) ↔ n = d + 1)) ∧
    (∀ d n : ℕ, 3 ≤ d → d + 2 ≤ n →
      ¬ AffineFacetRealization (d + 1) (lambdaFacets d n)) := by
  constructor
  · intro d n hd hn
    exact lambda_polytopal_classification d n hd hn
  · intro d n hd hn
    exact lambda_no_later_realization d n hd hn

#print axioms wave14_4_ranked_closure

end KiwiLean.Wave14_4
