module

public import KiwiLean.Wave14_4
public import KiwiLean.Wave14_4Pointwise

/-! Polytopality of the Novik–Zheng Λ spheres in the range of Problem 9.1. -/

public section
namespace KiwiLean.Wave14_4

private theorem retained_of_pointwise (fs : List (List ℤ)) (d n : ℕ)
    (h : retainedPointMem fs d n = true) : retainedTest fs d n = true := by
  simpa [retainedTest, List.all_eq_true] using (retainedPointMem_correct fs d n).mp h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem retained3_checked : retainedTest retained3 3 5 = true :=
  retained_of_pointwise _ _ _ (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem retained4_checked : retainedTest retained4 4 6 = true :=
  retained_of_pointwise _ _ _ (by decide +kernel)

/-- The initial cross-polytope is the only polytopal member in each dimension. -/
theorem lambda_polytopal_classification (d n : ℕ) (hd : 3 ≤ d) (hn : d+1 ≤ n) :
    ConvexBoundaryRealization (d+1) (lambdaFacets d n) ↔ n = d+1 :=
  lambda_polytopal_iff retained3_checked retained4_checked d n hd hn

/-- Later members already fail the affine facet-realization condition. -/
theorem lambda_no_later_realization (d n : ℕ) (hd : 3 ≤ d) (hn : d+2 ≤ n) :
    ¬ AffineFacetRealization (d+1) (lambdaFacets d n) :=
  lambda_no_affine_realization retained3_checked retained4_checked d n hd hn

#print axioms retained3_checked
#print axioms retained4_checked
#print axioms lambda_polytopal_classification
#print axioms lambda_no_later_realization

end KiwiLean.Wave14_4
