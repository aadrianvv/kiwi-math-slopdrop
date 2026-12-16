# R191: wet-part variance for arbitrary convex bodies

[The Lean entry point](KiwiLean/R191/WetPartVariance.lean) proves both sides of [the manuscript’s equation (1)](../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md). For each dimension d ≥ 2, a single pair of positive constants and one threshold work for **all** compact convex bodies of volume one, every face index 0 ≤ i < d, and both sampling models. The variance of hull volume has order w(1/n)/n; that of each face count has order n w(1/n). The Poisson intensity may be a noninteger real.

[The expanded statement](KiwiLean/R191/VarianceConjunction.lean) uses ambient Euclidean volume, independent uniform samples, and nonempty exposed faces of the specified affine dimension. The Poisson law is the countable mixture of the corresponding iid image laws under Mathlib’s Poisson weights. The empty hull has zero volume and zero nonempty faces.

The proof checks the common-cap operator estimate, derives the wet-scale comparison by testing two wet sets, and proves the visible-facet second moment. Efron–Stein and a Poisson Poincaré inequality give the upper bounds. The known lower bounds are also proved internally: a first-order projection separates wet and deep points for volume, and signed local tests compare two possible tip positions for each face count. No external lower-bound theorem is assumed. The separate conjecture about intersections of covering caps is not a claim of this formalization.

From `formalization/`:

```sh
lake build +KiwiLean.R191.WetPartVariance:olean
lake env lean --stdin <<'LEAN'
import KiwiLean.R191.WetPartVariance
#print KiwiLean.R191.WetVarianceBounds
#check KiwiLean.R191.wet_part_variance
#print axioms KiwiLean.R191.wet_part_variance
LEAN
```

The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.
