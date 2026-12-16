# R403: exponential Riesz bases on convex domains

[Part I](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/PROOF.md) is in [`R403PartI`](KiwiLean/R403PartI.lean). [Part II](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/FACETS.md) is in [`R403PartII`](KiwiLean/R403PartII.lean).

- The basis hypothesis is an actual countable set of real frequencies, with bounded invertible synthesis from the corresponding ℓ² into complex L² of the whole convex body, using Lebesgue measure and the exponential with phase 2π times the inner product.
- Any such convex body is a centrally symmetric polytope. In dimension two the converse holds.
- In dimensions at least three every facet is centrally symmetric. In dimension three the criterion is exactly being a finite Minkowski sum of segments.
- The converse for zonotopes is the credited result of Debernardi and Lev. A higher-dimensional converse, orthogonal-basis classification, and statements about higher flags are not included.

## Replay

From `formalization/`, with its pinned Lean and Mathlib:

```sh
lake build +KiwiLean.R403PartII:olean
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/R403PartII.lean
lake env lean --stdin <<'LEAN'
import KiwiLean.R403PartII
#print axioms KiwiLean.R403.HasExponentialRieszBasis.necessity
#print axioms KiwiLean.R403.exponentialRieszBasis_iff_polygon
#print axioms KiwiLean.R403.HasExponentialRieszBasis.necessity_with_facets
#print axioms KiwiLean.R403.exponentialRieszBasis_iff_zonotope_three
LEAN
```

Only `propext`, `Classical.choice`, and `Quot.sound` are used.
