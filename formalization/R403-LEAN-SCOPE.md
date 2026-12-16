# R403: convex domains and exponential Riesz bases

[The checked stationary argument](KiwiLean/R403Stationary.lean) proves
the [two-order argument in §2](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/PROOF.md#2-nonpolytopes-commute-two-limits-only-on-feasible-rays):
under the supplied stationary spectral comparison, all radial cones
of the convex body are closed. This includes the conull grid
selection, strict inclusion of the limiting symbols, and the
contradiction for nested projections.

The stationary comparison is an explicit input. This file does not
construct it from a Riesz basis or check the remaining geometric,
facet symmetry or sufficiency steps.

From `formalization/`:

```sh
lake build +KiwiLean.R403Stationary:olean
```

[The polytope criterion and conclusion](KiwiLean/R403Polytope.lean)
also check the closed-radial-cones direction of the cited
Shapiro–Nemirovski criterion and conclude that the compact convex body is
the convex hull of a finite set, under the same stationary comparison.
This conclusion does not include facet symmetry or the planar iff.
Replay with `lake build +KiwiLean.R403Polytope:olean`.

## Opposite supporting planes

[The paired-support theorem](KiwiLean/R403SupportingPlanes.lean)
derives a finite halfspace representation from the compact convex body
and the already proved radial criterion. Starting with any supporting
plane containing a relatively open patch, the same stationary
comparison gives a distinct, parallel, opposite supporting plane
also containing a relatively open patch. No list of facets, finite slab,
or two-sided limit estimate is supplied.

The [operator exchange](KiwiLean/R403Exchange.lean) and
[fiberwise limit](KiwiLean/R403FacetExchange.lean) modules verify the
projection step. They do not prove the global tangential trace and
equal-facet-area argument, central symmetry, planar sufficiency, or the
separate assertions in [FACETS](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/FACETS.md).
The stationary comparison is still supplied. Replay with
`lake build +KiwiLean.R403SupportingPlanes:olean`.
