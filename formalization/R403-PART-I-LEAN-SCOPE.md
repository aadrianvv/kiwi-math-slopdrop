# R403: Lean formalization of Part I

This checkpoint formalizes all of [Part I](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/PROOF.md). It is **partial for the ranked entry R403**.

- On a compact convex body with nonempty interior in a finite-dimensional real inner-product space, an exponential Riesz basis forces the body to be a centrally symmetric polytope.
- In dimension two, the equivalence with a centrally symmetric polygon is formalized in both directions. The original conventions are preserved: real vector frequencies, the exponential with the factor \(2\pi i\), and Lebesgue measure restricted to the whole body.
- The stationary comparison is constructed from the actual exponential synthesis isomorphism. It is not an added theorem hypothesis. The same applies to the probability action, joint spectral projections, normal-level phases, and tangential multiplier commutations.
- The sufficiency construction is based on the earlier work of Debernardi and Lev, as credited in the manuscript. This checkpoint makes no new priority claim about sufficiency.

The remaining ranked material is [Part II](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/FACETS.md): central symmetry **within each facet** and the three-dimensional zonotope characterization. Part I's **body** symmetry and equal measures of opposite supporting sections do not imply those conclusions on their own. The rank, badge, and scope of the entry are unchanged.

From `formalization/`, with its pinned Lean and Mathlib:

```sh
lake build KiwiLean.R403PartI
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/R403PartI.lean
```

The final declarations audited there are `plane_construction`,
`HasExponentialRieszBasis.balanced_sections`,
`HasExponentialRieszBasis.necessity`, and
`exponentialRieszBasis_iff_polygon` in the namespace `KiwiLean.R403`.
