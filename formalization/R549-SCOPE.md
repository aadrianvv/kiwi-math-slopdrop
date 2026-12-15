# R549: the regular-graph fixed-size conjecture

Lean checks the [ranked statement](../results/graphs-and-algorithms/r549-kahn-fixed-size-independent-sets/PROOF.md) for positive degree (d), finite simple (d)-regular graphs, and all orders divisible by (2d). There is no lower cutoff on the order.

- [Upper bound](KiwiLean/R549/UpperBound.lean): `KiwiLean.R549.kahn_fixed_size_independent_sets` bounds every actual independent-set count by the corresponding coefficient of the disjoint complete-bipartite-block reference polynomial.
- [Attainment](KiwiLean/R549/RigidityAttainment.lean): a union of the balanced complete bipartite components attains every coefficient.
- [Exact equality cases](KiwiLean/R549/RigidityExact.lean): through half the graph order, equality is automatic at sizes zero, one and two; at size three it is equivalent to triangle-freeness; at every size from four up to half the order it is equivalent to every connected component being isomorphic to (K_{d,d}).

## Separate edge-budget companion

Lean also checks the [nonregular edge-budget companion](../results/graphs-and-algorithms/r549-kahn-fixed-size-independent-sets/EDGE-BUDGET.md):

- [Coefficient upper bounds (A) and (B)](KiwiLean/R549/EdgeBudgetUpperBound.lean), with the small- and zero-slot cases.
- [Every square-budget equality case](KiwiLean/R549/EdgeBudgetSquareEquality.lean), including the exact graph isomorphism to a block union with isolates at positive high degrees.
- [The sharp arbitrary-budget endpoint](KiwiLean/R549/EdgeBudgetEndpoint.lean), with explicit cyclic-block attainment and the matching component-flip upper bound.

These are results on independent sets. They do not prove the Upper Matching Conjecture or assert regular-graph extremality at nondivisible orders. Bound (B) is not in general sharp.

Run the exact endpoints from `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R549.UpperBound +KiwiLean.R549.RigidityExact \
  +KiwiLean.R549.EdgeBudgetSquareEquality +KiwiLean.R549.EdgeBudgetEndpoint
```

The upper bound and equality endpoints were also checked by importing the
individually compiled modules on the repository's Lean 4.35.0 / Mathlib pin.
Their only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
