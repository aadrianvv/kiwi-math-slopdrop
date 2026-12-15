# R549: the regular-graph fixed-size conjecture

Lean checks the [ranked statement](../results/graphs-and-algorithms/r549-kahn-fixed-size-independent-sets/PROOF.md) for positive degree (d), finite simple (d)-regular graphs, and all orders divisible by (2d). There is no lower cutoff on the order.

- [Upper bound](KiwiLean/R549/UpperBound.lean): `KiwiLean.R549.kahn_fixed_size_independent_sets` bounds every actual independent-set count by the corresponding coefficient of the disjoint complete-bipartite-block reference polynomial.
- [Attainment](KiwiLean/R549/RigidityAttainment.lean): a union of the balanced complete bipartite components attains every coefficient.
- [Exact equality cases](KiwiLean/R549/RigidityExact.lean): through half the graph order, equality is automatic at sizes zero, one and two; at size three it is equivalent to triangle-freeness; at every size from four up to half the order it is equivalent to every connected component being isomorphic to (K_{d,d}).

The [edge-budget companion](../results/graphs-and-algorithms/r549-kahn-fixed-size-independent-sets/EDGE-BUDGET.md) for nonregular graphs of maximum degree at most (d) is a separate statement and is not covered here. Neither the Upper Matching Conjecture nor an assertion at nondivisible orders is covered.

Run the exact endpoints from `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R549.UpperBound +KiwiLean.R549.RigidityExact
```

The upper bound and equality endpoints were also checked by importing the
individually compiled modules on the repository's Lean 4.35.0 / Mathlib pin.
Their only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
