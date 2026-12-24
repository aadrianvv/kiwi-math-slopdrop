# S0012: full-dimensional nonuniform Galton–Watson flows and finite-power strict drop

This verification covers the precise two ranked mathematical claims, including the distinction between full-mass Hausdorff dimension and exact dimensionality. It uses actual probability measures on the space of infinite rays, not a supplied collection of cylinder values or a supplied stationarity law for the tested rule.

## Heavy-tailed construction

The formalized construction uses an explicitly specified offspring law of mean 5/2, supported on integers at least two. Every finite logarithmic offspring moment is finite, whereas every moment of order 1+epsilon, epsilon>0, is infinite. This is an alternative witness to the existential claim in PROOF.md, using integer marker sizes and a polynomial stage clock.

The actual probability law is measurable on every Borel boundary event, supported on the boundary of every infinite locally finite tree, consistent under conditioning on every descendant cone of positive mass, and equivariant under any rooted finite-child bijections; every legal child has strictly positive probability on a leafless tree. Almost surely it differs from the limit of actual normalized descendant population ratios and has upper/full-mass Hausdorff dimension log(5/2). Each measurable full-mass set has at least that dimension, while the actual boundary has exactly that dimension. No exact-dimensionality claim is made.

The key checked ingredients are the fresh terminal-branching law for actual stopped route selection, quantitative censored marker probability, actual product survival, global leakage bound, true entropy/cylinder estimates, transfer from positive-measure good rays to all full-mass sets via actual independent descendant trees, and nonuniformity via atomless actual population ratios versus the countable rational-valued local split.

Endpoints: [`IntrinsicHeavyFlow`](KiwiLean/S0012/IntrinsicHeavyFlow.lean), `heavy_positive_exact`, `heavy_positive_natural`, `heavy_distinct_with_counts`, `heavy_fullMassHausdorffDim`, and `heavy_positive_every_transition`.

## Finite-extra-power theorem

For every leafless Galton–Watson offspring probability with mean m>1 and finite moment of order 1+epsilon for some epsilon>0, and every measurable consistent probability flow M supported on the actual boundary, if M differs from the actual limit-uniform measure with positive tree probability, there is a deterministic d<log m such that almost surely M gives full mass to a Borel set of Hausdorff dimension at most d.

The formalized population moment bounds, normalized population limit, actual weighted spine, reverse-law occupation estimate, centered truncated contraction, all-offset avoidance, Hellinger affinity decay, and summable small-weight cover cost are checked without postulating the reference flow or a stationary law for M. The assumption of consistency permits zero cone masses. This matches the manuscript's full statement with the boundary ultrametric; no claim is made outside the finite-extra-power class.

Endpoint: [`SpineUniversalEndpoint`](KiwiLean/S0012/SpineUniversalEndpoint.lean), `finite_power_actual_uniform_dimension_drop`.

## Strict replay

Combined endpoint axiom audits: [`Ranked`](KiwiLean/S0012/Ranked.lean). The [replay script](replays/check-s0012.sh) checks the source hashes and rebuilds the exact topological module list from scratch with pinned Lean/mathlib dependencies; native checks were executed separately with the strict flags, and the [native receipts](replays/s0012-native-receipts.json) identify the exact checked sources and objects. See [source hashes](replays/s0012-source.sha256) and [endpoint audit](replays/s0012-endpoint-audit.log). The proof/novelty review and overlapping external discovery credit are independent of this formalization.
