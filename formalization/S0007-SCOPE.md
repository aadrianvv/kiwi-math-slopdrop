# S0007: exact eventual Kemeny maximizer and stability

All four ranked manuscripts have been strictly verified, with only the three standard axioms.

## Exact eventual theorem

For a finite vertex type V and any actual starting vertex, maximize the simple-random-walk mean hitting time to an independent stationarity-distributed target over connected simple graphs on V. The formalized route proves for n=|V|≥10^40 every maximizing graph is a bare barbell; it does not assert this for smaller orders. The explicit cutoff is deliberately very coarse, not optimal. The exact two equal clique sizes are floor((n+1)/3), and the joining path has n−2 floor((n+1)/3)+1 edges. Finite attainment and actual graph isomorphism yield a single canonical extremizer, up to relabeling, and hence the exact iff for every candidate graph.

- Actual graph construction, heavy-component quotient spanning tree, best cut and two real dense cells, actual shortest path and omitted count.
- Edge forcing and canonical sealed cliques use the strict electrical edge-improvement formula in the original maximizing graph.
- Both switching comparisons build a true connected simple graph on the same vertex type. The scalar margins follow from actual degree mass, the original path and the actual omissions; no favorable margin is postulated.
- The balanced bare-barbell formula and finite integer comparison determine the exact sizes; the canonical graph is a literal SimpleGraph, not just equal cardinalities or an objective polynomial.

The strict shape endpoint is KiwiLean.S0007.sealed_corridor_spanning_bare; the final exact theorem file is KiwiLean/S0007/ExactMaximizer.lean. The exact maximizer iff and existence/uniqueness endpoints are in the same file.

## Other ranked manuscripts

- The attained maximum over connected simple graphs on Fin n has the Aldous–Fill asymptotic n³/54 + O(n^(5/2)), using the actual graph threshold estimate and same-order balanced comparator.
- Full sequence stability: for arbitrary varying finite vertex types with n→∞, the true normalized Kemeny constant tends to 1/54 if and only if there are disjoint actual vertex sets with normalized sizes and set distance tending to 1/3 and counts of missing unordered clique edges o(n²). The equivalent ordered lost-slot condition counts self-pairs too, which changes the defect by only O(n). This condition is not mere edit closeness (shortcuts matter).
- The geometric edit addendum uses an actual shortest connecting path, deletes o(n) omitted vertices, fills o(n²) missing clique edges, and deletes O(n) extraneous terminal attachment edges. The retained graph is an actual barbell up to isomorphism, with all three sizes/lengths asymptotic to n/3.

The complete source closure passes strict Lean, including a combined endpoint axiom audit. Replay using [check-s0007.sh](replays/check-s0007.sh) after preparing the pinned dependency cache; the [source checksums](replays/s0007-source.sha256), [module list](replays/s0007-modules.txt), and [endpoint audit transcript](replays/s0007-endpoint-audit.log) identify the exact checked sources. No claim is made of a smaller cutoff or all small orders.

Endpoints: [ExactMaximizer](KiwiLean/S0007/ExactMaximizer.lean), [AsymptoticMaximum](KiwiLean/S0007/AsymptoticMaximum.lean), [StabilityEquivalence](KiwiLean/S0007/StabilityEquivalence.lean), [StabilityMissingEdges](KiwiLean/S0007/StabilityMissingEdges.lean), [StabilityEdits](KiwiLean/S0007/StabilityEdits.lean).
