# Wave 14.4 scope: Novik–Zheng Λ-sphere polytopality

Status: ✅ `KiwiLean.Wave14_4.wave14_4_ranked_closure` proves the complete ranked classification and passes the strict 22-module cold replay with 40 allowed-axiom reports.

## Ranked statement and Lean semantics

For every `d n : ℕ` with `3 ≤ d` and `d+1 ≤ n`, the closure proves

```lean
ConvexBoundaryRealization (d+1) (lambdaFacets d n) ↔ n = d+1
```

and, whenever `d+2 ≤ n`, it separately proves

```lean
¬ AffineFacetRealization (d+1) (lambdaFacets d n)
```

`lambdaFacets d n` is the actual facet family obtained from the Novik–Zheng Δ construction by the prescribed link. `ConvexBoundaryRealization` requires an injective labelled convex-hull realization with full affine span, exactly the labelled extreme points, every listed simplex facet exposed and proper, and every proper exposed face contained in a listed facet hull. `AffineFacetRealization` requires affine-independent facet coordinates and a strictly exposing supporting hyperplane for every listed facet. Thus the second result is a genuine geometric obstruction, not merely a failure of one certificate format.

The initial cross-polytope realization is constructed locally. Later members are excluded by the two finite Plücker/sign certificates and the proved face-link descent. Retention and link identities are Lean theorems; the large finite sign checks use `decide +kernel`. The external JSON/Python certificate replay is historical sanity, not a premise.

## Ranked boundary

This addresses the stated Novik–Zheng Λ family for `d ≥ 3`. It does not claim the distinct Δ family, other centrally symmetric sphere constructions, or a classification outside the ranked parameter range.

## Verification

From `formalization/` run:

```bash
./replays/check-wave14-4-cold.sh
```

The replay checks all 22 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 40 reports use only `propext`, `Classical.choice`, and `Quot.sound`; the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
