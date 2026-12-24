# Wave 36.5 scope: optimal Euclidean distortion of the permutohedron

Status: ✅ `KiwiLean.Wave36_5Closure.wave36_5_ranked_closure` proves the complete ranked statement and passes the strict thirteen-module cold replay with 66 allowed-axiom reports.

## Ranked statement and index convention

The ranked row is MO467768 Q1: for every `N ≥ 2`, the standard permutohedron is the unique optimal Euclidean embedding of the adjacent-transposition Cayley graph up to similarity, with exact distortion

```text
sqrt (3 * N * (N - 1) / (2 * (N + 1))).
```

Lean's `P n` is `Equiv.Perm (Fin (n+1))`, so it has `N = n+1` labels. The final theorem takes `N n : ℕ`, `2 ≤ N`, and `N = n+1`; `rankedTarget_eq_target` proves that `rankedTarget N` is exactly the existing `target n`. There is no index mismatch or restricted small-dimensional case.

`swapGraph n` is the actual graph whose edges are right multiplication by `adjSwap j`, and its `SimpleGraph.dist` is the graph metric. `orbit` has coordinates given by the inverse permutation, and `normalized` is its positive `1/sqrt 2` rescaling. Thus the attainment theorem concerns the standard permutohedron up to the similarity allowed by the ranked statement. `centeredOrbit` is the corresponding centered orbit in the sum-zero hyperplane `plane n`.

## Literal distortion semantics

`Wave36_5Closure.lean` defines the two finite suprema using `Finset.sup'` over ordered pairs:

```text
expansion f    = max pq, ‖f q - f p‖ / dist p q
contraction f  = max pq, dist p q / ‖f q - f p‖
distortion f   = expansion f * contraction f.
```

The pair function returns zero on the diagonal. For the injective embeddings in the ranked domain and `N ≥ 2`, all off-diagonal ratios are nonnegative and at least one off-diagonal pair exists, so including diagonal zero does not change either maximum. This is exactly the manuscript's product of the two maxima over distinct pairs. Noninjective maps are outside that domain; every universal lower-bound and optimal-classification quantifier explicitly assumes `Function.Injective f`, so Lean's division-by-zero convention cannot turn a noninjective map into a ranked counterexample.

The final `wave36_5_ranked_closure` packages:

1. injectivity of the normalized standard orbit;
2. its exact distortion `rankedTarget N`;
3. the lower bound `rankedTarget N ≤ distortion f` for every injective `f` into every real inner-product space, with no dimension restriction; and
4. for every such injective `f`, distortion equals `rankedTarget N` iff there are a translation `t`, a positive scale `s`, and a linear isometry `Φ : plane n →ₗᵢ[ℝ] E` such that `f p = t + s • Φ (centeredOrbit p)` for every `p`.

This proves both the minimum value and the complete uniqueness-up-to-similarity assertion. The converse direction is proved, not just the rigidity of maps already known to be optimal.

## Local mathematical inputs

The inversion inequality and its reversal equality case are proved in `Wave36_5Inversions.lean`. The weighted interchange Poincaré inequality and its linear rigidity case are proved by the local induction in `Wave36_5Induction.lean`, extended to arbitrary real inner-product spaces in `Wave36_5Hilbert.lean`. Neither Durbin–Stuart nor Caputo–Liggett–Richthammer is an unstated Lean premise. The new wrapper rescalings use the actual expansion and contraction suprema, and the standard-orbit contraction witness uses the proved reversal equality case.

## Ranked boundary

The separate suggestions in MO467768 about other polytopes are outside this row and are not claimed. No external computation, native decision procedure, compactness assumption, or published spectral theorem is used as a premise.

## Verification

From `formalization/` run:

```bash
./replays/check-wave36-5.sh
```

The replay checks all source hashes and rebuilds thirteen local modules sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires the critical inversion, Poincaré, lower-bound, similarity, attainment, and final-closure axiom reports; rejects `sorry`, `admit`, `native_decide`, and custom axioms; and confirms that all 66 reports use only `propext`, `Classical.choice`, and `Quot.sound`. No ranked obligation remains.
