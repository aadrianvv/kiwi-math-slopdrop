# Wave 45.3: positions of the unique Erdős–Szekeres subsequence

Status: ✅ `KiwiLean.Wave45_3.wave45_3_ranked_closure` proves the complete ranked statement and passes the strict seven-module cold replay with 15 allowed-axiom reports.

## Ranked statement and Lean semantics

[MathOverflow 91959](https://mathoverflow.net/q/91959) asks how many position sets can form the unique monotone subsequence of length `n+1` in a permutation of length `n²+1`, and for an exact counting method. For every positive `n`, the closure packages:

- `monotone_position_characterization`: an order embedding `e : Fin (n+1) ↪o Fin (n*n+1)` satisfies `UniqueMonotoneAt e` iff some column `c : Fin n` satisfies all the explicit `Bounds c e` inequalities.
- `count_unique_positions`: the exact cardinality of the subtype of realizable position embeddings, expressed as diagonal DP counts minus consecutive overlaps.
- `countRolling_correct`: the executable rolling-prefix evaluator returns that exact cardinality.
- `countArithmetic_quartic`: the associated scalar-arithmetic cost is at most `47*n^4`.

An order embedding is the literal sorted tuple of a position subset, so the cardinality counts position sets rather than realizing permutations. `UniqueMonotoneAt` requires an actual permutation for which `e` is increasing or decreasing and every increasing-or-decreasing embedding of length `n+1` equals `e`; thus a second subsequence of either orientation is excluded. The iff includes both necessity via ending ranks and sufficiency via the explicit realizing permutation.

The DP correctness theorem `dp_correct` proves that the prefix recurrence counts the required bounded weakly increasing gap sequences. `fset_eq_dp` transfers that count to the actual finite position sets. The runtime bound concerns unit-cost scalar arithmetic on bounds and counts, not bit operations, comparisons, control, allocation, machine time, or peak space.

## Ranked boundary

The rectangular extension and asymptotic density companion are outside this ranked row and are not claimed. No external certificate, finite sample, or published enumeration theorem is a premise. The separate Python replay is sanity-only and is not used by the Lean proof.

## Verification

From `formalization/` run:

```bash
./replays/check-wave45-3-unique-positions.sh
```

The replay checks source hashes and rebuilds all five support modules, `Wave45_3UniquePositions.lean`, and `Wave45_3Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 15 reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected.
