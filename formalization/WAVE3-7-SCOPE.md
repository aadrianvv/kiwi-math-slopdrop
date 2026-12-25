# Wave 3.7 scope: every Ehrhart coefficient-period sequence

Status: ✅ `KiwiLean.Wave3_7.wave3_7_ranked_closure` proves the complete ranked statement and passes the strict 37-module cold replay with 97 allowed-axiom reports.

## Ranked statement and Lean semantics

For every positive `n` and every function `p : ℕ → ℕ` with `0 < p j` for all `j < n`, the closure constructs a set `K : Set (Fin n → ℝ)` satisfying:

- `Convex ℝ K`;
- `IsRationalPolytope K`;
- `(interior K).Nonempty`, so the polytope is full-dimensional;
- `HasPeriodSequence K n p`.

`HasPeriodSequence` supplies actual integer-indexed coefficient functions `c j : ℤ → ℚ` such that, at every positive natural dilation `k`,
```lean
((dilatedLattice k K).ncard : ℚ) =
  ∑ j ∈ Finset.range (n+1), (k : ℚ)^j * c j (k : ℤ).
```
The leading coefficient is a positive constant. For every `j ≤ n` and every natural `t`, nonnegative translation by `t` preserves `c j` exactly when `t` is divisible by `p j` for `j < n`, and by `1` for `j = n`. Thus the statement proves both the requested periods and their minimality, not merely the existence of some periodic presentation.

The rational-apex caps, wedge lifts, moment-matched packages, smooth-corner cuts, triangular prescription, convex grafting, and dimension-one segment are local Lean proofs. No external Brion theorem, published period-sequence theorem, or sanity computation is a premise.

## Ranked boundary

This realizes every tuple of positive lower-coefficient periods with leading period one by a full-dimensional convex rational polytope in every positive dimension. It does not classify all Ehrhart quasipolynomials or prescribe the coefficients' actual values; those are separate questions, with the scaled-fluctuation characterization treated by R001.

## Verification

From `formalization/` run:

```bash
bash replays/check-wave3-7-cold.sh
```

The replay checks all 37 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 97 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
