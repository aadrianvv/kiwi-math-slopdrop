# Wave 9.6 scope: odd few-change-cycle Ramsey asymptotic

Status: ✅ `KiwiLean.Wave9_6.wave9_6_ranked_closure` proves the complete ranked asymptotic and passes the strict 30-module cold replay with 55 allowed-axiom reports.

## Ranked statement and Lean semantics

`ForcesCycle n N` says that every symmetric three-colouring of the complete graph on `Fin N` contains a simple cycle of order `n` with at most two cyclic colour changes. `fewChangeRamsey n` is the natural-number infimum of all forcing orders. The closure proves:

- for every `ξ > 0`, there is `n₀` such that every odd `n ≥ n₀` satisfies
  `(3*n-4)/2 < fewChangeRamsey n` and `(fewChangeRamsey n : ℝ) ≤ (3/2+ξ)*n`;
- along `n = 2*s+3`, `fewChangeRamsey n / n → 3/2`.

The lower bound uses an explicit three-colouring with no such odd cycle. The upper bound uses the proved eligible-matching theorem, simultaneous three-colour regularity, reduced odd walks, and embedding into actual host colourings. These are local Lean developments using mathlib's regularity infrastructure; no external matching result or computation is a premise.

## Ranked boundary

This is the leading asymptotic for odd cycle orders and at most two colour changes. It does not claim an exact finite Ramsey number, a uniform additive error, or the separate even-order problem.

## Verification

From `formalization/` run:

```bash
./replays/check-wave9-6-cold.sh
```

The replay checks all 30 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 55 reports use only `propext`, `Classical.choice`, and `Quot.sound`. The placeholder scanner removes nested Lean block comments and line comments before rejecting `sorry`, `admit`, `native_decide`, and custom axioms, avoiding false positives from ordinary English in documentation.
