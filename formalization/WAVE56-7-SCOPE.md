# Wave 56.7 scope: real-rooted `(n−4)`-stack-sortable descent polynomials

Status: ✅ `KiwiLean.Wave56_7.west_diagonal_verified` proves the complete ranked statement and passes the strict 177-module cold replay with 175 allowed-axiom reports.

## Ranked statement and Lean semantics

The packaged theorem proves

```lean
westDescentPoly 4 0 = 1 ∧
  ∀ n ≥ 5, DistinctNegativeRoots (westDescentPoly n (n - 4)) (n - 1).
```

`westDescentPoly` is the actual sum of `X ^ westDescents w` over permutation words on `{1,…,n}` that reach the identity after exactly the specified number of iterations of `westStackSort`. The sorting pass recursively splits at the largest letter, sorts both sides, and appends that letter; descents are adjacent strict decreases in the original word.

For every `n ≥ 5`, `DistinctNegativeRoots` proves all of the following for the actual polynomial:

- it is nonzero;
- its `natDegree` is exactly `n−1`;
- its real root multiset has cardinality exactly `n−1`;
- that multiset has no duplicates; and
- every root is strictly negative.

Thus the polynomial is real-rooted with `n−1` distinct negative zeros, including the full-degree and simplicity obligations, rather than merely possessing some negative roots. The separate base conjunct proves `W_{4,0}=1`.

The older development isolated `ZhangKitaevFormula` as a hypothesis. The ranked closure eliminates that premise: `zhangKitaevFormula_verified` proves the coefficient identity for the actual West descent and Eulerian polynomials using the recursively defined sorting map, exact weighted-profile classification and tally, generating-function extraction, and small-case chunks. `west_diagonal_verified` then combines this proved identity with the finite root certificates and the large-`n` analytic sign/interlacing argument. No published formula, external enumeration, Python certificate, or native computation is a premise.

## Ranked boundary

This covers the base value and the full `t=n−4` diagonal for every `n≥5`. It does not claim the full two-parameter Bóna conjecture or the distinct prior `n−2` and `n−3` diagonals.

## Verification

From `formalization/` run:

```bash
./replays/check-wave56-7-cold.sh
```

The replay checks all 177 source hashes and rebuilds the complete local import closure from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires axiom reports for both `zhangKitaevFormula_verified` and `west_diagonal_verified`. All 175 reports use only `propext`, `Classical.choice`, and `Quot.sound` (some computational lemmas use fewer); nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms throughout the closure.
