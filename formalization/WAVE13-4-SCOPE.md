# Wave 13.4 scope: algebraic series at finite pop-stack depth

Status: ✅ `KiwiLean.Wave13_4.wave13_4_ranked_closure` proves the complete ranked finite-depth statement and passes the strict eight-module cold replay with five allowed-axiom reports.

## Ranked statement and Lean semantics

For every positive ordinary depth `k`, the closure packages:

- `(sortableInversions k n).card = (acceptedWords k n).card` for every `n`, using the proved weight-preserving bijection between actual bounded-depth pop-stack-sortable inversion sequences and accepted finite-automaton walk words;
- `IsAlgebraic (RatFunc ℚ)` of the image of `sortableSeries k` in Laurent series;
- the explicit finite transfer-matrix formula for `sortableSeries k` using `actualTransfer k true` and the actual transition matrix;
- uniqueness of every matrix `E` satisfying the graded excursion equation, forcing `E = actualTransfer true`.

`sortableInversions` filters actual length-`n` lists by the inversion predicate and an executable pop-stack execution whose output is pairwise ordered. Thus the generating function counts the ranked objects directly, not only an abstract encoding. The automaton bijection, algebraicity, transfer formula, and uniqueness proof are local Lean theorems.

## Ranked boundary

This covers every fixed positive finite ordinary depth. It does not claim unlimited depth, generalized `(r,1)` stacks, or the separate explicit unlimited-depth series discussed in prior work.

## Verification

From `formalization/` run:

```bash
./replays/check-wave13-4-cold.sh
```

The replay checks all eight source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All five reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. External brute-force scripts remain sanity-only.
