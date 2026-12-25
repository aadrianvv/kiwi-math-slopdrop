# Wave 32.3 scope: sharp metric dimension of Johnson triples

Status: ✅ `KiwiLean.Wave32_3.wave32_3_ranked_closure` proves the complete ranked statement and passes the strict 20-module cold replay with 24 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages all three ranked conclusions:

- For every `n ≥ 6`,
  ```lean
  (8*(n-1)+12)/13 ≤ metricDimension n
  metricDimension n ≤ 8*(n/13) + 2*(n%13).
  ```
- For every positive `q`, `metricDimension (13*q) = 8*q`.
- The real ratio `metricDimension n / n` tends to `8/13` at `atTop`.

`johnsonTriples` is the actual simple graph on three-element finite subsets, with adjacency exactly when the intersection has cardinality two. Its distance is proved to be `3 - |A ∩ B|`. `metricDimension n` is the `sInf` of cardinalities of actual distance-resolving families, and `metricDimension_attained` proves that the minimum is attained. Thus the numerical theorem concerns the source's graph metric dimension, not an abstract covering number.

The lower bound uses the local collision analysis and weighted counting development. The upper bound constructs and glues actual resolving families, then pads them to every residue modulo 13.

## Modular kernel certificates

The former monolithic block certificate was split into a shared exposed module and four independent certificate modules. Every leaf sort, merge, strict-order check, and final word-enumeration equality is proved by `decide +kernel`:

- 26 points, triples: 2,600 codes in 63 certificate nodes;
- 26 points, sizes zero through two: 352 codes in seven nodes;
- 39 points, triples: 9,139 codes in 255 nodes;
- 39 points, sizes zero through two: 781 codes in 15 nodes.

The generator order matches Lean's reverse-lexicographic `List.sublistsLen`. Explicit original and sorted lists are checked against the actual computations, so no code or node can be omitted without breaking a hash or kernel proof. Separate Lean processes prevent the memory accumulation that caused the earlier exit-137 failures. The resulting `block6`, `block13`, `block26`, and `block39` theorems all use only the standard axioms.

## Ranked boundary

This proves the sharp `8/13` coefficient, both finite bounds for every `n ≥ 6`, and the exact value at every positive multiple of 13. The separately documented four-subset companion and optimal families at every nonmultiple are outside the ranked row. External Python/Z3 checks are sanity only and are not Lean premises.

## Verification

From `formalization/` run:

```bash
./replays/check-wave32-3-cold.sh
```

The replay checks all 20 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 24 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. Every large finite certificate uses `decide +kernel`, never `native_decide`.
