# Wave 4.5 scope: quantitative multicolored Sperner bounds

Status: ✅ `KiwiLean.Wave4_5.wave4_5_ranked_closure` proves the complete ranked asymptotic statement and passes the strict nine-module cold replay with 13 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages three obligations:

- `geometric_sperner_weighted_diameter` for an arbitrary finite geometric simplicial complex whose space is the actual homogeneous simplex region. For every basis/orientation chart, vertex embedding, barycentric labeling satisfying the Sperner nonzero-coordinate rule, nonnegative cell weights `δ`, outer diameter bound `D`, and `r ≤ d`, it proves
  ```lean
  o.volumeForm b / D^r ≤
    ∑ w ∈ (regionOrderedCells K hfin (d+1) e).filter
      (fun w => r < (colorSet (l (w 0)) (fun i : Fin d => l (w i.succ))).card),
        δ w ^ (d-r).
  ```
  The cell-distance and outer-label-distance bounds are explicit hypotheses about the actual Euclidean chart; no signed-facet or incidence certificate is assumed. The signed-volume ledger is derived from the simplicial complex.
- `sourceGrid_multicolor_lower_bound` for the actual normalized Section 6 lattice triangulation. For every positive `d,q`, every admissible labeling, and every `r ≤ d`, at least
  ```lean
  (Real.sqrt (d+1) / ((Real.sqrt 2)^r * (2*Real.sqrt (d+1))^(d-r))) * q^(d-r)
  ```
  top cells have more than `r` colors.
- `sourceGrid_firstColor_upper_bound` for the first-positive-coordinate labeling, proving at most `d.factorial * q^(d-r)` such cells. Thus the Section 6 grid has the matching `Θ(q^(d-r))` order.

With `d = k−1` and `r = j−1`, these are the ranked `Ω(q^(k−j))` arbitrary-mesh lower bound and matching Section 6 grid order. The grid construction uses actual cumulative-coordinate sorting, integer threshold rounding, common-face proofs, and exact simplex coverage.

## Ranked boundary

This does not determine the exact finite-`q` minimum or optimal leading constant. The separate general-mesh upper-bound observation requiring a uniform lower cell-volume bound is not needed for the concrete grid and is not claimed here.

## Verification

From `formalization/` run:

```bash
./replays/check-wave4-5-cold.sh
```

The replay checks all nine source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 13 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. External Python checks are sanity-only.
