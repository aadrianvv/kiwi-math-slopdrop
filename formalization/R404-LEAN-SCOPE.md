# R404: near-critical cluster-size profile

These are checked parts of [§5 of the manuscript](../results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md#5-local-limits-in-the-window).

- [Dyadic shell bound](KiwiLean/R404/DyadicLocalBound.lean) proves the
  passage from the shell envelopes (9) to the local estimate (10),
  with an explicit constant and a separate last-shell contribution.
  The percolation shell envelopes are explicit inputs.
- [Grid differences](KiwiLean/R404/GridDifferences.lean) checks exact
  telescoping for the scaled forward differences at fixed parameter
  and the grid Lipschitz bound supplied by a bound on the next difference.

The source does not prove the percolation inputs, the limiting density
or the full ranked claim. There are no added axioms or placeholder proofs.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R404.DyadicLocalBound:olean +KiwiLean.R404.GridDifferences:olean
```

[Affine grid cells](KiwiLean/R404/GridCells.lean) glue at their shared
endpoints and have slope equal to the next grid difference.
[Grid Taylor estimates](KiwiLean/R404/GridTaylor.lean) bound the
remainder in both directions. The
[floored-volume-grid theorem](KiwiLean/R404/FlooredVolumeGrid.lean)
then identifies the next limit as the derivative, using the actual
index `floor(M v)`, divergence of `M`, the respective nodal limits, and
a uniform bound two orders higher. No differentiability or convergence
of a derivative is inserted as a hypothesis. This does not yet obtain
the nodal limits from percolation or identify the zeroth limit as the
density of the limiting measure.

Replay the derivative step with
`lake build +KiwiLean.R404.GridCells:olean +KiwiLean.R404.FlooredVolumeGrid:olean`.

[The floored-grid modulus](KiwiLean/R404/FlooredModulus.lean) also bounds increments uniformly up to the mesh error.
