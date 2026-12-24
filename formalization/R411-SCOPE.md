# R411 · Karlin’s endpoint conjecture in high orders

[KarlinHigh](KiwiLean/R411/KarlinHigh.lean) proves the endpoint identity
in the [ranked statement](../results/analysis-probability-and-optimization/r411-karlin-endpoint/PROOF.md)
for real functions and every finite cap τ ≥ 2^(n−1) n! whenever either condition holds.

* n ≥ 256 and 38 ≤ k ≤ n−26.
* k ≥ 50 and n−k ≥ 50.

The theorem `KiwiLean.R411.karlin_high` proves that the supremum at 1 is
the greatest of the pointwise suprema on [−1, 1] and that the value at
−1 is the same. In particular every k from 38 to 230 is covered for n = 256.

## Statement audit

[JetClass](KiwiLean/R411/IntervalDilation.lean) uses real representatives
of class C^(n−1) on the real line. The absolute value bound of one and
the Lipschitz bound τ on the (n−1)st derivative are imposed on [−1, 1].
[pointSup](KiwiLean/R411/KarlinReduction.lean) is the supremum of the
absolute kth derivative at a fixed point over that class.

The [stationary comparison](KiwiLean/R411/StationaryReduction.lean)
handles points away from the endpoint. For the remaining interval,
[FrozenMaximizer](KiwiLean/R411/FrozenMaximizer.lean) and
[FrozenSeparation](KiwiLean/R411/FrozenSeparation.lean) give a maximizer
with a supporting functional. [SaturatedPieces](KiwiLean/R411/SaturatedPieces.lean)
and [KarlinHigh](KiwiLean/R411/KarlinHigh.lean) establish the required
alternation and finish the comparison.

This is partial coverage. Lower caps and orders outside the two displayed
ranges remain outside this theorem. The written proof uses a separate
[finite calculation](../results/analysis-probability-and-optimization/r411-karlin-endpoint/checks/karlin-finite.py)
for certain other orders. The Lean theorem uses no external certificate.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies, run

```bash
cd formalization
lake build KiwiLean.R411.KarlinHigh
lake env lean -j1 -DwarningAsError=true --error=hasSorry KiwiLean/R411/KarlinHigh.lean
lake env leanchecker --verbose KiwiLean.R411.KarlinHigh
```

The theorem reports only `propext`, `Classical.choice` and `Quot.sound`.
The [progress replay](replays/check-top50-progress.sh) accepts `R411` for
a wider check of the Karlin development.
