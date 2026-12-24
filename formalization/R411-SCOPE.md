# R411 · Karlin’s endpoint conjecture for large n

[KarlinLarge](KiwiLean/R411/KarlinLarge.lean) proves the endpoint identity
in the [ranked statement](../results/analysis-probability-and-optimization/r411-karlin-endpoint/PROOF.md)
for real functions and every finite cap τ ≥ 2^(n−1) n! whenever either condition holds.

* n ≥ 256 and 3 ≤ k ≤ n−4.
* k ≥ 50 and n−k ≥ 50.

The theorem `KiwiLean.R411.karlin_large` proves that the supremum at 1 is
the greatest of the pointwise suprema on [−1, 1] and that the value at
−1 is the same. In particular every k from 3 to 252 is covered for n = 256.

[KarlinLowCaps](KiwiLean/R411/KarlinLowCaps.lean) proves both conclusions for
**every τ ≥ 0** when n ≥ 256 and 3 ≤ k ≤ 37. The proof uses a lower-degree
Chebyshev polynomial for the smaller caps.

## Statement audit

[JetClass](KiwiLean/R411/IntervalDilation.lean) uses real representatives
of class C^(n−1) on the real line. The absolute value bound of one and
the Lipschitz bound τ on the (n−1)st derivative are imposed on [−1, 1].
[pointSup](KiwiLean/R411/KarlinReduction.lean) is the supremum of the
absolute kth derivative at a fixed point over that class.

For k ≤ 37 the [low-order comparison](KiwiLean/R411/KarlinLow.lean)
uses a bound obtained by dilation to a nearby Chebyshev node.

For k ≥ 38 the [stationary comparison](KiwiLean/R411/StationaryReduction.lean)
handles points away from the endpoint. For the remaining interval,
[FrozenMaximizer](KiwiLean/R411/FrozenMaximizer.lean) and
[FrozenSeparation](KiwiLean/R411/FrozenSeparation.lean) give a maximizer
with a supporting functional. [SaturatedPieces](KiwiLean/R411/SaturatedPieces.lean)
and [KarlinHigh](KiwiLean/R411/KarlinHigh.lean) establish the required
alternation and finish the comparison.

This is partial coverage. The remaining orders and the smaller caps for k ≥ 38
are outside these theorems. The written proof uses a separate
[finite calculation](../results/analysis-probability-and-optimization/r411-karlin-endpoint/checks/karlin-finite.py)
for certain other orders. The Lean theorem uses no external certificate.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies, run

```bash
cd formalization
lake build KiwiLean.R411.KarlinLarge KiwiLean.R411.KarlinLowCaps
lake env lean -j1 -DwarningAsError=true --error=hasSorry KiwiLean/R411/KarlinLarge.lean
lake env lean -j1 -DwarningAsError=true --error=hasSorry KiwiLean/R411/KarlinLowCaps.lean
lake env leanchecker --verbose KiwiLean.R411.KarlinLarge KiwiLean.R411.KarlinLowCaps
```

The theorem reports only `propext`, `Classical.choice` and `Quot.sound`.
The [progress replay](replays/check-top50-progress.sh) accepts `R411` for
a wider check of the Karlin development.
