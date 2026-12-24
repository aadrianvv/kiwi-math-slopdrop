# R411 · Karlin’s endpoint conjecture for large n

[KarlinAllOrders](KiwiLean/R411/KarlinAllOrders.lean) proves the endpoint identity
in the [ranked statement](../results/analysis-probability-and-optimization/r411-karlin-endpoint/PROOF.md)
for real functions and every finite cap τ ≥ 0 in the following two ranges.

* n ≥ 256 and 1 ≤ k < n.
* k ≥ 50 and n−k ≥ 50.

The theorem `KiwiLean.R411.karlin_all_orders` proves that the supremum at 1 is
the greatest of the pointwise suprema on [−1, 1] and that the value at
−1 is the same. [KarlinEdges](KiwiLean/R411/KarlinEdges.lean) covers the
orders through n−4 in the stated ranges.

[KarlinPenultimate](KiwiLean/R411/KarlinPenultimate.lean) proves both endpoint
identities for k = n−1, n ≥ 256 and every nonnegative cap. It uses a
[two-knot spline](KiwiLean/R411/TerminalSpline.lean) and a separate
[interior bound](KiwiLean/R411/TerminalInterior.lean).

[KarlinSecondLast](KiwiLean/R411/KarlinSecondLast.lean) covers k = n−2 for
the same n and caps using a [quadratic integral estimate](KiwiLean/R411/QuadraticMean.lean)
and [endpoint witnesses](KiwiLean/R411/SecondWitness.lean).

## Statement audit

[JetClass](KiwiLean/R411/IntervalDilation.lean) uses real representatives
of class C^(n−1) on the real line. The absolute value bound of one and
the Lipschitz bound τ on the (n−1)st derivative are imposed on [−1, 1].
[pointSup](KiwiLean/R411/KarlinReduction.lean) is the supremum of the
absolute kth derivative at a fixed point over that class.

For τ ≤ 2^(n−1) n! the [polynomial comparison](KiwiLean/R411/CapWitness.lean)
uses the larger of two endpoint values, from the degree n−1 Chebyshev
polynomial and a scaled degree n Chebyshev polynomial. The
[interpolation bound](KiwiLean/R411/CapInterpolation.lean) keeps track
of the reduced cap.

For k = 1 or 2 the [stationary bound](KiwiLean/R411/EdgeStationary.lean)
uses a [shifted comparison](KiwiLean/R411/ShiftedSlope.lean) for the first
derivative and a [central estimate](KiwiLean/R411/EdgeCentral.lean) for both.

For 3 ≤ k ≤ 37 the [low-order comparison](KiwiLean/R411/KarlinLow.lean)
uses a bound obtained by dilation to a nearby Chebyshev node.

For k ≥ 38 the [stationary comparison](KiwiLean/R411/StationaryReduction.lean)
handles points away from the endpoint. For the remaining interval,
[FrozenMaximizer](KiwiLean/R411/FrozenMaximizer.lean) and
[FrozenSeparation](KiwiLean/R411/FrozenSeparation.lean) give a maximizer
with a supporting functional. [SaturatedPieces](KiwiLean/R411/SaturatedPieces.lean)
and [KarlinHigh](KiwiLean/R411/KarlinHigh.lean) establish the required
alternation and finish the comparison.

At order n−3, [the trapezoid estimate](KiwiLean/R411/TerminalTrapezoid.lean)
controls the [interior](KiwiLean/R411/ThirdInterior.lean), while a
[refined barrier](KiwiLean/R411/ThirdBarrier.lean) handles points near
the endpoint. [KarlinAllOrders](KiwiLean/R411/KarlinAllOrders.lean)
combines both regimes and all orders.

[KarlinFirstQuarter](KiwiLean/R411/KarlinFirstQuarter.lean) adds every
order with n ≥ 100 and 1 ≤ k ≤ n/4 for every nonnegative cap. The
[first three orders](KiwiLean/R411/KarlinNarrow.lean) use separate
stationary comparisons. Orders [4 through 30](KiwiLean/R411/KarlinQuarter.lean)
and [31 through 49](KiwiLean/R411/QuarterDecay.lean) use the fractional
test with different bounds on the decay.

[KarlinHalf](KiwiLean/R411/KarlinHalf.lean) extends the comparison through
the first half of the orders when n ≥ 100. Combining it with the middle
orders gives `karlin_through_n_minus_fifty` for every 1 ≤ k ≤ n−50 in
this range.

[KarlinBackward](KiwiLean/R411/KarlinBackward.lean) treats the upper half
by measuring the distance n−k from the last order. It extends the range
through n−26 for n ≥ 100.

[KarlinShort](KiwiLean/R411/KarlinShort.lean) extends this through n−5 for
n ≥ 100, for every cap. The central interval and near-endpoint bounds
also give k = n−4 when the cap is at least the Chebyshev threshold.

For 2 ≤ n < 256 the combined results cover 26,910 of 32,385 pairs
(n,k) for every nonnegative cap. The remaining cases for these theorems
are 2 ≤ n < 100 and the last four derivative orders for 100 ≤ n < 256.
The written proof uses a separate
[finite calculation](../results/analysis-probability-and-optimization/r411-karlin-endpoint/checks/karlin-finite.py)
for certain other orders. The Lean theorem uses no external certificate.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies, run

```bash
cd formalization
lake build KiwiLean.R411.KarlinShort
lake env lean -j1 -DwarningAsError=true --error=hasSorry KiwiLean/R411/KarlinAllOrders.lean
lake env lean -j1 -DwarningAsError=true --error=hasSorry KiwiLean/R411/KarlinBackward.lean
lake env lean -j1 -DwarningAsError=true --error=hasSorry KiwiLean/R411/KarlinShort.lean
lake env leanchecker --verbose KiwiLean.R411.KarlinAllOrders KiwiLean.R411.KarlinBackward KiwiLean.R411.KarlinShort
```

The theorem reports only `propext`, `Classical.choice` and `Quot.sound`.
The [progress replay](replays/check-top50-progress.sh) accepts `R411` for
a wider check of the Karlin development.
