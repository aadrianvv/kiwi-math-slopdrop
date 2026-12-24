# R411 · Karlin’s endpoint conjecture

[karlin_interval](KiwiLean/R411/KarlinInterval.lean) proves the
[ranked statement](../results/analysis-probability-and-optimization/r411-karlin-endpoint/PROOF.md)
for all integers 1 ≤ k < n and all finite real caps τ ≥ 0.
The supremum of the absolute kth derivative over the class of admissible
functions has its greatest value at 1 and takes that same value at −1.

## Statement audit

[IntervalJetClass](KiwiLean/R411/IntervalJets.lean) uses the manuscript’s
real C^(n−1,1) representatives on [−1, 1]. It imposes |f| ≤ 1 and a
Lipschitz bound τ on the (n−1)st derivative. The derivatives are taken
within the interval, including at the endpoints. This formulation uses
the representative convention directly, without developing a separate
theory of weak derivatives.

The extension lemma constructs a C^(n−1) function on the real line by
successively integrating continuous extensions. Its derivatives agree
with the interval derivatives through order n−1. This identifies the
admissible values and their least upper bounds pointwise, so the global
representative [theorem](KiwiLean/R411/Karlin.lean) applies on the closed
interval.

## Proof by ranges

The following cases supply the first part of the proof.

* [All orders](KiwiLean/R411/KarlinSixteen.lean) for 2 ≤ n ≤ 16 and 1 ≤ k < n.
* [All orders](KiwiLean/R411/KarlinHundred.lean) for n ≥ 100 and 1 ≤ k < n.
* [The order k = n−1](KiwiLean/R411/KarlinPenultimateAll.lean) for every n ≥ 2.
* [The order k = n−2](KiwiLean/R411/KarlinSecondLastAll.lean) for every n ≥ 3.
* [The order k = n−3](KiwiLean/R411/KarlinThirdAll.lean) for every n ≥ 4.

These theorems prove that the supremum at 1 is the greatest of the
pointwise suprema on [−1, 1] and that the value at −1 is the same.

For k = n−1 the [shifted Taylor splice](KiwiLean/R411/ShiftedSplice.lean)
reduces the oscillation cost by subtracting a constant. The
[interior comparison](KiwiLean/R411/MiddlePenultimate.lean) and
[test functions](KiwiLean/R411/TerminalTest.lean) then work down to n = 2.
For k = n−2 the [stationary estimate](KiwiLean/R411/SecondHalf.lean)
keeps the distance dependence in the quadratic bound. This gives
a cutoff at one half for every n ≥ 3. [SecondLimit](KiwiLean/R411/SecondLimit.lean)
handles the cap comparison at the common threshold.

## Comparison estimates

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
combines both regimes and all orders for n ≥ 256.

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

[KarlinHundred](KiwiLean/R411/KarlinHundred.lean) adds the remaining four
orders for n ≥ 100. The [stationary quadrature](KiwiLean/R411/TerminalQuadrature.lean)
cancels the cubic coefficient in the integral estimate.

For the third-last order [ThirdData](KiwiLean/R411/ThirdData.lean)
checks 83 sets of rational inequalities in the kernel, one per n from 17
to 99. [ThirdNumeric](KiwiLean/R411/ThirdNumeric.lean) converts the rounded
barrier sum to a real bound. [KarlinThird](KiwiLean/R411/KarlinThird.lean)
combines it with the stationary and endpoint comparisons. For n from 4
through 16 [ThirdSmallData](KiwiLean/R411/ThirdSmallData.lean) checks a
second set of comparisons, with a [quartic argument](KiwiLean/R411/QuarticComparison.lean)
at n = 4.

[Stationary comparison](KiwiLean/R411/RationalStationary.lean) and the
[interval certificate](KiwiLean/R411/WindowSound.lean) bound interior
maxima by rational Chebyshev comparisons on overlapping intervals.
[WindowComparison](KiwiLean/R411/WindowComparison.lean) handles both
cap ranges. The [small cases](KiwiLean/R411/TinyTest.lean) and
[orders through sixteen](KiwiLean/R411/WindowData.lean) supply the data.

## Completing the middle range

The remaining 4,482 pairs have 17 ≤ n < 100 and 1 ≤ k ≤ n−4.
[KarlinBelow](KiwiLean/R411/KarlinBelow.lean) covers every cap up to
and including 2^(n−1) n!. The [grid](KiwiLean/R411/GridData.lean)
certifies overlapping comparison intervals. For an ordinary row (a,b)
put y = a/1000 and s = b/10000. The map t ↦ x + (t−y)/s sends the
unit interval [−1, 1] into itself for (1+y)/s−1 ≤ x ≤ 1−(1−y)/s.
[IntegerWindows](KiwiLean/R411/IntegerWindows.lean) checks the rational
comparisons using integer arithmetic.

Above the threshold the [endpoint tests](KiwiLean/R411/ScoreWitness.lean)
supply lower bounds for each pair. The [sine bounds](KiwiLean/R411/ScoreSine.lean)
and [soundness proof](KiwiLean/R411/ScoreSound.lean) justify the numerical
inequalities. The [interval data](KiwiLean/R411/IntervalData.lean) and
[high-cap comparison](KiwiLean/R411/HighDominance.lean) then give the
pointwise upper bounds. Lean checks the finite tables in the kernel.
Replaying the proof does not require the manuscript’s Python calculation.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies, run

```bash
cd formalization
lake build KiwiLean.R411.KarlinInterval
lake env lean -j1 -DwarningAsError=true --error=hasSorry KiwiLean/R411/KarlinInterval.lean
lake env leanchecker --verbose KiwiLean.R411.KarlinInterval KiwiLean.R411.Karlin
```

These theorems report only `propext`, `Classical.choice` and `Quot.sound`.
The [progress replay](replays/check-top50-progress.sh) accepts `R411` for
a wider check of the Karlin development.
