# R007 · Graphical partitions and dominance

## Leading constants

[PartitionConstants](KiwiLean/R007/PartitionConstants.lean) proves
`KiwiLean.R007.partition_equivalents` without hypotheses. It gives
the [ranked equivalents](../results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/equivalent.md)
with finite positive constants G and C and a common persistence exponent θ.

| Probability | Equivalent | Sizes |
| --- | --- | --- |
| p(n), a uniform partition is graphical | G n^(−θ/2) | even n |
| q(n), its conjugate dominates it | G n^(−θ/2) | all n |
| r(n), two independent uniform partitions are comparable | C n^(−θ) | all n |
| u(n), the first dominates the second | (C/2) n^(−θ) | all n |

In particular r(2n)/p(2n)² tends to C/G² and p(2n)/q(2n) tends to 1.
The constants are implicit. [NormalizedEndpoints](KiwiLean/R007/NormalizedEndpoints.lean)
uses the uniform law on `Nat.Partition n`, with graph realizability
defined in [DiagramDegrees](KiwiLean/R007/DiagramDegrees.lean).
[PairComparison](KiwiLean/R007/PairComparison.lean) compares both
directions of dominance under the product law.
[TieEquivalent](KiwiLean/R007/TieEquivalent.lean) makes the diagonal
collision negligible at the scale of the main term.

## From survival to the joint constant

[CuspPath](KiwiLean/R007/CuspPath.lean) constructs a continuous centered
Gaussian process of covariance (1 + |t|/2) exp(−|t|/2). For any such
process, S(T) denotes its probability of remaining nonnegative on [0,T].
The theorem identifies θ with the infimum of −log S(T)/T over T > 0,
proves 0 < θ ≤ 1/2, and gives a positive limit for exp(θT) S(T).

The last joint limit uses a finite measure on three coordinates of the
first quarter of the two arrays. These record the cut tolerance and
the two centered areas.

1. [ExactRawOrthantLimit](KiwiLean/R007/ExactRawOrthantLimit.lean)
   proves convergence for every fixed choice of lower thresholds on
   the slope, area sum and area difference.
2. [ExactQuarterMassCap](KiwiLean/R007/ExactQuarterMassCap.lean) bounds
   the mass after exponential damping and controls the negative slope tail.
   On each remaining range of slopes, [ExactRawTails](KiwiLean/R007/ExactRawTails.lean)
   controls the area sum and the positive terminal contrast. The last cut
   then bounds both centered areas and the positive slope in
   [ExactReflectedBox](KiwiLean/R007/ExactReflectedBox.lean).
3. [ExactWeightedTight](KiwiLean/R007/ExactWeightedTight.lean) establishes
   tightness. [ExactWeakOrthants](KiwiLean/R007/ExactWeakOrthants.lean)
   identifies the weak limit, and
   [ExactRankedQuarterLimit](KiwiLean/R007/ExactRankedQuarterLimit.lean)
   transfers it to the probabilities at fixed size.

## Replay

Run the following command at the repository root with the pinned Lean toolchain.

```bash
bash formalization/replays/check-r007.sh
```

The [module list](replays/r007-modules.txt) includes all 1,158 local
dependencies and the entry point, counted together. The final theorem
uses only `propext`, `Classical.choice` and `Quot.sound`.
