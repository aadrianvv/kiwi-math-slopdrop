# R007 · Graphical partitions and dominance

## Checked exponents

[DominanceExponent](KiwiLean/R007/DominanceExponent.lean) proves
`KiwiLean.R007.dominance_exponent` with no hypotheses. Write p(n) for
the probability that a uniformly chosen partition of n is graphical,
and q(n) for the probability of dominance against its conjugate. For two
independent uniform partitions of n, let u(n) be the probability of
dominance in a specified direction and r(n) the probability of
comparability.

* −log p(2n) / log(2n) tends to θ/2.
* −log q(n) / log n tends to θ/2.
* −log u(n) / log n and −log r(n) / log n both tend to θ.

Here 0 < θ ≤ 1/2. [StationaryUpper](KiwiLean/R007/StationaryUpper.lean)
specifies θ by survival of the stationary Gaussian process with covariance
(1 + |t|/2) exp(−|t|/2), using a dense rational grid. For the Gaussian
survival probability the theorem also gives a finite positive limiting
prefactor D after rescaling by exp(θt).

The graphical and comparability conclusions give the rates in the
[exponent theorem](../results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/PROOF.md).
The even argument is essential because the sum of graph degrees is even.
Replacing log(2n) by log n leaves the limit unchanged.

## Proof

[StationaryUpper](KiwiLean/R007/StationaryUpper.lean) gives the upper
bound at every power below θ/2. For the other direction,
[LowSurvivalLower](KiwiLean/R007/LowSurvivalLower.lean) establishes a positive
margin at the end of the low cuts. [JointBallot](KiwiLean/R007/JointBallot.lean)
uses exchanges preserving the exact size to control both the later cuts
and the final slope. [ReserveTransfer](KiwiLean/R007/ReserveTransfer.lean)
passes to uniform partitions and [StartPrice](KiwiLean/R007/StartPrice.lean)
shows that the resulting bound suffices at every power above θ/2.

[TwinRate](KiwiLean/R007/TwinRate.lean) proves that n^σ times the
comparison probability tends to zero for every σ < θ, for both ordered
dominance and comparability of independent partitions. The matching
lower estimate uses [MiddleCost](KiwiLean/R007/MiddleCost.lean)
to enforce margins in dyadic blocks and
[MiddleProduct](KiwiLean/R007/MiddleProduct.lean) to complete both
partitions at the prescribed size. [MiddlePrice](KiwiLean/R007/MiddlePrice.lean)
controls the cost of the blocks.

## Remaining scope

The positive
[leading constants](../results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/equivalent.md)
for the partition probabilities require further work. D above concerns
the Gaussian process only.

## Replay

From the repository root with the pinned toolchain, run

```bash
bash formalization/replays/check-top50-progress.sh R007
```

The exponent theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
