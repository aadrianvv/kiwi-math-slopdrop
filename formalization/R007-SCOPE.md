# R007 · Graphical partitions and dominance

## Checked exponents

[StationaryExponent](KiwiLean/R007/StationaryExponent.lean) proves
`KiwiLean.R007.stationary_exponent` with no hypotheses. Write p(n) for
the probability that a uniformly chosen partition of n is graphical,
and q(n) for the probability of dominance against its conjugate. Then

* −log p(2n) / log(2n) tends to θ/2.
* −log q(n) / log n tends to θ/2.

Here 0 < θ ≤ 1/2. [StationaryUpper](KiwiLean/R007/StationaryUpper.lean)
specifies θ by survival of the stationary Gaussian process with covariance
(1 + |t|/2) exp(−|t|/2), using a dense rational grid. For the Gaussian
survival probability the theorem also gives a finite positive limiting
prefactor D after rescaling by exp(θt).

The graphical conclusion is the first logarithmic rate in the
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

## Remaining scope

[TwinRate](KiwiLean/R007/TwinRate.lean) proves that n^σ times the
comparison probability tends to zero for every σ < θ, for both ordered
dominance and comparability of independent partitions. The matching
lower estimate is still open in Lean. The positive
[leading constants](../results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/equivalent.md)
for the partition probabilities require further work. D above concerns
the Gaussian process only.

## Replay

From the repository root with the pinned toolchain, run

```bash
bash formalization/replays/check-top50-progress.sh R007
```

The exponent theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
