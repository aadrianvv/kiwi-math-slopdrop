# R007: sharp order for two actual fixed-size partition probabilities

Let `C(n)` be the probability that a uniformly sampled partition of n is dominated by its conjugate, with the orientation fixed by `conjugateProbability` in the formalization; let `G(2n)` be the probability that a uniformly sampled partition of 2n is a graphical degree sequence. There is a common θ > 0, the positive persistence exponent of the killed Gaussian reference, such that

    C(n)     = Θ(n^(-θ/2))       as n → ∞ through all integers,
    G(2n)    = Θ((2n)^(-θ/2))    as n → ∞.

Here Θ means that each probability multiplied by the indicated positive power is eventually bounded above and below by finite strictly positive constants. It is not a statement that either normalized sequence has a limit.

## Formal endpoints

- [ExactOriginalPartitionOrder.lean](KiwiLean/R007/ExactOriginalPartitionOrder.lean): `PartitionSmooth.fixed_size_order_at_actual_rate` takes the literal hard-reference equivalent at a given rate and returns the two true fixed-size order results. `PartitionSmooth.genuine_fixed_size_positive_order` supplies a positive such rate internally. Both cases retain their original uniform laws.
- [ExactOriginalPartitionFloor.lean](KiwiLean/R007/ExactOriginalPartitionFloor.lean): the lower bounds also have an independent derivation using only the actual ordinary Gibbs lower floor, with no ordinary upper estimate.
- [OrdinaryGibbsPowerOrder.lean](KiwiLean/R007/OrdinaryGibbsPowerOrder.lean) puts the original finite-geometric all-cut probabilities between two multiples of the *same* finite hard-reference probability. The resulting bounds on `(d+1)^θ signPrice` hold uniformly in the physical temperature whenever `d` is large and `d ≤ M`.

## Why exact integer conditioning costs no extra logarithms

At the saddle temperature `M` proportional to `√n`, the two-adjacent-bin local law gives the actual conditional size likelihood after all the original sign tests. On every fixed proportional neighborhood of the central Durfee side, its average divided by the ordinary sign probability converges to twice the unconditioned local area price ([ExactRelativeSideMixture.lean](KiwiLean/R007/ExactRelativeSideMixture.lean)). This is a relative estimate for the rare sign event, not an absolute approximation subsequently divided by a vanishing probability. The contribution away from the neighborhood is exponentially negligible.

[ExactPooledOrderTransfer.lean](KiwiLean/R007/ExactPooledOrderTransfer.lean) combines that average with the two-sided ordinary estimates. [ExactPhysicalOrderUnpool.lean](KiwiLean/R007/ExactPhysicalOrderUnpool.lean) uses the genuine size normalizer and the monotonicity of the **raw conjugate-dominated partition counts** to remove the adjacent-bin pooling, including odd `n`. The graphical/conjugate ratio on even sizes tends to one. The argument does not assume that the probabilities themselves are monotone.

## Scope

This upgrades a log-rate assertion to positive finite bounds at the correct scale for the first two probabilities. It does **not** close the ranked result: convergence to actual leading constants and the corresponding sharp two-partition comparison laws are separate.