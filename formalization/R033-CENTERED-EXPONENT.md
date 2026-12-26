# R033 centered iid exponent

Theorem [centered_iid_exponent](KiwiLean/R033/CenteredIIDExponent.lean) gives one stationary Gaussian persistence rate $\beta\in[1/8,1/4]$ that works for every centered iid law of variance one satisfying
$\mathbb E[X^2\log^\gamma(2+|X|)]<\infty$ for some $\gamma>3$.
For every $\varepsilon>0$, all sufficiently large even $n$ satisfy

$$
n^{-4\beta-\varepsilon}\leq
\Pr\left(\sum_{j=0}^n X_j x^j\ne 0\text{ for every real }x\right)
\leq n^{-4\beta+\varepsilon}.
$$

The rate is for a continuous centered stationary Gaussian process with covariance $\operatorname{sech}((s-t)/2)$. The theorem quantifies over arbitrary iid realizations with measurable coefficients. It requires no symmetry, bounded density, or nonzero-leading-coefficient assumption.

## Proof structure

1. [Lower comparison](KiwiLean/R033/CenteredStationaryLower.lean) and [upper comparison](KiwiLean/R033/CenteredStationaryUpper.lean) bound the probability of strict negativity with a strictly negative leading coefficient by positive multiples of the fourth power of stationary survival at $T=\log((2\lfloor n/4\rfloor+2)/2)$.
2. [Completing the frequency window](KiwiLean/R033/CompleteUpperEdge.lean) adds an independent Gaussian field. Its covariance restores the stationary kernel up to positive factors. [WindowGridUpper](KiwiLean/R033/WindowGridUpper.lean) pays for this field by tightening the original barrier, using a summable sequence of margins. [WindowStationaryComparison](KiwiLean/R033/WindowStationaryComparison.lean) passes to continuum tests.
3. [The lower exponent](KiwiLean/R033/IIDCenteredLower.lean) follows directly. For the other direction, [the sign split](KiwiLean/R033/LeadingAvoidSplit.lean) and [reflection](KiwiLean/R033/ReflectedCentered.lean) cover both leading signs. [Geometric renewal](KiwiLean/R033/IIDAvoidVanish.lean) accounts for any number of leading zeros.

## Scope and replay

This is partial progress on [the ranked statement](../self-posed/r033-real-root-avoidance-with-iid-coefficients/PROOF.md). The numerical identification $\beta=3/16$, convergence to a positive prefactor, and the nonzero-mean assertion are outside this theorem.

From the repository root, run `bash formalization/replays/check-dec25-progress.sh R033` for the campaign replay. The combined theorem prints its axiom dependencies. They are `propext`, `Classical.choice`, and `Quot.sound`.
