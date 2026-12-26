# R033 · Real-root avoidance for iid Kac polynomials

[The ranked statement](../self-posed/r033-real-root-avoidance-with-iid-coefficients/PROOF.md)
is [`KiwiLean.R033.kac_iid_leading_constant`](KiwiLean/R033/KacLeadingConstant.lean).

Let $\nu$ be a probability law on $\mathbb R$ of variance one and assume
$\int x^2\log^\gamma(2+|x|)\,d\nu(x)<\infty$ for some $\gamma>3$.
For any measurable iid coefficients $X_j$ with law $\nu$, put
$P_n(x)=\sum_{j=0}^n X_j x^j$. There is a constant $b>0$ depending
only on $\nu$ such that

$$
\lim_{k\to\infty}(2k)^\alpha
\Pr\bigl(P_{2k}(x)\ne0\text{ for every }x\in\mathbb R\bigr)=b,
\qquad
\alpha=\begin{cases}
3/4&\text{if }\int x\,d\nu(x)=0,\\
3/8&\text{otherwise}.
\end{cases}
$$

The index $2k$ is the nominal degree. The event includes realizations
where the leading coefficient vanishes. The theorem quantifies over
probability spaces after choosing $b$.

## Proof

Write $S(T)$ for the probability that a continuous centered stationary
Gaussian process with covariance $\operatorname{sech}((s-t)/2)$ stays
nonpositive on $[0,T]$. The proof establishes three limits.

1. With $T=\log(\lfloor n/4\rfloor+1)$, dividing the avoidance
   probability by $S(T)^4$ in the [centered case](KiwiLean/R033/IIDCenteredSurvival.lean)
   and by $S(T)^2$ in the [noncentered case](KiwiLean/R033/IIDNonzeroSurvival.lean)
   gives positive finite limits. [Renewal](KiwiLean/R033/IIDRenewalEquivalent.lean)
   accounts for arbitrarily many leading zeros.
2. The [joining ratio](KiwiLean/R033/SechAbsoluteEquivalent.lean)
   $S(2T)/S(T)^2$ has a finite limit $c\ge1$. Dyadic telescoping then
   gives $S(T)\sim c^{-1}e^{-\beta T}$ at the stationary rate $\beta$.
3. The [exact rate](KiwiLean/R033/SechExactRate.lean) is $3/16$.
   The [orthant determinant](KiwiLean/R033/SechGridDet.lean) reduces
   the finite grid calculation to a killed random walk. The
   [normalized log determinant](KiwiLean/R033/JumpEntropy.lean) has
   a fixed-mesh limit and a uniform bound. The [lower rate bound](KiwiLean/R033/GridRateLower.lean)
   takes the long interval limit first. The [upper rate bound](KiwiLean/R033/GridRateUpper.lean)
   uses mesh $1/(2k^2)$ and a [continuum comparison](KiwiLean/R033/SechGridContinuum.lean)
   on an interval of length $k+1/(2k^2)$.

[Transfer by law](KiwiLean/R033/IIDLawEquivalent.lean) gives a common
constant for all realizations.

## Replay

Run `bash formalization/replays/check-r033.sh` from the repository root
with the pinned Lean toolchain. The [manifest](replays/r033-modules.txt)
lists the 934 project modules including the entry point. The final theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`.
