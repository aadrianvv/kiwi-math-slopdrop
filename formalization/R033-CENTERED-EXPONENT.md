# R033 leading constants at the stationary rate

The [universal equivalent](KiwiLean/R033/IIDUniversalEquivalent.lean) gives one $\beta\in[1/8,1/4]$ for all variance-one iid laws satisfying the logarithmic moment below. For each such law there is a $b>0$ such that, along even degrees,

$$
\Pr(P_n\text{ has no real root})\sim b n^{-\alpha},\qquad
\alpha=\begin{cases}4\beta&\text{for zero mean},\\2\beta&\text{for nonzero mean}.\end{cases}
$$

[The exact stationary rate](KiwiLean/R033/SechExactRate.lean) is $\beta=3/16$. [The full theorem](KiwiLean/R033/KacLeadingConstant.lean) proves both powers, $3/4$ and $3/8$, with a positive leading constant depending only on the common law.

## Centered exponent estimates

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

## Relative asymptotic

The stronger theorem [centered_iid_survival](KiwiLean/R033/IIDCenteredSurvival.lean) gives an equivalent for the same event. Write $S(T)$ for the probability that the continuous stationary Gaussian process above stays nonpositive on $[0,T]$. Under the same coefficient hypotheses there is a constant $c>0$ such that, along even degrees,

$$
\frac{\Pr(P_n\text{ has no real root})}{S(\log(\lfloor n/4\rfloor+1))^4}\longrightarrow c.
$$

[Initial mark convergence](KiwiLean/R033/InitialMarkConvergence.lean) uses independent resampling of the first blocks. A [uniform common component](KiwiLean/R033/ForwardInitialOverlap.lean) contracts the possible range of conditional expectations. A [finite test](KiwiLean/R033/InitialTestAgree.lean) captures the refresh decision up to an arbitrarily small error. This gives a [positive limit against a common Gaussian window](KiwiLean/R033/CenteredNegativeEquivalent.lean) for strict negativity with full degree.

[Exterior completion](KiwiLean/R033/CenteredStationaryRatio.lean) identifies the window price up to a convergent positive factor. [Stationarity](KiwiLean/R033/SechLoss.lean) makes the probability lost by extending an interval by a fixed amount decrease with its initial length. This gives [consecutive ratios tending to one](KiwiLean/R033/StationaryPrice.lean), so [the renewal argument](KiwiLean/R033/IIDRenewalEquivalent.lean) handles atoms at zero.

## Nonzero mean

[Nonzero mean survival](KiwiLean/R033/IIDNonzeroSurvival.lean) treats variance-one iid coefficients with the same logarithmic moment and any nonzero mean. Along even degrees the limit now has two survival factors. For some $c>0$,

$$
\frac{\Pr(P_n\text{ has no real root})}{S(\log(\lfloor n/4\rfloor+1))^2}\longrightarrow c.
$$

The [initial mark limits](KiwiLean/R033/SecondMarkLimits.lean) and [terminal mixing](KiwiLean/R033/SecondTerminalMixing.lean) use a [coupling of two independent copies](KiwiLean/R033/TwinLift.lean) to reuse the four-channel experiment. The [interior estimate](KiwiLean/R033/SecondInteriorBound.lean) excludes additional roots between these tests. The [splice lower bound](KiwiLean/R033/SecondSpliceLower.lean) ensures positivity in the [full-degree negative-mean equivalent](KiwiLean/R033/SecondNegativeEquivalent.lean). Sign reversal and renewal then cover either mean sign and atoms at zero.

## Absolute stationary asymptotic

[Double restoration](KiwiLean/R033/DoubleRestoration.lean) represents survival on $[-T,T]$ by two independent windows and a free stationary path. A [fixed cap](KiwiLean/R033/DoubleCapLimit.lean) on each window gives a convergent normalized probability. [Exponential moments](KiwiLean/R033/ReverseWindowExp.lean) control large contributions from one window to the other. The [geometric bound](KiwiLean/R033/DoubleShellGeometric.lean) on successive cap increments makes the [error uniform in the window length](KiwiLean/R033/DoubleUniformCap.lean).

Consequently [the joining ratio](KiwiLean/R033/SechAbsoluteEquivalent.lean) $S(2T)/S(T)^2$ converges to a finite $c\geq1$. For $f(T)=\log S(T)+\beta T+\log c$, the rate gives $f(T)=o(T)$ and the ratio gives $f(2T)-2f(T)\to0$. [Telescoping](KiwiLean/R033/SublinearDoubling.lean) along dyadic multiples gives $f(T)\to0$. Thus $S(T)\sim c^{-1}e^{-\beta T}$.

## Scope and replay

[The ranked statement](../self-posed/r033-real-root-avoidance-with-iid-coefficients/PROOF.md) is theorem `kac_iid_leading_constant`. The [finite-grid proof](checkpoints/dot-integration/R033-RATE.md) evaluates the stationary rate. [Transfer across probability spaces](KiwiLean/R033/IIDLawEquivalent.lean) gives one constant for every iid realization of the same law, including laws with an atom at zero.

From the repository root, run `bash formalization/replays/check-dec25-progress.sh R033` for the campaign replay. The combined theorem prints its axiom dependencies. They are `propext`, `Classical.choice`, and `Quot.sound`.
